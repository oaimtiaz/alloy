pub mod common;
pub mod driver;
pub mod effects;
pub mod ir;
pub mod levels;
pub mod lexer;
pub mod lints;
#[cfg(feature = "lsp")]
mod lsp;
pub mod modes;
pub mod moves;
pub mod parser;
pub mod resolve;
pub mod stdlib;
pub mod types;

use common::LineIndex;
use std::collections::HashSet;
use std::path::Path;
use std::{env, process};

fn main() {
    let args: Vec<String> = env::args().collect();

    let flags: Vec<&str> = args
        .iter()
        .skip(1)
        .filter(|a| a.starts_with("--"))
        .map(|s| s.as_str())
        .collect();
    let file = args.iter().skip(1).find(|a| !a.starts_with("--"));

    let global_allows: HashSet<String> = flags
        .iter()
        .filter_map(|f| f.strip_prefix("--allow="))
        .map(|s| s.to_string())
        .collect();

    if flags.contains(&"--lsp") {
        #[cfg(feature = "lsp")]
        {
            lsp::run_server();
            return;
        }
        #[cfg(not(feature = "lsp"))]
        {
            eprintln!("error: LSP not compiled. Rebuild with: cargo build --features lsp");
            process::exit(1);
        }
    }

    for name in &global_allows {
        if !lints::is_valid_lint_name(name) {
            eprintln!("warning: unknown lint name `{}`", name);
        }
    }

    let path = match file {
        Some(p) => p,
        None => {
            eprintln!("usage: alloy [--check | --dump-ir | --lsp | --allow=<lint>] <file.aly>");
            process::exit(1);
        }
    };

    // Build module tree (parses all files, discovers sibling modules)
    let tree = match driver::ModuleTree::build(Path::new(path)) {
        Ok(t) => t,
        Err(driver::DriverError::Parse {
            path: p,
            diagnostics,
        }) => {
            let source = std::fs::read_to_string(&p).unwrap_or_default();
            let lines = LineIndex::new(&source);
            for diag in &diagnostics {
                let loc = lines.location(diag.span.start);
                eprint!("{}:{}:{}: error: ", p.display(), loc.line, loc.col);
                print_diagnostic(diag, &source);
            }
            process::exit(1);
        }
        Err(e) => {
            eprintln!("error: {}", e);
            process::exit(1);
        }
    };

    let module = driver::flatten_modules(&tree);

    let find_source = |span: common::Span| -> (&str, &Path) {
        let node = tree.module_for_span(span);
        (&node.source, &node.file_path)
    };

    let resolved = resolve::resolve_tree(&tree);
    if resolved.has_errors() {
        for diag in &resolved.diagnostics {
            let (source, file_path) = find_source(diag.span);
            let lines = LineIndex::new(source);
            let loc = lines.location(diag.span.start);
            eprint!("{}:{}:{}: error: ", file_path.display(), loc.line, loc.col);
            print_resolve_diagnostic(diag);
        }
        process::exit(1);
    }

    let type_result = types::check(&module, &resolved);
    let has_type_errors = type_result.has_errors();
    if has_type_errors {
        for diag in &type_result.diagnostics {
            let (source, file_path) = find_source(diag.span);
            let lines = LineIndex::new(source);
            let loc = lines.location(diag.span.start);
            eprint!("{}:{}:{}: error: ", file_path.display(), loc.line, loc.col);
            eprintln!("{}", types::display_diagnostic(diag));
        }
        // Don't exit yet — continue to effect/level/lint passes for additional diagnostics
    }

    // Mode inference + Move checking (skip when type errors exist — relies on complete type info)
    if !has_type_errors {
        let mode_result = modes::check_modes(&module, &resolved, &type_result);
        let move_result = moves::check_moves(&module, &resolved, &type_result, &mode_result);
        if move_result.has_errors() {
            for diag in &move_result.diagnostics {
                let (source, file_path) = find_source(diag.span);
                render_move_error(diag, source, file_path);
            }
            process::exit(1);
        }
    }

    let effect_result = effects::check_effects(&module, &resolved, &type_result);
    if effect_result.has_errors() {
        for diag in &effect_result.diagnostics {
            let (source, file_path) = find_source(diag.span);
            let lines = LineIndex::new(source);
            let loc = lines.location(diag.span.start);
            eprint!("{}:{}:{}: error: ", file_path.display(), loc.line, loc.col);
            eprintln!("{}", effects::display_diagnostic(diag));
        }
        process::exit(1);
    }

    let level_result = levels::check_levels(&tree, &resolved, &type_result, &effect_result);
    if level_result.has_errors() {
        for diag in &level_result.diagnostics {
            let (source, file_path) = find_source(diag.span);
            let lines = LineIndex::new(source);
            let loc = lines.location(diag.span.start);
            eprint!("{}:{}:{}: error: ", file_path.display(), loc.line, loc.col);
            eprintln!("{}", levels::display_diagnostic(diag));
            if let Some((rel_span, rel_msg)) = &diag.related {
                let (rel_source, rel_file) = find_source(*rel_span);
                let rel_lines = LineIndex::new(rel_source);
                let rel_loc = rel_lines.location(rel_span.start);
                eprintln!(
                    "  {}:{}:{}: note: {}",
                    rel_file.display(),
                    rel_loc.line,
                    rel_loc.col,
                    rel_msg
                );
            }
        }
        process::exit(1);
    }

    let lint_result = lints::check_lints(
        &tree,
        &resolved,
        &type_result,
        &effect_result,
        &global_allows,
    );
    if !lint_result.diagnostics.is_empty() {
        for diag in &lint_result.diagnostics {
            let (source, file_path) = find_source(diag.span);
            let lines = LineIndex::new(source);
            let loc = lines.location(diag.span.start);
            let prefix = match diag.severity {
                lints::Severity::Warning => "warning",
                lints::Severity::Error => "error",
            };
            eprint!(
                "{}:{}:{}: {}: ",
                file_path.display(),
                loc.line,
                loc.col,
                prefix
            );
            eprintln!("{}", lints::display_diagnostic(diag));
        }
        if lint_result.has_errors() {
            process::exit(1);
        }
    }

    // Type errors prevent codegen/interpretation, exit after all diagnostics are reported
    if has_type_errors {
        process::exit(1);
    }

    if flags.contains(&"--check") {
        eprintln!(
            "ok: resolved {} references, {} definitions; type-checked {} nodes; move-checked OK; effect-checked OK; level-checked OK",
            resolved.resolutions.len(),
            resolved.definitions.len(),
            type_result.node_types.len()
        );
        return;
    }

    let ir_module = ir::lower::lower(&module, &resolved, &type_result);

    if flags.contains(&"--dump-ir") {
        println!("{:#?}", ir_module);
        return;
    }

    let source_map = ir::interp::SourceMap::from_module_tree(&tree);
    if let Err((e, trace)) = ir::interp::interpret(
        &ir_module,
        &type_result,
        &resolved.stdlib,
        Some(&source_map),
    ) {
        eprintln!("runtime error: {}", e);
        if let Some(trace) = trace {
            eprint!("{}", trace);
        }
        process::exit(1);
    }
}

// ── Diagnostic rendering ─────────────────────────────────────────────────────

fn print_diagnostic(diag: &parser::Diagnostic, source: &str) {
    use parser::{DiagnosticKind, Expected};

    match &diag.kind {
        DiagnosticKind::Unexpected { expected, found } => {
            let found_text = token_label(*found, diag.span, source);
            match expected {
                Expected::Token(tok) => {
                    eprintln!("expected `{}`, found {}", token_name(*tok), found_text);
                }
                Expected::Item => eprintln!("expected item, found {}", found_text),
                Expected::Expression => eprintln!("expected expression, found {}", found_text),
                Expected::Statement => eprintln!("expected statement, found {}", found_text),
                Expected::Type => eprintln!("expected type, found {}", found_text),
                Expected::Pattern => eprintln!("expected pattern, found {}", found_text),
                Expected::Identifier => eprintln!("expected identifier, found {}", found_text),
                Expected::Param => eprintln!("expected parameter, found {}", found_text),
            }
        }
        DiagnosticKind::Unterminated { open, .. } => {
            eprintln!("unterminated `{}`", token_name(*open));
        }
        DiagnosticKind::Duplicate { what } => {
            eprintln!("duplicate `{}`", token_name(*what));
        }
    }
}

fn print_resolve_diagnostic(diag: &resolve::ResolveDiagnostic) {
    use resolve::ResolveDiagnosticKind;
    match &diag.kind {
        ResolveDiagnosticKind::Undefined { name } => {
            eprintln!("undefined name `{}`", name);
        }
        ResolveDiagnosticKind::UndefinedMember { parent, member } => {
            eprintln!("`{}` is not a member of `{}`", member, parent);
        }
        ResolveDiagnosticKind::DuplicateDefinition { name, .. } => {
            eprintln!("duplicate definition `{}`", name);
        }
        ResolveDiagnosticKind::SelfTypeOutsideImpl => {
            eprintln!("`Self` can only be used inside `impl` or `trait` blocks");
        }
        ResolveDiagnosticKind::SelfOutsideMethod => {
            eprintln!("`self` can only be used in methods");
        }
        ResolveDiagnosticKind::PathTooLong { path } => {
            eprintln!("path `{}` has too many segments", path);
        }
        ResolveDiagnosticKind::UnresolvedUse { path } => {
            eprintln!("unresolved use: `{}`", path);
        }
        ResolveDiagnosticKind::PrivateItem { name, module } => {
            eprintln!("`{}` is private in module `{}`", name, module);
        }
    }
}

fn token_name(tok: lexer::token::Token) -> &'static str {
    use lexer::token::Token;
    match tok {
        Token::Int => "integer",
        Token::Float => "float",
        Token::String => "string",
        Token::StringStart => "string interpolation start",
        Token::StringPart => "string interpolation part",
        Token::StringEnd => "string interpolation end",
        Token::Char => "char",
        Token::Ident => "identifier",
        Token::Fn => "fn",
        Token::Struct => "struct",
        Token::Enum => "enum",
        Token::Trait => "trait",
        Token::Impl => "impl",
        Token::Use => "use",
        Token::As => "as",
        Token::Let => "let",
        Token::Var => "var",
        Token::Mut => "mut",
        Token::If => "if",
        Token::Else => "else",
        Token::Match => "match",
        Token::Loop => "loop",
        Token::While => "while",
        Token::For => "for",
        Token::In => "in",
        Token::Return => "return",
        Token::Break => "break",
        Token::Continue => "continue",
        Token::Raise => "raise",
        Token::Try => "try",
        Token::Throws => "throws",
        Token::Blocking => "blocking",
        Token::Async => "async",
        Token::Await => "await",
        Token::Pub => "pub",
        Token::SelfKw => "self",
        Token::True => "true",
        Token::False => "false",
        Token::Plus => "+",
        Token::Minus => "-",
        Token::Star => "*",
        Token::Slash => "/",
        Token::Percent => "%",
        Token::Eq => "==",
        Token::Ne => "!=",
        Token::Lt => "<",
        Token::Le => "<=",
        Token::Gt => ">",
        Token::Ge => ">=",
        Token::And => "&&",
        Token::Or => "||",
        Token::Not => "!",
        Token::Amp => "&",
        Token::Pipe => "|",
        Token::Caret => "^",
        Token::Shl => "<<",
        Token::Shr => ">>",
        Token::Assign => "=",
        Token::PlusEq => "+=",
        Token::MinusEq => "-=",
        Token::StarEq => "*=",
        Token::SlashEq => "/=",
        Token::PercentEq => "%=",
        Token::Question => "?",
        Token::LParen => "(",
        Token::RParen => ")",
        Token::LBrace => "{",
        Token::RBrace => "}",
        Token::LBracket => "[",
        Token::RBracket => "]",
        Token::Comma => ",",
        Token::Colon => ":",
        Token::Semicolon => ";",
        Token::ColonColon => "::",
        Token::Arrow => "->",
        Token::FatArrow => "=>",
        Token::DotDot => "..",
        Token::Dot => ".",
        Token::Hash => "#",
        Token::Eof => "end of file",
        Token::Error => "error",
    }
}

fn render_move_error(diag: &moves::MoveDiagnostic, source: &str, file_path: &Path) {
    use moves::MoveDiagnosticKind;
    let lines = LineIndex::new(source);

    match &diag.kind {
        MoveDiagnosticKind::UseAfterMove {
            name,
            moved_at,
            moved_into,
            help,
        } => {
            let use_loc = lines.location(diag.span.start);
            let move_loc = lines.location(moved_at.start);

            eprintln!("error: use of moved value `{}`", name);
            eprintln!(
                "  --> {}:{}:{}",
                file_path.display(),
                use_loc.line,
                use_loc.col
            );
            eprintln!("   |");

            let max_line = use_loc.line.max(move_loc.line);
            let gutter_width = max_line.to_string().len();

            if move_loc.line != use_loc.line {
                let move_line_text = lines.line_text(source, move_loc.line);
                eprintln!(
                    "{:>width$} | {}",
                    move_loc.line,
                    move_line_text,
                    width = gutter_width
                );
                let move_col =
                    (moved_at.start - lines.lsp_to_offset(move_loc.line - 1, 0)) as usize;
                let move_len = (moved_at.end - moved_at.start).max(1) as usize;
                let move_label = match moved_into {
                    Some(target) => format!("value moved here, into `{}`", target),
                    None => "value moved here".to_string(),
                };
                eprintln!(
                    "{:>width$} | {}{} {}",
                    "",
                    " ".repeat(move_col),
                    "-".repeat(move_len),
                    move_label,
                    width = gutter_width
                );
            }

            let use_line_text = lines.line_text(source, use_loc.line);
            eprintln!(
                "{:>width$} | {}",
                use_loc.line,
                use_line_text,
                width = gutter_width
            );
            let use_col = (diag.span.start - lines.lsp_to_offset(use_loc.line - 1, 0)) as usize;
            let use_len = (diag.span.end - diag.span.start).max(1) as usize;
            eprintln!(
                "{:>width$} | {}{} used after move",
                "",
                " ".repeat(use_col),
                "^".repeat(use_len),
                width = gutter_width
            );

            eprintln!("{:>width$} |", "", width = gutter_width);

            if let Some(help_text) = help {
                eprintln!("{:>width$} = help: {}", "", help_text, width = gutter_width);
            }
        }
        MoveDiagnosticKind::MoveInLoop { help, .. } => {
            let loc = lines.location(diag.span.start);
            eprintln!(
                "{}:{}:{}: error: {}",
                file_path.display(),
                loc.line,
                loc.col,
                moves::display_diagnostic(diag)
            );
            if let Some(help_text) = help {
                eprintln!("  = help: {}", help_text);
            }
        }
        _ => {
            let loc = lines.location(diag.span.start);
            eprintln!(
                "{}:{}:{}: error: {}",
                file_path.display(),
                loc.line,
                loc.col,
                moves::display_diagnostic(diag)
            );
        }
    }
}

fn token_label(tok: lexer::token::Token, span: common::Span, source: &str) -> String {
    use lexer::token::Token;
    match tok {
        Token::Ident
        | Token::Int
        | Token::Float
        | Token::String
        | Token::StringStart
        | Token::StringPart
        | Token::StringEnd
        | Token::Char => {
            let text = &source[span.start as usize..span.end as usize];
            format!("`{}`", text)
        }
        Token::Eof => "end of file".to_string(),
        _ => format!("`{}`", token_name(tok)),
    }
}
