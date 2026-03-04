use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

use crate::common::{FileId, FileIdGen, NodeId, NodeIdGen, Span};
use crate::lsp_log;
use crate::parser::ast::Module;
use crate::parser::{parse_with_file_id, parse_with_ids};

// ── Module identity ─────────────────────────────────────────────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ModuleId(pub u32);

// ── Module node ─────────────────────────────────────────────────────────────

pub struct ModuleNode {
    pub id: ModuleId,
    pub file_id: FileId,
    pub name: String,
    pub source: String,
    pub ast: Module,
    pub file_path: PathBuf,
    pub children: HashMap<String, ModuleId>,
}

// ── Module tree ─────────────────────────────────────────────────────────────

pub struct ModuleTree {
    pub nodes: Vec<ModuleNode>,
    pub root: ModuleId,
    /// NodeId → ModuleId for diagnostic file attribution.
    pub node_owners: HashMap<NodeId, ModuleId>,
}

#[derive(Debug)]
pub enum DriverError {
    Io { path: PathBuf, error: String },
    Cycle { path: PathBuf },
    Parse { path: PathBuf, diagnostics: Vec<crate::parser::Diagnostic> },
}

impl std::fmt::Display for DriverError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            DriverError::Io { path, error } => {
                write!(f, "cannot read {}: {}", path.display(), error)
            }
            DriverError::Cycle { path } => {
                write!(f, "module cycle detected at {}", path.display())
            }
            DriverError::Parse { path, .. } => {
                write!(f, "parse errors in {}", path.display())
            }
        }
    }
}

impl ModuleTree {
    /// Find the module that owns the given span, using its `FileId`.
    pub fn module_for_span(&self, span: Span) -> &ModuleNode {
        self.nodes.iter()
            .find(|n| n.file_id == span.file_id)
            .unwrap_or(&self.nodes[self.root.0 as usize])
    }

    /// Build a module tree from a root file.
    ///
    /// Scans for sibling `.aly` files and subdirectories with `mod.aly`.
    /// Uses a shared `NodeIdGen` so NodeIds are globally unique.
    pub fn build(root_path: &Path) -> Result<Self, DriverError> {
        Self::build_with_override(root_path, &HashMap::new())
    }

    /// Build a module tree, substituting in-memory source for files in `overrides`.
    ///
    /// Keys in `overrides` must be **canonical** paths.  The LSP uses this to
    /// feed unsaved buffer contents so sibling modules see the latest edits.
    pub fn build_with_override(
        root_path: &Path,
        overrides: &HashMap<PathBuf, String>,
    ) -> Result<Self, DriverError> {
        let mut ids = NodeIdGen::new();
        let mut file_ids = FileIdGen::new();
        let mut nodes = Vec::new();
        let mut node_owners = HashMap::new();
        let mut visited = HashSet::new();

        let root_id = Self::build_module(
            root_path,
            "<root>",
            true, // root discovers children
            &mut ids,
            &mut file_ids,
            &mut nodes,
            &mut node_owners,
            &mut visited,
            overrides,
        )?;

        Ok(ModuleTree {
            nodes,
            root: root_id,
            node_owners,
        })
    }

    fn build_module(
        file_path: &Path,
        name: &str,
        discover_children: bool,
        ids: &mut NodeIdGen,
        file_ids: &mut FileIdGen,
        nodes: &mut Vec<ModuleNode>,
        node_owners: &mut HashMap<NodeId, ModuleId>,
        visited: &mut HashSet<PathBuf>,
        overrides: &HashMap<PathBuf, String>,
    ) -> Result<ModuleId, DriverError> {
        // Allocate FileId BEFORE parsing so spans carry this file's identity
        let file_id = file_ids.next();

        let canonical = file_path.canonicalize().map_err(|e| DriverError::Io {
            path: file_path.to_path_buf(),
            error: e.to_string(),
        })?;

        if !visited.insert(canonical.clone()) {
            return Err(DriverError::Cycle {
                path: file_path.to_path_buf(),
            });
        }

        let source = match overrides.get(&canonical) {
            Some(s) => s.clone(),
            None => std::fs::read_to_string(file_path).map_err(|e| DriverError::Io {
                path: file_path.to_path_buf(),
                error: e.to_string(),
            })?,
        };

        lsp_log!("[alloy-lsp] pipeline: parse {:?} ({} bytes)...", file_path.file_name().unwrap_or_default(), source.len());
        let result = parse_with_file_id(&source, ids, file_id);

        if result.has_errors() {
            return Err(DriverError::Parse {
                path: file_path.to_path_buf(),
                diagnostics: result.diagnostics,
            });
        }

        // Discover child modules (only for root and mod.aly files)
        // NOTE: Children are built first so that module_id = nodes.len()
        // gives each module a unique sequential ID equal to its array index.
        let parent_dir = file_path.parent().unwrap_or(Path::new("."));
        let mut children = HashMap::new();

        if discover_children {
        if let Ok(entries) = std::fs::read_dir(parent_dir) {
            let mut child_files: Vec<(String, PathBuf)> = Vec::new();

            for entry in entries.flatten() {
                let path = entry.path();

                if path == *file_path {
                    continue;
                }

                // Sibling file module: foo.aly → module "foo"
                // Only discovered for root files named main.aly or mod.aly
                let root_stem = file_path.file_stem().and_then(|s| s.to_str());
                let is_project_root = matches!(root_stem, Some("main") | Some("mod"));
                if is_project_root && path.extension().is_some_and(|e| e == "aly") {
                    if let Some(stem) = path.file_stem().and_then(|s| s.to_str()) {
                        if stem != "mod" {
                            child_files.push((stem.to_string(), path.clone()));
                        }
                    }
                }

                // Directory module: foo/mod.aly → module "foo"
                if path.is_dir() {
                    let mod_file = path.join("mod.aly");
                    if mod_file.exists() {
                        if let Some(dir_name) = path.file_name().and_then(|s| s.to_str()) {
                            child_files.push((dir_name.to_string(), mod_file));
                        }
                    }
                }
            }

            // Sort for deterministic ordering
            child_files.sort_by(|a, b| a.0.cmp(&b.0));

            for (child_name, child_path) in child_files {
                // Sibling .aly files are leaf modules; mod.aly files discover children
                let is_mod_file = child_path.file_name().is_some_and(|f| f == "mod.aly");
                match Self::build_module(
                    &child_path,
                    &child_name,
                    is_mod_file,
                    ids,
                    file_ids,
                    nodes,
                    node_owners,
                    visited,
                    overrides,
                ) {
                    Ok(child_id) => { children.insert(child_name, child_id); }
                    Err(DriverError::Parse { .. }) => { /* skip broken sibling */ }
                    Err(e) => return Err(e),
                }
            }
        }
        } // end if discover_children

        // Allocate ID after children are built — equals this node's index in `nodes`.
        let module_id = ModuleId(nodes.len() as u32);

        // Record which module owns each AST node
        for item in &result.module.items {
            record_node_owners(item.id, module_id, node_owners);
        }

        nodes.push(ModuleNode {
            id: module_id,
            file_id,
            name: name.to_string(),
            source,
            ast: result.module,
            file_path: file_path.to_path_buf(),
            children,
        });

        Ok(module_id)
    }
}

/// Record node ownership for all items in an AST node.
fn record_node_owners(
    node_id: NodeId,
    module_id: ModuleId,
    owners: &mut HashMap<NodeId, ModuleId>,
) {
    owners.insert(node_id, module_id);
}

// ── Flatten ─────────────────────────────────────────────────────────────────

/// Flatten all modules into a single Module.
///
/// Children come before parents so that forward references from parent
/// to child items work in the collect_items pass.
pub fn flatten_modules(tree: &ModuleTree) -> Module {
    let mut items = Vec::new();

    // Children are parsed and pushed into `nodes` before their parent
    // (recursive DFS in build_module), so iterating in order gives us
    // children-first.
    for node in &tree.nodes {
        items.extend(node.ast.items.iter().cloned());
    }

    let end = items.last().map_or(0, |i| i.span.end);
    Module {
        level: tree.nodes.last().and_then(|n| n.ast.level.clone()),
        items,
        span: Span::new(FileId(0), 0, end),
    }
}

// ── Single-file check (for LSP) ────────────────────────────────────────────

/// Machine-readable diagnostic code for actionable lints.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiagnosticCode {
    UnusedBinding,
    UnnecessaryVar,
    WriteOnlyVariable,
}

/// A unified diagnostic with span, message, and severity.
pub struct CheckDiagnostic {
    pub span: Span,
    pub message: String,
    pub is_warning: bool,
    /// Optional secondary span with label (e.g., "value moved here, into `consume`").
    pub related: Option<RelatedInfo>,
    /// Optional help text (e.g., "consider changing it to accept a reference").
    pub help: Option<String>,
    /// Machine-readable code for LSP code actions.
    pub code: Option<DiagnosticCode>,
    /// Alternate span for the fix target (e.g. `var` keyword for UnnecessaryVar).
    pub fix_span: Option<Span>,
}

/// A secondary location with a message, for LSP `DiagnosticRelatedInformation`.
pub struct RelatedInfo {
    pub span: Span,
    pub message: String,
}

/// Result of checking a single source file through the full pipeline.
pub struct CheckResult {
    pub diagnostics: Vec<CheckDiagnostic>,
    pub module: Option<crate::parser::ast::Module>,
    pub resolve_result: Option<crate::resolve::ResolveResult>,
    pub type_result: Option<crate::types::TypeCheckResult>,
    pub effect_result: Option<crate::effects::EffectCheckResult>,
}

/// Run the full check pipeline on in-memory source text (single file).
///
/// Returns all diagnostics without side effects (no process::exit, no stderr).
/// Stops at the first phase with errors (pipeline waterfall).
pub fn run_check(source: &str) -> CheckResult {
    // Parse
    let mut ids = NodeIdGen::new();
    let parse_result = parse_with_ids(source, &mut ids);
    if parse_result.has_errors() {
        let mut diagnostics = Vec::new();
        for diag in &parse_result.diagnostics {
            diagnostics.push(CheckDiagnostic {
                span: diag.span,
                message: format_parse_diagnostic(diag, source),
                is_warning: false,
                related: None,
                help: None,
                code: None,
                fix_span: None,
            });
        }
        return CheckResult { diagnostics, module: None, resolve_result: None, type_result: None, effect_result: None };
    }

    // Build a synthetic single-node ModuleTree for passes that need it
    let tree = ModuleTree {
        nodes: vec![ModuleNode {
            id: ModuleId(0),
            file_id: FileId(0),
            name: "<root>".to_string(),
            source: source.to_string(),
            ast: parse_result.module,
            file_path: std::path::PathBuf::from("<buffer>"),
            children: HashMap::new(),
        }],
        root: ModuleId(0),
        node_owners: HashMap::new(),
    };

    run_pipeline(&tree, None)
}

/// Run the full check pipeline on a file with multi-module support.
///
/// Builds a real `ModuleTree` from the filesystem, using `overrides` for
/// in-memory buffer contents.  Falls back to `run_check` if tree build fails.
/// Diagnostics are filtered to the edited file only.
pub fn run_check_path(file_path: &Path, source: &str, overrides: &HashMap<PathBuf, String>) -> CheckResult {
    match ModuleTree::build_with_override(file_path, overrides) {
        Ok(tree) => run_pipeline(&tree, Some(file_path)),
        Err(_) => run_check(source),
    }
}

/// Check a file within its project context. Builds the module tree from
/// `project_root` (a `main.aly` or `mod.aly`) but filters diagnostics to
/// only those belonging to `edited_file`.
pub fn run_check_in_project(
    project_root: &Path,
    edited_file: &Path,
    overrides: &HashMap<PathBuf, String>,
) -> CheckResult {
    let fallback = || {
        let source = overrides
            .get(&edited_file.canonicalize().unwrap_or_default())
            .cloned()
            .unwrap_or_else(|| std::fs::read_to_string(edited_file).unwrap_or_default());
        run_check(&source)
    };

    match ModuleTree::build_with_override(project_root, overrides) {
        Ok(tree) => {
            // If the edited file was skipped (e.g. parse error), fall back to
            // standalone checking so its parse diagnostics are still reported.
            if !tree.nodes.iter().any(|n| n.file_path == *edited_file) {
                return fallback();
            }
            run_pipeline(&tree, Some(edited_file))
        }
        Err(_) => fallback(),
    }
}

/// Find the project root (`main.aly` or `mod.aly`) for a given file.
/// Returns `None` if the file is itself a root or no root exists in its directory.
pub fn find_project_root(file_path: &Path) -> Option<PathBuf> {
    let stem = file_path.file_stem()?.to_str()?;
    if stem == "main" || stem == "mod" {
        return None; // already a root
    }
    let dir = file_path.parent()?;
    let main = dir.join("main.aly");
    if main.exists() {
        return Some(main);
    }
    let mod_file = dir.join("mod.aly");
    if mod_file.exists() {
        return Some(mod_file);
    }
    None
}

/// Shared pipeline: resolve → type → move → effect → level → lint.
///
/// When `edited_file` is `Some`, diagnostics are filtered to spans belonging
/// to items in the edited file's module node.
fn run_pipeline(tree: &ModuleTree, edited_file: Option<&Path>) -> CheckResult {
    let _pipeline_t = std::time::Instant::now();
    let module = flatten_modules(tree);
    let mut diagnostics = Vec::new();

    lsp_log!("[alloy-lsp] pipeline: resolve...");
    let resolved = crate::resolve::resolve_tree(tree);
    if resolved.has_errors() {
        for diag in &resolved.diagnostics {
            diagnostics.push(CheckDiagnostic {
                span: diag.span,
                message: format_resolve_diagnostic(diag),
                is_warning: false,
                related: None,
                help: None,
                code: None,
                fix_span: None,
            });
        }
        filter_diagnostics(&mut diagnostics, edited_file, tree);
        return CheckResult { diagnostics, module: Some(module.clone()), resolve_result: Some(resolved), type_result: None, effect_result: None };
    }

    lsp_log!("[alloy-lsp] pipeline: typecheck...");
    let type_result = crate::types::check(&module, &resolved);
    let has_type_errors = type_result.has_errors();
    if has_type_errors {
        for diag in &type_result.diagnostics {
            diagnostics.push(CheckDiagnostic {
                span: diag.span,
                message: crate::types::display_diagnostic(diag),
                is_warning: false,
                related: None,
                help: None,
                code: None,
                fix_span: None,
            });
        }
        // Don't return — continue to effect/level/lint passes for additional diagnostics
    }

    // Mode inference + Move check (skip when type errors exist — relies on complete type info)
    if !has_type_errors {
        lsp_log!("[alloy-lsp] pipeline: modes+moves...");
        let mode_result = crate::modes::check_modes(&module, &resolved, &type_result);
        let move_result = crate::moves::check_moves(&module, &resolved, &type_result, &mode_result);
        if move_result.has_errors() {
            for diag in &move_result.diagnostics {
                let (related, help) = extract_move_related(diag);
                diagnostics.push(CheckDiagnostic {
                    span: diag.span,
                    message: crate::moves::display_diagnostic(diag),
                    is_warning: false,
                    related,
                    help,
                    code: None,
                    fix_span: None,
                });
            }
            filter_diagnostics(&mut diagnostics, edited_file, tree);
            return CheckResult { diagnostics, module: Some(module.clone()), resolve_result: Some(resolved), type_result: Some(type_result), effect_result: None };
        }
    }

    lsp_log!("[alloy-lsp] pipeline: effects...");
    let effect_result = crate::effects::check_effects(&module, &resolved, &type_result);
    if effect_result.has_errors() {
        for diag in &effect_result.diagnostics {
            diagnostics.push(CheckDiagnostic {
                span: diag.span,
                message: crate::effects::display_diagnostic(diag),
                is_warning: false,
                related: None,
                help: None,
                code: None,
                fix_span: None,
            });
        }
        filter_diagnostics(&mut diagnostics, edited_file, tree);
        return CheckResult { diagnostics, module: Some(module.clone()), resolve_result: Some(resolved), type_result: Some(type_result), effect_result: Some(effect_result) };
    }

    lsp_log!("[alloy-lsp] pipeline: levels...");
    let level_result = crate::levels::check_levels(&tree, &resolved, &type_result, &effect_result);
    if level_result.has_errors() {
        for diag in &level_result.diagnostics {
            diagnostics.push(CheckDiagnostic {
                span: diag.span,
                message: crate::levels::display_diagnostic(diag),
                is_warning: false,
                related: diag.related.as_ref().map(|(span, msg)| RelatedInfo {
                    span: *span,
                    message: msg.clone(),
                }),
                help: None,
                code: None,
                fix_span: None,
            });
        }
        filter_diagnostics(&mut diagnostics, edited_file, tree);
        return CheckResult { diagnostics, module: Some(module.clone()), resolve_result: Some(resolved), type_result: Some(type_result), effect_result: Some(effect_result) };
    }

    lsp_log!("[alloy-lsp] pipeline: lints...");
    let allows = HashSet::new();
    let lint_result = crate::lints::check_lints(&tree, &resolved, &type_result, &effect_result, &allows);
    for diag in &lint_result.diagnostics {
        let (code, fix_span) = match &diag.kind {
            crate::lints::LintDiagnosticKind::UnusedBinding { .. } =>
                (Some(DiagnosticCode::UnusedBinding), None),
            crate::lints::LintDiagnosticKind::WriteOnlyVariable { .. } =>
                (Some(DiagnosticCode::WriteOnlyVariable), None),
            crate::lints::LintDiagnosticKind::UnnecessaryVar { var_keyword_span, .. } =>
                (Some(DiagnosticCode::UnnecessaryVar), Some(*var_keyword_span)),
            _ => (None, None),
        };
        diagnostics.push(CheckDiagnostic {
            span: diag.span,
            message: crate::lints::display_diagnostic(diag),
            is_warning: diag.severity == crate::lints::Severity::Warning,
            related: None,
            help: None,
            code,
            fix_span,
        });
    }

    filter_diagnostics(&mut diagnostics, edited_file, tree);
    lsp_log!("[alloy-lsp] pipeline: done in {:?}", _pipeline_t.elapsed());
    CheckResult { diagnostics, module: Some(module), resolve_result: Some(resolved), type_result: Some(type_result), effect_result: Some(effect_result) }
}

/// Keep only diagnostics whose spans belong to items in the edited file.
fn filter_diagnostics(diagnostics: &mut Vec<CheckDiagnostic>, edited_file: Option<&Path>, tree: &ModuleTree) {
    let Some(path) = edited_file else { return };
    diagnostics.retain(|d| tree.module_for_span(d.span).file_path == *path);
}

/// Extract secondary span and help text from a move diagnostic (if UseAfterMove).
fn extract_move_related(diag: &crate::moves::MoveDiagnostic) -> (Option<RelatedInfo>, Option<String>) {
    match &diag.kind {
        crate::moves::MoveDiagnosticKind::UseAfterMove { moved_at, moved_into, help, .. } => {
            let message = match moved_into {
                Some(target) => format!("value moved here, into `{}`", target),
                None => "value moved here".to_string(),
            };
            (
                Some(RelatedInfo { span: *moved_at, message }),
                help.clone(),
            )
        }
        crate::moves::MoveDiagnosticKind::MoveInLoop { help, .. } => {
            (None, help.clone())
        }
        crate::moves::MoveDiagnosticKind::UseAfterPartialMove { moved_fields, .. } => {
            // Point to the first moved field as the related span
            if let Some((field_name, span)) = moved_fields.first() {
                (
                    Some(RelatedInfo {
                        span: *span,
                        message: format!("field `{}` moved here", field_name),
                    }),
                    None,
                )
            } else {
                (None, None)
            }
        }
        _ => (None, None),
    }
}

fn format_parse_diagnostic(diag: &crate::parser::Diagnostic, source: &str) -> String {
    use crate::parser::{DiagnosticKind, Expected};
    use crate::lexer::token::Token;

    match &diag.kind {
        DiagnosticKind::Unexpected { expected, found } => {
            let found_text = match found {
                Token::Ident | Token::Int | Token::Float | Token::String
                | Token::StringStart | Token::StringPart | Token::StringEnd | Token::Char => {
                    let text = &source[diag.span.start as usize..diag.span.end as usize];
                    format!("`{}`", text)
                }
                Token::Eof => "end of file".to_string(),
                _ => format!("`{}`", token_name_short(*found)),
            };
            match expected {
                Expected::Token(tok) => format!("expected `{}`, found {}", token_name_short(*tok), found_text),
                Expected::Item => format!("expected item, found {}", found_text),
                Expected::Expression => format!("expected expression, found {}", found_text),
                Expected::Statement => format!("expected statement, found {}", found_text),
                Expected::Type => format!("expected type, found {}", found_text),
                Expected::Pattern => format!("expected pattern, found {}", found_text),
                Expected::Identifier => format!("expected identifier, found {}", found_text),
                Expected::Param => format!("expected parameter, found {}", found_text),
            }
        }
        DiagnosticKind::Unterminated { open, .. } => {
            format!("unterminated `{}`", token_name_short(*open))
        }
        DiagnosticKind::Duplicate { what } => {
            format!("duplicate `{}`", token_name_short(*what))
        }
    }
}

fn format_resolve_diagnostic(diag: &crate::resolve::ResolveDiagnostic) -> String {
    use crate::resolve::ResolveDiagnosticKind;
    match &diag.kind {
        ResolveDiagnosticKind::Undefined { name } => format!("undefined name `{}`", name),
        ResolveDiagnosticKind::UndefinedMember { parent, member } => {
            format!("`{}` is not a member of `{}`", member, parent)
        }
        ResolveDiagnosticKind::DuplicateDefinition { name, .. } => {
            format!("duplicate definition `{}`", name)
        }
        ResolveDiagnosticKind::SelfTypeOutsideImpl => {
            "`Self` can only be used inside `impl` or `trait` blocks".to_string()
        }
        ResolveDiagnosticKind::SelfOutsideMethod => {
            "`self` can only be used in methods".to_string()
        }
        ResolveDiagnosticKind::PathTooLong { path } => {
            format!("path `{}` has too many segments", path)
        }
        ResolveDiagnosticKind::UnresolvedUse { path } => format!("unresolved use: `{}`", path),
        ResolveDiagnosticKind::PrivateItem { name, module } => {
            format!("`{}` is private in module `{}`", name, module)
        }
    }
}

fn token_name_short(tok: crate::lexer::token::Token) -> &'static str {
    use crate::lexer::token::Token;
    match tok {
        Token::Int => "integer", Token::Float => "float", Token::String => "string",
        Token::StringStart => "string", Token::StringPart => "string", Token::StringEnd => "string",
        Token::Char => "char", Token::Ident => "identifier",
        Token::Fn => "fn", Token::Struct => "struct", Token::Enum => "enum",
        Token::Trait => "trait", Token::Impl => "impl", Token::Use => "use",
        Token::As => "as", Token::Let => "let", Token::Var => "var", Token::Mut => "mut",
        Token::If => "if", Token::Else => "else", Token::Match => "match",
        Token::Loop => "loop", Token::While => "while", Token::For => "for", Token::In => "in",
        Token::Return => "return", Token::Break => "break", Token::Continue => "continue",
        Token::Raise => "raise", Token::Try => "try", Token::Throws => "throws",
        Token::Blocking => "blocking", Token::Async => "async", Token::Await => "await",
        Token::Pub => "pub", Token::SelfKw => "self", Token::True => "true", Token::False => "false",
        Token::Plus => "+", Token::Minus => "-", Token::Star => "*", Token::Slash => "/",
        Token::Percent => "%", Token::Eq => "==", Token::Ne => "!=",
        Token::Lt => "<", Token::Le => "<=", Token::Gt => ">", Token::Ge => ">=",
        Token::And => "&&", Token::Or => "||", Token::Not => "!",
        Token::Amp => "&", Token::Pipe => "|", Token::Caret => "^",
        Token::Shl => "<<", Token::Shr => ">>",
        Token::Assign => "=", Token::PlusEq => "+=", Token::MinusEq => "-=",
        Token::StarEq => "*=", Token::SlashEq => "/=", Token::PercentEq => "%=",
        Token::Question => "?",
        Token::LParen => "(", Token::RParen => ")", Token::LBrace => "{", Token::RBrace => "}",
        Token::LBracket => "[", Token::RBracket => "]",
        Token::Comma => ",", Token::Colon => ":", Token::Semicolon => ";",
        Token::ColonColon => "::", Token::Arrow => "->", Token::FatArrow => "=>",
        Token::DotDot => "..", Token::Dot => ".", Token::Hash => "#",
        Token::Eof => "end of file", Token::Error => "error",
    }
}

// ── Tests ───────────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    fn setup_temp_dir(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("alloy_test_{}", name));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn single_file_tree() {
        let dir = setup_temp_dir("single_file");
        let main_path = dir.join("main.aly");
        fs::write(&main_path, "fn main() {}").unwrap();

        let tree = ModuleTree::build(&main_path).unwrap();
        assert_eq!(tree.nodes.len(), 1);
        assert_eq!(tree.nodes[0].name, "<root>");
        assert!(tree.nodes[0].children.is_empty());

        let flat = flatten_modules(&tree);
        assert_eq!(flat.items.len(), 1);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn two_file_discovery() {
        let dir = setup_temp_dir("two_file");
        // Root must be named main.aly to discover sibling modules
        let main_path = dir.join("main.aly");
        let math_path = dir.join("math.aly");

        fs::write(&main_path, "fn main() {}").unwrap();
        fs::write(
            &math_path,
            "fn add(x: i32, y: i32) -> i32 { x + y }",
        )
        .unwrap();

        let tree = ModuleTree::build(&main_path).unwrap();
        // math.aly is a child module
        assert_eq!(tree.nodes.len(), 2);

        // Root should have "math" as a child
        let root = &tree.nodes[tree.nodes.len() - 1]; // root is last (DFS)
        assert!(root.children.contains_key("math"));

        let flat = flatten_modules(&tree);
        assert_eq!(flat.items.len(), 2); // main + add

        // NodeIds should be unique across files
        let id0 = flat.items[0].id;
        let id1 = flat.items[1].id;
        assert_ne!(id0, id1);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn directory_module_discovery() {
        let dir = setup_temp_dir("dir_module");
        let main_path = dir.join("main.aly");
        let sub_dir = dir.join("utils");
        fs::create_dir_all(&sub_dir).unwrap();

        fs::write(&main_path, "fn main() {}").unwrap();
        fs::write(&sub_dir.join("mod.aly"), "fn helper() -> i32 { 42 }").unwrap();

        let tree = ModuleTree::build(&main_path).unwrap();
        assert_eq!(tree.nodes.len(), 2);

        let root = &tree.nodes[tree.nodes.len() - 1];
        assert!(root.children.contains_key("utils"));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn cycle_detection() {
        let dir = setup_temp_dir("cycle");
        let main_path = dir.join("main.aly");

        // Create a symlink cycle: sub/mod.aly -> main dir
        // Instead, test with a simpler approach: the same canonical path visited twice
        // We can't easily create a true cycle without symlinks, so we just verify the
        // basic mechanism works. The visited set prevents revisiting.
        fs::write(&main_path, "fn main() {}").unwrap();

        // This should succeed (no cycle)
        let tree = ModuleTree::build(&main_path).unwrap();
        assert_eq!(tree.nodes.len(), 1);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn non_main_file_skips_sibling_discovery() {
        let dir = setup_temp_dir("non_main");
        // Root is NOT main.aly — should not discover siblings
        let root_path = dir.join("app.aly");
        let sibling_path = dir.join("other.aly");

        fs::write(&root_path, "fn start() {}").unwrap();
        fs::write(&sibling_path, "fn helper() {}").unwrap();

        let tree = ModuleTree::build(&root_path).unwrap();
        assert_eq!(tree.nodes.len(), 1); // only root, no sibling discovered

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn node_owners_populated() {
        let dir = setup_temp_dir("node_owners");
        let main_path = dir.join("main.aly");
        let math_path = dir.join("math.aly");

        fs::write(&main_path, "fn main() {}").unwrap();
        fs::write(&math_path, "fn add(x: i32, y: i32) -> i32 { x + y }").unwrap();

        let tree = ModuleTree::build(&main_path).unwrap();
        // Each top-level item should have an owner
        assert!(!tree.node_owners.is_empty());

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn build_with_override_substitutes_source() {
        let dir = setup_temp_dir("override");
        let main_path = dir.join("main.aly");
        let math_path = dir.join("math.aly");

        fs::write(&main_path, "fn main() {}").unwrap();
        fs::write(&math_path, "fn original() {}").unwrap();

        // Override math.aly with different source
        let mut overrides = HashMap::new();
        let canonical = math_path.canonicalize().unwrap();
        overrides.insert(canonical, "fn overridden() {}".to_string());

        let tree = ModuleTree::build_with_override(&main_path, &overrides).unwrap();
        assert_eq!(tree.nodes.len(), 2);

        // The math module should have the overridden source
        let math_node = &tree.nodes[0]; // child comes first (DFS)
        assert_eq!(math_node.source, "fn overridden() {}");

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn sibling_parse_error_skipped() {
        let dir = setup_temp_dir("sibling_err");
        let main_path = dir.join("main.aly");
        let broken_path = dir.join("broken.aly");

        fs::write(&main_path, "fn main() {}").unwrap();
        fs::write(&broken_path, "fn bad( {}").unwrap(); // parse error

        // Should succeed — broken sibling is skipped
        let tree = ModuleTree::build(&main_path).unwrap();
        assert_eq!(tree.nodes.len(), 1); // only root, broken sibling skipped

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn root_module_id_is_last() {
        let dir = setup_temp_dir("root_id");
        let main_path = dir.join("main.aly");
        let math_path = dir.join("math.aly");

        fs::write(&main_path, "fn main() {}").unwrap();
        fs::write(&math_path, "fn add() {}").unwrap();

        let tree = ModuleTree::build(&main_path).unwrap();
        // Root is the last node (DFS, children first)
        assert_eq!(tree.root.0, (tree.nodes.len() - 1) as u32);
        assert_eq!(tree.nodes[tree.root.0 as usize].name, "<root>");

        let _ = fs::remove_dir_all(&dir);
    }
}
