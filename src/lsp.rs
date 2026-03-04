// ── Alloy Language Server ────────────────────────────────────────────────────
// Phase 2: diagnostics. Phase 3: go-to-definition, hover, document symbols.
// Built on lsp-server (synchronous, crossbeam-channel-based).

use std::collections::HashMap;
use std::path::PathBuf;

use lsp_server::{Connection, Message, Notification, Request, Response};
use lsp_types::notification::Notification as _;
use lsp_types::request::Request as _;
use lsp_types::{
    CodeAction, CodeActionKind, CodeActionOrCommand, CodeActionParams,
    CodeActionProviderCapability, CodeActionResponse, Diagnostic, DiagnosticRelatedInformation,
    DiagnosticSeverity, DiagnosticTag, DidChangeTextDocumentParams, DidCloseTextDocumentParams,
    DidOpenTextDocumentParams, DocumentSymbol, DocumentSymbolParams, DocumentSymbolResponse,
    GotoDefinitionParams, GotoDefinitionResponse, Hover, HoverContents, HoverParams,
    HoverProviderCapability, InitializeParams, Location, MarkedString, NumberOrString, OneOf,
    Position, PublishDiagnosticsParams, Range, ServerCapabilities, SymbolKind,
    TextDocumentSyncCapability, TextDocumentSyncKind, TextEdit, Uri, WorkspaceEdit,
};

use crate::common::{LineIndex, NodeId, Span};
use crate::driver;
use crate::parser::ast::{self, Expr, Item, Stmt};
use crate::resolve::Definition;

// ── Per-document state ──────────────────────────────────────────────────────

struct DocumentState {
    source: String,
    check_result: driver::CheckResult,
}

/// Entry point — called from main when `--lsp` is passed.
pub fn run_server() {
    eprintln!("[alloy-lsp] server starting");
    let (connection, io_threads) = Connection::stdio();

    let server_capabilities = serde_json::to_value(ServerCapabilities {
        text_document_sync: Some(TextDocumentSyncCapability::Kind(TextDocumentSyncKind::FULL)),
        definition_provider: Some(OneOf::Left(true)),
        hover_provider: Some(HoverProviderCapability::Simple(true)),
        document_symbol_provider: Some(OneOf::Left(true)),
        code_action_provider: Some(CodeActionProviderCapability::Simple(true)),
        ..Default::default()
    })
    .unwrap();

    let init_params = connection.initialize(server_capabilities).unwrap();
    let _init_params: InitializeParams = serde_json::from_value(init_params).unwrap();

    eprintln!("[alloy-lsp] initialized");
    main_loop(&connection);
    eprintln!("[alloy-lsp] shutting down");

    io_threads.join().unwrap();
}

// ── Main loop ────────────────────────────────────────────────────────────────

fn main_loop(connection: &Connection) {
    let mut documents: HashMap<String, DocumentState> = HashMap::new();

    for msg in &connection.receiver {
        match msg {
            Message::Request(req) => {
                if connection.handle_shutdown(&req).unwrap_or(false) {
                    return;
                }
                eprintln!("[alloy-lsp] req: {}", req.method);
                handle_request(connection, &documents, req);
            }
            Message::Notification(not) => {
                eprintln!("[alloy-lsp] notif: {}", not.method);
                handle_notification(connection, &mut documents, not);
            }
            Message::Response(_) => {}
        }
    }
}

// ── Request dispatch ────────────────────────────────────────────────────────

fn handle_request(
    connection: &Connection,
    documents: &HashMap<String, DocumentState>,
    req: Request,
) {
    // Go-to-definition
    if req.method == lsp_types::request::GotoDefinition::METHOD {
        let (id, params) = req
            .extract::<GotoDefinitionParams>(lsp_types::request::GotoDefinition::METHOD)
            .unwrap();

        let result = handle_goto_definition(documents, &params);
        let resp = Response::new_ok(id, result);
        connection.sender.send(Message::Response(resp)).unwrap();
        return;
    }

    // Hover
    if req.method == lsp_types::request::HoverRequest::METHOD {
        let (id, params) = req
            .extract::<HoverParams>(lsp_types::request::HoverRequest::METHOD)
            .unwrap();

        let result = handle_hover(documents, &params);
        let resp = Response::new_ok(id, result);
        connection.sender.send(Message::Response(resp)).unwrap();
        return;
    }

    // Document symbols
    if req.method == lsp_types::request::DocumentSymbolRequest::METHOD {
        let (id, params) = req
            .extract::<DocumentSymbolParams>(lsp_types::request::DocumentSymbolRequest::METHOD)
            .unwrap();

        let result = handle_document_symbols(documents, &params);
        let resp = Response::new_ok(id, result);
        connection.sender.send(Message::Response(resp)).unwrap();
        return;
    }

    // Code actions
    if req.method == lsp_types::request::CodeActionRequest::METHOD {
        let (id, params) = req
            .extract::<CodeActionParams>(lsp_types::request::CodeActionRequest::METHOD)
            .unwrap();

        let result = handle_code_action(documents, &params);
        let resp = Response::new_ok(id, result);
        connection.sender.send(Message::Response(resp)).unwrap();
    }
}

// ── Notification dispatch ────────────────────────────────────────────────────

fn handle_notification(
    connection: &Connection,
    documents: &mut HashMap<String, DocumentState>,
    not: Notification,
) {
    // didOpen
    if let Ok(params) = not
        .clone()
        .extract::<DidOpenTextDocumentParams>(lsp_types::notification::DidOpenTextDocument::METHOD)
    {
        let uri = params.text_document.uri;
        let text = params.text_document.text;
        update_document(connection, documents, uri.clone(), text);
        recheck_siblings(connection, documents, &uri);
        return;
    }

    // didChange (full sync — we get the entire new text)
    if let Ok(params) = not.clone().extract::<DidChangeTextDocumentParams>(
        lsp_types::notification::DidChangeTextDocument::METHOD,
    ) {
        let uri = params.text_document.uri;
        if let Some(change) = params.content_changes.into_iter().last() {
            update_document(connection, documents, uri.clone(), change.text);
            recheck_siblings(connection, documents, &uri);
        }
        return;
    }

    // didClose — clear diagnostics and state
    if let Ok(params) = not.extract::<DidCloseTextDocumentParams>(
        lsp_types::notification::DidCloseTextDocument::METHOD,
    ) {
        let uri = params.text_document.uri;
        documents.remove(&uri.to_string());
        send_diagnostics(connection, uri, vec![]);
    }
}

/// Re-check all other open documents after a file changes, since they may
/// depend on the changed file via `use` imports.
fn recheck_siblings(
    connection: &Connection,
    documents: &mut HashMap<String, DocumentState>,
    changed_uri: &Uri,
) {
    let changed_key = changed_uri.to_string();
    let siblings: Vec<(String, String)> = documents
        .iter()
        .filter(|(k, _)| *k != &changed_key)
        .map(|(k, doc)| (k.clone(), doc.source.clone()))
        .collect();

    if !siblings.is_empty() {
        eprintln!(
            "[alloy-lsp] rechecking {} siblings after {}",
            siblings.len(),
            uri_filename(changed_uri)
        );
    }

    for (uri_str, source) in siblings {
        if let Ok(uri) = uri_str.parse::<Uri>() {
            update_document(connection, documents, uri, source);
        }
    }
}

/// Extract the filename portion from a URI for log messages.
fn uri_filename(uri: &Uri) -> &str {
    uri.as_str().rsplit('/').next().unwrap_or(uri.as_str())
}

/// Extract a filesystem path from an LSP `file://` URI.
fn uri_to_path(uri: &Uri) -> Option<PathBuf> {
    let s = uri.as_str();
    let path_str = s.strip_prefix("file://")?;
    let p = PathBuf::from(path_str);
    if p.exists() { Some(p) } else { None }
}

fn update_document(
    connection: &Connection,
    documents: &mut HashMap<String, DocumentState>,
    uri: Uri,
    source: String,
) {
    let t = std::time::Instant::now();
    let source_len = source.len();

    // Build overrides from ALL open documents so sibling modules use
    // in-memory content rather than stale disk reads.
    let mut overrides = HashMap::new();
    for (uri_str, doc_state) in documents.iter() {
        if let Some(path) = uri_str.strip_prefix("file://").map(PathBuf::from) {
            if let Ok(canonical) = path.canonicalize() {
                overrides.insert(canonical, doc_state.source.clone());
            }
        }
    }
    // Also insert the current source (may not yet be in `documents`).
    if let Some(path) = uri_to_path(&uri) {
        if let Ok(canonical) = path.canonicalize() {
            overrides.insert(canonical, source.clone());
        }
    }

    eprintln!(
        "[alloy-lsp] checking {} ({} bytes)...",
        uri_filename(&uri),
        source_len
    );

    // Safety: catch panics from the compiler pipeline so the server never crashes.
    let check_result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        match uri_to_path(&uri) {
            Some(path) => {
                // If this file is part of a project (has a main.aly/mod.aly sibling),
                // check it within the full module tree so cross-module imports resolve.
                match driver::find_project_root(&path) {
                    Some(root) => driver::run_check_in_project(&root, &path, &overrides),
                    None => driver::run_check_path(&path, &source, &overrides),
                }
            }
            None => driver::run_check(&source),
        }
    }));

    match check_result {
        Ok(result) => {
            eprintln!(
                "[alloy-lsp] checked {} ({} bytes, {} diags) in {:?}",
                uri_filename(&uri),
                source_len,
                result.diagnostics.len(),
                t.elapsed()
            );
            let lines = LineIndex::new(&source);
            let diagnostics: Vec<Diagnostic> = result
                .diagnostics
                .iter()
                .map(|d| to_lsp_diagnostic(d, &lines, &uri))
                .collect();
            send_diagnostics(connection, uri.clone(), diagnostics);
            documents.insert(
                uri.to_string(),
                DocumentState {
                    source,
                    check_result: result,
                },
            );
        }
        Err(payload) => {
            let panic_msg = payload
                .downcast_ref::<String>()
                .map(|s| s.as_str())
                .or_else(|| payload.downcast_ref::<&str>().copied())
                .unwrap_or("<unknown>");
            eprintln!(
                "[alloy-lsp] PANIC checking {} ({} bytes): {}",
                uri_filename(&uri),
                source_len,
                panic_msg
            );
            send_diagnostics(connection, uri, vec![]);
        }
    }
}

// ── Go-to-Definition ─────────────────────────────────────────────────────────

fn handle_goto_definition(
    documents: &HashMap<String, DocumentState>,
    params: &GotoDefinitionParams,
) -> Option<GotoDefinitionResponse> {
    let uri = &params.text_document_position_params.text_document.uri;
    let pos = params.text_document_position_params.position;
    let doc = documents.get(&uri.to_string())?;

    let resolved = doc.check_result.resolve_result.as_ref()?;
    let module = doc.check_result.module.as_ref()?;
    let lines = LineIndex::new(&doc.source);

    let offset = lines.lsp_to_offset(pos.line, pos.character);
    let node_id = find_node_at_offset(module, offset)?;

    // Look up usage → DefId → definition span
    let def_id = resolved.resolutions.get(&node_id)?;
    let definition = resolved.definitions.get(def_id)?;

    // Builtins have no source span
    if matches!(definition, Definition::Builtin { .. }) {
        return None;
    }

    let def_span = definition.span();
    if def_span.start == 0 && def_span.end == 0 {
        return None;
    }

    let range = span_to_range(def_span, &lines);
    Some(GotoDefinitionResponse::Scalar(Location {
        uri: uri.clone(),
        range,
    }))
}

// ── Hover ────────────────────────────────────────────────────────────────────

fn handle_hover(documents: &HashMap<String, DocumentState>, params: &HoverParams) -> Option<Hover> {
    let uri = &params.text_document_position_params.text_document.uri;
    let pos = params.text_document_position_params.position;
    let doc = documents.get(&uri.to_string())?;

    let type_result = doc.check_result.type_result.as_ref()?;
    let resolved = doc.check_result.resolve_result.as_ref()?;
    let effect_result = doc.check_result.effect_result.as_ref();
    let module = doc.check_result.module.as_ref()?;
    let lines = LineIndex::new(&doc.source);

    let offset = lines.lsp_to_offset(pos.line, pos.character);

    // 1. Definition-site hover: cursor on a function name at fn/impl/trait level
    if let Some(text) = fn_def_hover(module, offset, type_result, resolved, effect_result) {
        return Some(make_hover(text));
    }

    // 2. Find innermost expression node at offset
    let node_id = find_node_at_offset(module, offset)?;

    // 3. If the expression resolves to a function, show its full signature
    if let Some(def_id) = resolved.resolutions.get(&node_id) {
        if let Some(sig) = type_result.fn_sigs.get(def_id) {
            let throws = is_throws(*def_id, sig, effect_result);
            if let Some(f) = find_fn_def_by_name_span(*def_id, module, resolved) {
                let text = format_sig_with_names(f, sig, type_result, resolved, throws);
                return Some(make_hover(text));
            }
            let name = fn_name_from_def(*def_id, &resolved.definitions);
            let text = format_sig_no_names(&name, sig, type_result, resolved, throws);
            return Some(make_hover(text));
        }
    }

    // 4. If this is a method call, show the method's signature
    if let Some(def_id) = type_result.method_resolutions.get(&node_id) {
        if let Some(sig) = type_result.fn_sigs.get(def_id) {
            let throws = is_throws(*def_id, sig, effect_result);
            if let Some(f) = find_fn_def_by_name_span(*def_id, module, resolved) {
                let text = format_sig_with_names(f, sig, type_result, resolved, throws);
                return Some(make_hover(text));
            }
            let name = fn_name_from_def(*def_id, &resolved.definitions);
            let text = format_sig_no_names(&name, sig, type_result, resolved, throws);
            return Some(make_hover(text));
        }
    }

    // 5. Fall back to expression type
    let type_id = type_result.node_types.get(&node_id)?;
    let type_str = crate::types::format_type(*type_id, type_result, &resolved.definitions);
    Some(make_hover(type_str))
}

/// Check if a function throws — from declared sig or inferred effects.
fn is_throws(
    def_id: crate::resolve::DefId,
    sig: &crate::types::FnSig,
    effect_result: Option<&crate::effects::EffectCheckResult>,
) -> ThrowsInfo {
    if sig.throws {
        ThrowsInfo::Declared
    } else if let Some(er) = effect_result {
        if er.fn_effects.get(&def_id).map_or(false, |e| e.throws) {
            ThrowsInfo::Inferred
        } else {
            ThrowsInfo::No
        }
    } else {
        ThrowsInfo::No
    }
}

#[derive(Clone, Copy)]
enum ThrowsInfo {
    No,
    Declared,
    Inferred,
}

impl ThrowsInfo {
    fn suffix(self) -> &'static str {
        match self {
            ThrowsInfo::No => "",
            ThrowsInfo::Declared => " throws",
            ThrowsInfo::Inferred => " throws (inferred)",
        }
    }
}

fn make_hover(text: String) -> Hover {
    Hover {
        contents: HoverContents::Scalar(MarkedString::LanguageString(lsp_types::LanguageString {
            language: "alloy".to_string(),
            value: text,
        })),
        range: None,
    }
}

fn fn_name_from_def(
    def_id: crate::resolve::DefId,
    definitions: &HashMap<crate::resolve::DefId, Definition>,
) -> String {
    match definitions.get(&def_id) {
        Some(Definition::Fn { name, .. }) => name.clone(),
        _ => "?".to_string(),
    }
}

/// Walk module items to find function definitions where the cursor is on the name.
fn fn_def_hover(
    module: &ast::Module,
    offset: u32,
    type_result: &crate::types::TypeCheckResult,
    resolved: &crate::resolve::ResolveResult,
    effect_result: Option<&crate::effects::EffectCheckResult>,
) -> Option<String> {
    for item in &module.items {
        match &item.node {
            Item::Fn(f) => {
                if contains(f.name.span, offset) {
                    return format_fn_hover(f, type_result, resolved, effect_result);
                }
            }
            Item::Impl(i) => {
                for m in &i.methods {
                    if contains(m.node.name.span, offset) {
                        return format_fn_hover(&m.node, type_result, resolved, effect_result);
                    }
                }
            }
            Item::Trait(t) => {
                for m in &t.methods {
                    if contains(m.node.name.span, offset) {
                        return format_fn_hover(&m.node, type_result, resolved, effect_result);
                    }
                }
            }
            _ => {}
        }
    }
    None
}

/// Format a function signature for hover using AST param names + type checker sig.
fn format_fn_hover(
    f: &ast::FnDef,
    type_result: &crate::types::TypeCheckResult,
    resolved: &crate::resolve::ResolveResult,
    effect_result: Option<&crate::effects::EffectCheckResult>,
) -> Option<String> {
    for (def_id, def) in &resolved.definitions {
        if let Definition::Fn {
            name: def_name,
            span,
            ..
        } = def
        {
            if def_name == &f.name.name && *span == f.name.span {
                if let Some(sig) = type_result.fn_sigs.get(def_id) {
                    let throws = is_throws(*def_id, sig, effect_result);
                    return Some(format_sig_with_names(f, sig, type_result, resolved, throws));
                }
            }
        }
    }
    None
}

/// Build `fn name(param: Type, ...) -> RetType throws` using AST names + type info.
fn format_sig_with_names(
    f: &ast::FnDef,
    sig: &crate::types::FnSig,
    type_result: &crate::types::TypeCheckResult,
    resolved: &crate::resolve::ResolveResult,
    throws: ThrowsInfo,
) -> String {
    let mut all_params: Vec<String> = Vec::new();

    // Self parameter (for methods)
    if let Some(sp) = &f.self_param {
        all_params.push(match sp.node {
            ast::SelfParam::Owned => "self".to_string(),
            ast::SelfParam::Ref => "&self".to_string(),
            ast::SelfParam::RefMut => "&var self".to_string(),
        });
    }

    // Regular parameters with names + types
    for (param, &ty) in f.params.iter().zip(sig.param_types.iter()) {
        let name = param_name(&param.node.pattern.node);
        let ty_str = crate::types::format_type(ty, type_result, &resolved.definitions);
        all_params.push(format!("{}: {}", name, ty_str));
    }

    let ret = crate::types::format_type(sig.ret, type_result, &resolved.definitions);
    let throws_str = throws.suffix();
    if ret == "()" {
        format!(
            "fn {}({}){}",
            f.name.name,
            all_params.join(", "),
            throws_str
        )
    } else {
        format!(
            "fn {}({}) -> {}{}",
            f.name.name,
            all_params.join(", "),
            ret,
            throws_str
        )
    }
}

/// Format a function signature without param names (for stdlib/builtins).
fn format_sig_no_names(
    name: &str,
    sig: &crate::types::FnSig,
    type_result: &crate::types::TypeCheckResult,
    resolved: &crate::resolve::ResolveResult,
    throws: ThrowsInfo,
) -> String {
    let params: Vec<String> = sig
        .param_types
        .iter()
        .map(|&t| crate::types::format_type(t, type_result, &resolved.definitions))
        .collect();
    let ret = crate::types::format_type(sig.ret, type_result, &resolved.definitions);
    let throws_str = throws.suffix();
    if ret == "()" {
        format!("fn {}({}){}", name, params.join(", "), throws_str)
    } else {
        format!(
            "fn {}({}) -> {}{}",
            name,
            params.join(", "),
            ret,
            throws_str
        )
    }
}

/// Find a FnDef in the module by matching its DefId (via name span in definitions).
fn find_fn_def_by_name_span<'a>(
    def_id: crate::resolve::DefId,
    module: &'a ast::Module,
    resolved: &crate::resolve::ResolveResult,
) -> Option<&'a ast::FnDef> {
    let target_span = match resolved.definitions.get(&def_id)? {
        Definition::Fn { span, .. } => *span,
        _ => return None,
    };
    for item in &module.items {
        match &item.node {
            Item::Fn(f) if f.name.span == target_span => return Some(f),
            Item::Impl(i) => {
                for m in &i.methods {
                    if m.node.name.span == target_span {
                        return Some(&m.node);
                    }
                }
            }
            Item::Trait(t) => {
                for m in &t.methods {
                    if m.node.name.span == target_span {
                        return Some(&m.node);
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn param_name(pattern: &ast::Pattern) -> String {
    match pattern {
        ast::Pattern::Binding { name, .. } => name.name.clone(),
        ast::Pattern::Wildcard => "_".to_string(),
        _ => "_".to_string(),
    }
}

// ── Code Actions ─────────────────────────────────────────────────────────────

fn handle_code_action(
    documents: &HashMap<String, DocumentState>,
    params: &CodeActionParams,
) -> Option<CodeActionResponse> {
    let uri = &params.text_document.uri;
    let doc = documents.get(&uri.to_string())?;
    let lines = LineIndex::new(&doc.source);

    let mut actions: Vec<CodeActionOrCommand> = Vec::new();

    for lsp_diag in &params.context.diagnostics {
        // Only handle diagnostics with a code we recognize
        let code_str = match &lsp_diag.code {
            Some(NumberOrString::String(s)) => s.as_str(),
            _ => continue,
        };

        // Find the matching CheckDiagnostic by comparing (range, code)
        let check_diag = doc.check_result.diagnostics.iter().find(|cd| {
            let cd_range = span_to_range(cd.span, &lines);
            cd_range == lsp_diag.range
                && cd.code.as_ref().map(|c| match c {
                    driver::DiagnosticCode::UnusedBinding => "unused_binding",
                    driver::DiagnosticCode::UnnecessaryVar => "unnecessary_var",
                    driver::DiagnosticCode::WriteOnlyVariable => "write_only_variable",
                }) == Some(code_str)
        });

        let Some(check_diag) = check_diag else {
            continue;
        };

        match code_str {
            "unused_binding" | "write_only_variable" => {
                // Read the variable name from source, produce `_name`
                let span = check_diag.span;
                let name = &doc.source[span.start as usize..span.end as usize];
                if name.starts_with('_') {
                    continue; // already prefixed
                }
                let new_name = format!("_{}", name);
                let title = format!("Prefix with underscore: `{}`", new_name);

                let edit = TextEdit {
                    range: lsp_diag.range,
                    new_text: new_name,
                };
                let mut changes = HashMap::new();
                changes.insert(uri.clone(), vec![edit]);

                actions.push(CodeActionOrCommand::CodeAction(CodeAction {
                    title,
                    kind: Some(CodeActionKind::QUICKFIX),
                    diagnostics: Some(vec![lsp_diag.clone()]),
                    edit: Some(WorkspaceEdit {
                        changes: Some(changes),
                        ..Default::default()
                    }),
                    is_preferred: Some(true),
                    ..Default::default()
                }));
            }
            "unnecessary_var" => {
                // Replace the `var` keyword with `let`
                let fix_span = match check_diag.fix_span {
                    Some(s) => s,
                    None => continue,
                };
                let fix_range = span_to_range(fix_span, &lines);

                let edit = TextEdit {
                    range: fix_range,
                    new_text: "let".to_string(),
                };
                let mut changes = HashMap::new();
                changes.insert(uri.clone(), vec![edit]);

                actions.push(CodeActionOrCommand::CodeAction(CodeAction {
                    title: "Change to `let`".to_string(),
                    kind: Some(CodeActionKind::QUICKFIX),
                    diagnostics: Some(vec![lsp_diag.clone()]),
                    edit: Some(WorkspaceEdit {
                        changes: Some(changes),
                        ..Default::default()
                    }),
                    is_preferred: Some(true),
                    ..Default::default()
                }));
            }
            _ => {}
        }
    }

    Some(actions)
}

// ── Document Symbols ─────────────────────────────────────────────────────────

fn handle_document_symbols(
    documents: &HashMap<String, DocumentState>,
    params: &DocumentSymbolParams,
) -> Option<DocumentSymbolResponse> {
    let uri = &params.text_document.uri;
    let doc = documents.get(&uri.to_string())?;
    let module = doc.check_result.module.as_ref()?;
    let lines = LineIndex::new(&doc.source);

    let symbols: Vec<DocumentSymbol> = module
        .items
        .iter()
        .filter_map(|item| item_to_symbol(&item.node, item.span, &lines))
        .collect();

    Some(DocumentSymbolResponse::Nested(symbols))
}

#[allow(deprecated)] // DocumentSymbol.deprecated field
fn item_to_symbol(item: &Item, span: Span, lines: &LineIndex) -> Option<DocumentSymbol> {
    match item {
        Item::Fn(f) => Some(DocumentSymbol {
            name: f.name.name.clone(),
            detail: None,
            kind: SymbolKind::FUNCTION,
            tags: None,
            deprecated: None,
            range: span_to_range(span, lines),
            selection_range: span_to_range(f.name.span, lines),
            children: None,
        }),
        Item::Struct(s) => Some(DocumentSymbol {
            name: s.name.name.clone(),
            detail: None,
            kind: SymbolKind::STRUCT,
            tags: None,
            deprecated: None,
            range: span_to_range(span, lines),
            selection_range: span_to_range(s.name.span, lines),
            children: None,
        }),
        Item::Enum(e) => {
            let children: Vec<DocumentSymbol> = e
                .variants
                .iter()
                .map(|v| DocumentSymbol {
                    name: v.node.name.name.clone(),
                    detail: None,
                    kind: SymbolKind::ENUM_MEMBER,
                    tags: None,
                    deprecated: None,
                    range: span_to_range(v.span, lines),
                    selection_range: span_to_range(v.node.name.span, lines),
                    children: None,
                })
                .collect();
            Some(DocumentSymbol {
                name: e.name.name.clone(),
                detail: None,
                kind: SymbolKind::ENUM,
                tags: None,
                deprecated: None,
                range: span_to_range(span, lines),
                selection_range: span_to_range(e.name.span, lines),
                children: if children.is_empty() {
                    None
                } else {
                    Some(children)
                },
            })
        }
        Item::Trait(t) => {
            let children: Vec<DocumentSymbol> = t
                .methods
                .iter()
                .map(|m| DocumentSymbol {
                    name: m.node.name.name.clone(),
                    detail: None,
                    kind: SymbolKind::METHOD,
                    tags: None,
                    deprecated: None,
                    range: span_to_range(m.span, lines),
                    selection_range: span_to_range(m.node.name.span, lines),
                    children: None,
                })
                .collect();
            Some(DocumentSymbol {
                name: t.name.name.clone(),
                detail: None,
                kind: SymbolKind::INTERFACE,
                tags: None,
                deprecated: None,
                range: span_to_range(span, lines),
                selection_range: span_to_range(t.name.span, lines),
                children: if children.is_empty() {
                    None
                } else {
                    Some(children)
                },
            })
        }
        Item::Impl(i) => {
            let name = format_type_expr(&i.self_ty.node);
            let children: Vec<DocumentSymbol> = i
                .methods
                .iter()
                .map(|m| DocumentSymbol {
                    name: m.node.name.name.clone(),
                    detail: None,
                    kind: SymbolKind::METHOD,
                    tags: None,
                    deprecated: None,
                    range: span_to_range(m.span, lines),
                    selection_range: span_to_range(m.node.name.span, lines),
                    children: None,
                })
                .collect();
            Some(DocumentSymbol {
                name,
                detail: None,
                kind: SymbolKind::CLASS,
                tags: None,
                deprecated: None,
                range: span_to_range(span, lines),
                selection_range: span_to_range(i.self_ty.span, lines),
                children: if children.is_empty() {
                    None
                } else {
                    Some(children)
                },
            })
        }
        Item::Use(_) | Item::Error => None,
    }
}

fn format_type_expr(ty: &ast::TypeExpr) -> String {
    match ty {
        ast::TypeExpr::Named { path, .. } => path
            .iter()
            .map(|i| i.name.as_str())
            .collect::<Vec<_>>()
            .join("::"),
        ast::TypeExpr::Unit => "()".to_string(),
        _ => "impl".to_string(),
    }
}

// ── Find node at offset ──────────────────────────────────────────────────────

fn find_node_at_offset(module: &ast::Module, offset: u32) -> Option<NodeId> {
    let mut best: Option<(NodeId, Span)> = None;

    for item in &module.items {
        if !contains(item.span, offset) {
            continue;
        }
        walk_item(&item.node, item.span, item.id, offset, &mut best);
    }

    best.map(|(id, _)| id)
}

fn contains(span: Span, offset: u32) -> bool {
    offset >= span.start && offset < span.end
}

fn narrower(new: Span, current: &Option<(NodeId, Span)>) -> bool {
    match current {
        None => true,
        Some((_, old)) => {
            let new_len = new.end - new.start;
            let old_len = old.end - old.start;
            new_len < old_len
        }
    }
}

fn try_update(id: NodeId, span: Span, offset: u32, best: &mut Option<(NodeId, Span)>) {
    if contains(span, offset) && narrower(span, best) {
        *best = Some((id, span));
    }
}

fn walk_item(
    item: &Item,
    _span: Span,
    _id: NodeId,
    offset: u32,
    best: &mut Option<(NodeId, Span)>,
) {
    match item {
        Item::Fn(f) => {
            if let Some(body) = &f.body {
                walk_expr(body, offset, best);
            }
        }
        Item::Struct(_) | Item::Enum(_) | Item::Use(_) | Item::Error => {}
        Item::Trait(t) => {
            for m in &t.methods {
                if let Some(body) = &m.node.body {
                    walk_expr(body, offset, best);
                }
            }
        }
        Item::Impl(i) => {
            for m in &i.methods {
                if let Some(body) = &m.node.body {
                    walk_expr(body, offset, best);
                }
            }
        }
    }
}

fn walk_expr(expr: &ast::Spanned<Expr>, offset: u32, best: &mut Option<(NodeId, Span)>) {
    if !contains(expr.span, offset) {
        return;
    }
    try_update(expr.id, expr.span, offset, best);

    match &expr.node {
        Expr::Path(_) | Expr::Literal(_) | Expr::Continue | Expr::Error => {}

        Expr::Unary { operand, .. } => walk_expr(operand, offset, best),
        Expr::Binary { left, right, .. } => {
            walk_expr(left, offset, best);
            walk_expr(right, offset, best);
        }
        Expr::Call { callee, args } => {
            walk_expr(callee, offset, best);
            for a in args {
                walk_expr(a, offset, best);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            walk_expr(receiver, offset, best);
            for a in args {
                walk_expr(a, offset, best);
            }
        }
        Expr::Field { object, .. } => walk_expr(object, offset, best),
        Expr::Index { object, index } => {
            walk_expr(object, offset, best);
            walk_expr(index, offset, best);
        }
        Expr::StructLiteral { fields, rest, .. } => {
            for f in fields {
                walk_expr(&f.value, offset, best);
            }
            if let Some(r) = rest {
                walk_expr(r, offset, best);
            }
        }
        Expr::Tuple(elems) | Expr::Interpolation(elems) => {
            for e in elems {
                walk_expr(e, offset, best);
            }
        }
        Expr::Block(block) => walk_block(block, offset, best),
        Expr::If {
            condition,
            then_branch,
            else_branch,
        } => {
            walk_expr(condition, offset, best);
            walk_expr(then_branch, offset, best);
            if let Some(e) = else_branch {
                walk_expr(e, offset, best);
            }
        }
        Expr::Match { scrutinee, arms } => {
            walk_expr(scrutinee, offset, best);
            for arm in arms {
                walk_pattern(&arm.pattern, offset, best);
                if let Some(g) = &arm.guard {
                    walk_expr(g, offset, best);
                }
                walk_expr(&arm.body, offset, best);
            }
        }
        Expr::Loop { body } | Expr::Try(body) => walk_expr(body, offset, best),
        Expr::While { condition, body } => {
            walk_expr(condition, offset, best);
            walk_expr(body, offset, best);
        }
        Expr::For {
            pattern,
            iterable,
            body,
        } => {
            walk_pattern(pattern, offset, best);
            walk_expr(iterable, offset, best);
            walk_expr(body, offset, best);
        }
        Expr::Return(e) | Expr::Break(e) => {
            if let Some(e) = e {
                walk_expr(e, offset, best);
            }
        }
        Expr::Raise(e) | Expr::Propagate(e) | Expr::Await(e) | Expr::AwaitBlocking(e) => {
            walk_expr(e, offset, best);
        }
        Expr::Closure { body, .. } => walk_expr(body, offset, best),
        Expr::Cast { expr, .. } => walk_expr(expr, offset, best),
        Expr::Range { start, end } => {
            walk_expr(start, offset, best);
            walk_expr(end, offset, best);
        }
    }
}

fn walk_pattern(pat: &ast::Spanned<ast::Pattern>, offset: u32, best: &mut Option<(NodeId, Span)>) {
    if !contains(pat.span, offset) {
        return;
    }
    try_update(pat.id, pat.span, offset, best);
    match &pat.node {
        ast::Pattern::Tuple(elems) | ast::Pattern::Or(elems) => {
            for p in elems {
                walk_pattern(p, offset, best);
            }
        }
        ast::Pattern::Struct { fields, .. } => {
            for f in fields {
                if let Some(p) = &f.pattern {
                    walk_pattern(p, offset, best);
                }
            }
        }
        ast::Pattern::Variant { fields, .. } => match fields {
            ast::VariantPatternFields::Positional(pats) => {
                for p in pats {
                    walk_pattern(p, offset, best);
                }
            }
            ast::VariantPatternFields::Named(named) => {
                for f in named {
                    if let Some(p) = &f.pattern {
                        walk_pattern(p, offset, best);
                    }
                }
            }
            ast::VariantPatternFields::Unit => {}
        },
        _ => {}
    }
}

fn walk_block(block: &ast::Block, offset: u32, best: &mut Option<(NodeId, Span)>) {
    for stmt in &block.stmts {
        if !contains(stmt.span, offset) {
            continue;
        }
        match &stmt.node {
            Stmt::Let(l) => {
                walk_pattern(&l.pattern, offset, best);
                walk_expr(&l.value, offset, best);
            }
            Stmt::Var(v) => {
                walk_pattern(&v.pattern, offset, best);
                if let Some(val) = &v.value {
                    walk_expr(val, offset, best);
                }
            }
            Stmt::Assign(a) => {
                walk_expr(&a.target, offset, best);
                walk_expr(&a.value, offset, best);
            }
            Stmt::AssignOp(a) => {
                walk_expr(&a.target, offset, best);
                walk_expr(&a.value, offset, best);
            }
            Stmt::Expr(e) => walk_expr(e, offset, best),
            Stmt::Error => {}
        }
    }
    if let Some(tail) = &block.tail_expr {
        walk_expr(tail, offset, best);
    }
}

// ── Diagnostics ──────────────────────────────────────────────────────────────

fn to_lsp_diagnostic(diag: &driver::CheckDiagnostic, lines: &LineIndex, uri: &Uri) -> Diagnostic {
    // Build the message, appending help text if present
    let message = match &diag.help {
        Some(help) => format!("{}\n\nhelp: {}", diag.message, help),
        None => diag.message.clone(),
    };

    // Build related_information from the secondary span
    let related_information = diag.related.as_ref().map(|rel| {
        vec![DiagnosticRelatedInformation {
            location: Location {
                uri: uri.clone(),
                range: span_to_range(rel.span, lines),
            },
            message: rel.message.clone(),
        }]
    });

    let code = diag.code.as_ref().map(|c| {
        NumberOrString::String(match c {
            driver::DiagnosticCode::UnusedBinding => "unused_binding".to_string(),
            driver::DiagnosticCode::UnnecessaryVar => "unnecessary_var".to_string(),
            driver::DiagnosticCode::WriteOnlyVariable => "write_only_variable".to_string(),
        })
    });

    let tags = match &diag.code {
        Some(
            driver::DiagnosticCode::UnusedBinding
            | driver::DiagnosticCode::WriteOnlyVariable
            | driver::DiagnosticCode::UnnecessaryVar,
        ) => Some(vec![DiagnosticTag::UNNECESSARY]),
        _ => None,
    };

    Diagnostic {
        range: span_to_range(diag.span, lines),
        severity: Some(if diag.is_warning {
            DiagnosticSeverity::WARNING
        } else {
            DiagnosticSeverity::ERROR
        }),
        code,
        source: Some("alloy".to_string()),
        message,
        related_information,
        tags,
        ..Default::default()
    }
}

fn send_diagnostics(connection: &Connection, uri: Uri, diagnostics: Vec<Diagnostic>) {
    let params = PublishDiagnosticsParams {
        uri,
        diagnostics,
        version: None,
    };
    let not = Notification::new(
        lsp_types::notification::PublishDiagnostics::METHOD.to_string(),
        params,
    );
    connection.sender.send(Message::Notification(not)).unwrap();
}

// ── Span ↔ Range conversion ─────────────────────────────────────────────────

fn span_to_range(span: Span, lines: &LineIndex) -> Range {
    let (start_line, start_char) = lines.offset_to_lsp(span.start);
    let (end_line, end_char) = lines.offset_to_lsp(span.end);
    Range {
        start: Position {
            line: start_line,
            character: start_char,
        },
        end: Position {
            line: end_line,
            character: end_char,
        },
    }
}

