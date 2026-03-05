use std::collections::{HashMap, HashSet};

use crate::common::{Ident, NodeId, Span, Spanned};
use crate::driver::ModuleId;
use crate::parser::ast::*;
use crate::stdlib::BuiltinRegistry;

// ── DefId ────────────────────────────────────────────────────────────────────

/// Unique identifier for a name-introducing construct.
/// Separate from `NodeId` — only declarations get a `DefId`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct DefId(pub u32);

// ── Definition ───────────────────────────────────────────────────────────────

/// What kind of thing a name refers to.
#[derive(Debug, Clone)]
pub enum Definition {
    Fn {
        def_id: DefId,
        name: String,
        span: Span,
    },
    Struct {
        def_id: DefId,
        name: String,
        span: Span,
    },
    Enum {
        def_id: DefId,
        name: String,
        span: Span,
    },
    Variant {
        def_id: DefId,
        parent_def_id: DefId,
        name: String,
        span: Span,
    },
    Trait {
        def_id: DefId,
        name: String,
        span: Span,
    },
    Local {
        def_id: DefId,
        name: String,
        mutable: bool,
        span: Span,
    },
    GenericParam {
        def_id: DefId,
        name: String,
        span: Span,
    },
    SelfParam {
        def_id: DefId,
        span: Span,
    },
    SelfType {
        def_id: DefId,
        span: Span,
    },
    UseAlias {
        def_id: DefId,
        name: String,
        span: Span,
        target_def_id: DefId,
    },
    Module {
        def_id: DefId,
        name: String,
        span: Span,
    },
    Builtin {
        def_id: DefId,
        name: String,
    },
}

impl Definition {
    pub fn def_id(&self) -> DefId {
        match self {
            Self::Fn { def_id, .. }
            | Self::Struct { def_id, .. }
            | Self::Enum { def_id, .. }
            | Self::Variant { def_id, .. }
            | Self::Trait { def_id, .. }
            | Self::Local { def_id, .. }
            | Self::GenericParam { def_id, .. }
            | Self::SelfParam { def_id, .. }
            | Self::SelfType { def_id, .. }
            | Self::UseAlias { def_id, .. }
            | Self::Module { def_id, .. }
            | Self::Builtin { def_id, .. } => *def_id,
        }
    }

    pub fn span(&self) -> Span {
        match self {
            Self::Fn { span, .. }
            | Self::Struct { span, .. }
            | Self::Enum { span, .. }
            | Self::Variant { span, .. }
            | Self::Trait { span, .. }
            | Self::Local { span, .. }
            | Self::GenericParam { span, .. }
            | Self::SelfParam { span, .. }
            | Self::SelfType { span, .. }
            | Self::UseAlias { span, .. }
            | Self::Module { span, .. } => *span,
            Self::Builtin { .. } => Span::synthetic(),
        }
    }
}

// ── Diagnostics ──────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub struct ResolveDiagnostic {
    pub span: Span,
    pub kind: ResolveDiagnosticKind,
}

#[derive(Debug, Clone)]
pub enum ResolveDiagnosticKind {
    Undefined { name: String },
    UndefinedMember { parent: String, member: String },
    DuplicateDefinition { name: String, first: Span },
    SelfTypeOutsideImpl,
    SelfOutsideMethod,
    PathTooLong { path: String },
    UnresolvedUse { path: String },
    PrivateItem { name: String, module: String },
}

// ── Result ───────────────────────────────────────────────────────────────────

pub struct ResolveResult {
    pub resolutions: HashMap<NodeId, DefId>,
    pub definitions: HashMap<DefId, Definition>,
    pub enum_variants: HashMap<DefId, HashMap<String, DefId>>,
    pub diagnostics: Vec<ResolveDiagnostic>,
    pub stdlib: BuiltinRegistry,
    /// Whether each item-level DefId was declared with `pub`.
    pub item_visibility: HashMap<DefId, bool>,
    /// UseAlias DefIds that were referenced via `record()`.
    pub used_imports: HashSet<DefId>,
    /// Level declared by each module (absent = L0).
    pub module_levels: HashMap<ModuleId, Level>,
    /// Maps item DefIds to the module they were defined in.
    pub item_module: HashMap<DefId, ModuleId>,
    /// Synthesized `default()` fn DefIds for structs with `#[derive(Default)]`.
    /// Maps struct_def_id → fn_def_id.
    pub derived_default_fns: HashMap<DefId, DefId>,
}

impl ResolveResult {
    pub fn has_errors(&self) -> bool {
        !self.diagnostics.is_empty()
    }

    /// Find the DefId for a function by name and span.
    /// Used by the effect checker, level checker, etc.
    pub fn find_fn_def_id(&self, name: &str, span: Span) -> Option<DefId> {
        for def in self.definitions.values() {
            if let Definition::Fn {
                def_id,
                name: n,
                span: s,
            } = def
            {
                if n == name && *s == span {
                    return Some(*def_id);
                }
            }
        }
        None
    }
}

// ── Scope stack ──────────────────────────────────────────────────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ScopeKind {
    Impl,
    Trait,
    Function,
    Block,
    ForLoop,
    MatchArm,
    Closure,
}

struct Scope {
    bindings: HashMap<String, DefId>,
    _kind: ScopeKind,
}

impl Scope {
    fn new(kind: ScopeKind) -> Self {
        Self {
            bindings: HashMap::new(),
            _kind: kind,
        }
    }
}

struct ScopeStack {
    scopes: Vec<Scope>,
}

impl ScopeStack {
    fn new() -> Self {
        Self { scopes: vec![] }
    }

    fn push(&mut self, kind: ScopeKind) {
        self.scopes.push(Scope::new(kind));
    }

    fn pop(&mut self) {
        self.scopes.pop().expect("cannot pop empty scope stack");
    }

    /// Define a name in the current (innermost) scope.
    /// Returns the previous DefId if there was already a binding with this name
    /// in the *same* scope.
    fn define(&mut self, name: String, def_id: DefId) -> Option<DefId> {
        self.scopes
            .last_mut()
            .expect("no active scope")
            .bindings
            .insert(name, def_id)
    }

    /// Look up a name, walking from innermost to outermost.
    fn lookup(&self, name: &str) -> Option<DefId> {
        for scope in self.scopes.iter().rev() {
            if let Some(&def_id) = scope.bindings.get(name) {
                return Some(def_id);
            }
        }
        None
    }
}

// ── Resolver ─────────────────────────────────────────────────────────────────

struct Resolver {
    scopes: ScopeStack,
    module_bindings: HashMap<String, DefId>,
    enum_variants: HashMap<DefId, HashMap<String, DefId>>,
    /// Static methods (no `self` param) per type: type DefId → (method_name → method DefId).
    assoc_fns: HashMap<DefId, HashMap<String, DefId>>,
    definitions: HashMap<DefId, Definition>,
    resolutions: HashMap<NodeId, DefId>,
    diagnostics: Vec<ResolveDiagnostic>,
    next_def_id: u32,
    current_self_type: Option<DefId>,
    stdlib: Option<BuiltinRegistry>,
    /// Per-module top-level bindings (used in resolve_tree).
    module_scopes: HashMap<ModuleId, HashMap<String, DefId>>,
    /// Maps module Definition DefIds back to ModuleIds.
    module_def_ids: HashMap<DefId, ModuleId>,
    /// Whether each item-level DefId was declared with `pub`.
    item_visibility: HashMap<DefId, bool>,
    /// Level declared by each module (absent = L0).
    module_levels: HashMap<ModuleId, Level>,
    /// Current module being resolved (set during resolve_tree passes).
    current_module_id: Option<ModuleId>,
    /// UseAlias DefIds that were referenced via `record()`.
    used_imports: HashSet<DefId>,
    /// Maps item DefIds to the module they were defined in.
    item_module: HashMap<DefId, ModuleId>,
    /// Synthesized `default()` fn DefIds for structs with `#[derive(Default)]`.
    derived_default_fns: HashMap<DefId, DefId>,
}

impl Resolver {
    fn new() -> Self {
        Self {
            scopes: ScopeStack::new(),
            module_bindings: HashMap::new(),
            enum_variants: HashMap::new(),
            assoc_fns: HashMap::new(),
            definitions: HashMap::new(),
            resolutions: HashMap::new(),
            diagnostics: vec![],
            next_def_id: 0,
            current_self_type: None,
            stdlib: None,
            module_scopes: HashMap::new(),
            module_def_ids: HashMap::new(),
            item_visibility: HashMap::new(),
            module_levels: HashMap::new(),
            current_module_id: None,
            used_imports: HashSet::new(),
            item_module: HashMap::new(),
            derived_default_fns: HashMap::new(),
        }
    }

    fn fresh_def_id(&mut self) -> DefId {
        let id = DefId(self.next_def_id);
        self.next_def_id += 1;
        id
    }

    fn register_def(&mut self, def: Definition) {
        self.definitions.insert(def.def_id(), def);
    }

    fn define_in_module(&mut self, name: String, def_id: DefId, span: Span) {
        if let Some(prev_id) = self.module_bindings.insert(name.clone(), def_id) {
            let first = self
                .definitions
                .get(&prev_id)
                .map(|d| d.span())
                .unwrap_or(Span::synthetic());
            self.diagnostics.push(ResolveDiagnostic {
                span,
                kind: ResolveDiagnosticKind::DuplicateDefinition { name, first },
            });
        }
    }

    fn define_local(&mut self, name: String, def_id: DefId, span: Span) {
        if let Some(prev_id) = self.scopes.define(name.clone(), def_id) {
            let first = self
                .definitions
                .get(&prev_id)
                .map(|d| d.span())
                .unwrap_or(Span::synthetic());
            self.diagnostics.push(ResolveDiagnostic {
                span,
                kind: ResolveDiagnosticKind::DuplicateDefinition { name, first },
            });
        }
    }

    fn lookup(&self, name: &str) -> Option<DefId> {
        self.scopes
            .lookup(name)
            .or_else(|| self.module_bindings.get(name).copied())
    }

    /// Follow a UseAlias to its target DefId (one hop).
    /// Targets are pre-resolved at construction time, so one hop always suffices.
    fn resolve_alias(&self, def_id: DefId) -> DefId {
        if let Some(Definition::UseAlias { target_def_id, .. }) = self.definitions.get(&def_id) {
            *target_def_id
        } else {
            def_id
        }
    }

    fn record(&mut self, node_id: NodeId, def_id: DefId) {
        if let Some(Definition::UseAlias { target_def_id, .. }) = self.definitions.get(&def_id) {
            self.used_imports.insert(def_id);
            self.resolutions.insert(node_id, *target_def_id);
        } else {
            self.resolutions.insert(node_id, def_id);
        }
    }

    /// Check if a cross-module access is allowed. Emits `PrivateItem` if the
    /// target module is L1+ and the target item is not `pub`.
    fn check_cross_module_visibility(
        &mut self,
        target_def_id: DefId,
        target_module_id: ModuleId,
        name: &str,
        span: Span,
        module_name: &str,
    ) -> bool {
        let target_level = self.module_levels.get(&target_module_id);
        if matches!(target_level, Some(Level::L1) | Some(Level::L2)) {
            let is_pub = self
                .item_visibility
                .get(&target_def_id)
                .copied()
                .unwrap_or(true);
            if !is_pub {
                self.diagnostics.push(ResolveDiagnostic {
                    span,
                    kind: ResolveDiagnosticKind::PrivateItem {
                        name: name.to_string(),
                        module: module_name.to_string(),
                    },
                });
                return false;
            }
        }
        true
    }

    fn finish(self) -> ResolveResult {
        ResolveResult {
            resolutions: self.resolutions,
            definitions: self.definitions,
            enum_variants: self.enum_variants,
            diagnostics: self.diagnostics,
            stdlib: self
                .stdlib
                .expect("stdlib must be registered before finish"),
            item_visibility: self.item_visibility,
            used_imports: self.used_imports,
            module_levels: self.module_levels,
            item_module: self.item_module,
            derived_default_fns: self.derived_default_fns,
        }
    }
}

// ── Public API ───────────────────────────────────────────────────────────────

/// Single-module resolve (backward-compatible). Used by tests and single-file programs.
pub fn resolve(module: &Module) -> ResolveResult {
    let mut r = Resolver::new();
    register_builtins(&mut r);
    // Set up a synthetic module so level declarations and item_module work
    let mid = ModuleId(0);
    r.current_module_id = Some(mid);
    if let Some(ref level) = module.level {
        r.module_levels.insert(mid, level.node);
    }
    collect_items(module, &mut r);
    resolve_module(module, &mut r);
    r.finish()
}

/// Multi-module resolve for the module tree.
///
/// Three passes using a swap pattern:
/// 1. Collect item definitions per module + register child module names
/// 2. Resolve `use` declarations (now module-aware)
/// 3. Resolve bodies per module
pub fn resolve_tree(tree: &crate::driver::ModuleTree) -> ResolveResult {
    let mut r = Resolver::new();
    register_builtins(&mut r);

    // Populate module levels from AST declarations
    for node in &tree.nodes {
        if let Some(ref level) = node.ast.level {
            r.module_levels.insert(node.id, level.node);
        }
    }

    // Save builtin bindings — each module starts with these
    let builtin_bindings = r.module_bindings.clone();

    // Pass 1: Collect item definitions per module
    for node in &tree.nodes {
        r.current_module_id = Some(node.id);
        let mut scope = builtin_bindings.clone();
        std::mem::swap(&mut r.module_bindings, &mut scope);

        collect_item_defs(&node.ast, &mut r);

        std::mem::swap(&mut r.module_bindings, &mut scope);
        r.module_scopes.insert(node.id, scope);
    }

    // Register child modules as Definition::Module in parent + sibling scopes
    for node in &tree.nodes {
        // Collect all child module def_ids first
        let mut child_defs: Vec<(String, DefId)> = Vec::new();
        for (child_name, &child_id) in &node.children {
            let def_id = r.fresh_def_id();
            let child_node = &tree.nodes[child_id.0 as usize];
            let span = child_node.ast.span;
            let def = Definition::Module {
                def_id,
                name: child_name.clone(),
                span,
            };
            r.module_def_ids.insert(def_id, child_id);
            r.register_def(def);

            // Insert module name into parent's scope
            if let Some(parent_scope) = r.module_scopes.get_mut(&node.id) {
                parent_scope.insert(child_name.clone(), def_id);
            }
            child_defs.push((child_name.clone(), def_id));
        }

        // Also insert each child module into all sibling scopes
        for (_, &sibling_id) in &node.children {
            if let Some(sibling_scope) = r.module_scopes.get_mut(&sibling_id) {
                for (name, def_id) in &child_defs {
                    sibling_scope.insert(name.clone(), *def_id);
                }
            }
        }
    }

    for node in &tree.nodes {
        r.current_module_id = Some(node.id);
        let mut scope = r.module_scopes.remove(&node.id).unwrap();
        std::mem::swap(&mut r.module_bindings, &mut scope);

        collect_uses(&node.ast, &mut r);

        std::mem::swap(&mut r.module_bindings, &mut scope);
        r.module_scopes.insert(node.id, scope);
    }

    for node in &tree.nodes {
        r.current_module_id = Some(node.id);
        let mut scope = r.module_scopes.remove(&node.id).unwrap();
        std::mem::swap(&mut r.module_bindings, &mut scope);

        resolve_module(&node.ast, &mut r);

        std::mem::swap(&mut r.module_bindings, &mut scope);
        r.module_scopes.insert(node.id, scope);
    }

    r.finish()
}

fn register_builtins(r: &mut Resolver) {
    for name in ["i32", "i64", "f32", "f64", "bool", "char", "String"] {
        let def_id = r.fresh_def_id();
        let def = Definition::Builtin {
            def_id,
            name: name.to_string(),
        };
        r.module_bindings.insert(name.to_string(), def_id);
        r.register_def(def);
    }

    // Build stdlib registry (allocates DefIds for all stdlib functions/methods)
    let stdlib = BuiltinRegistry::new(|| r.fresh_def_id());

    for (&name, &def_id) in &stdlib.functions {
        // Skip namespaced functions like "Vec::new" — handled in resolve_path
        if !name.contains("::") {
            r.module_bindings.insert(name.to_string(), def_id);
            r.register_def(Definition::Builtin {
                def_id,
                name: name.to_string(),
            });
        }
    }

    r.module_bindings.insert("Vec".to_string(), stdlib.vec_type);
    r.register_def(Definition::Builtin {
        def_id: stdlib.vec_type,
        name: "Vec".to_string(),
    });

    r.module_bindings.insert("Map".to_string(), stdlib.map_type);
    r.register_def(Definition::Builtin {
        def_id: stdlib.map_type,
        name: "Map".to_string(),
    });

    r.module_bindings.insert("Set".to_string(), stdlib.set_type);
    r.register_def(Definition::Builtin {
        def_id: stdlib.set_type,
        name: "Set".to_string(),
    });

    r.module_bindings
        .insert("Range".to_string(), stdlib.range_type);
    r.register_def(Definition::Builtin {
        def_id: stdlib.range_type,
        name: "Range".to_string(),
    });

    // Register Result<T, E> type + variant constructors
    r.module_bindings
        .insert("Result".to_string(), stdlib.result_type);
    r.register_def(Definition::Enum {
        def_id: stdlib.result_type,
        name: "Result".to_string(),
        span: Span::synthetic(),
    });
    r.module_bindings.insert("Ok".to_string(), stdlib.result_ok);
    r.register_def(Definition::Variant {
        def_id: stdlib.result_ok,
        parent_def_id: stdlib.result_type,
        name: "Ok".to_string(),
        span: Span::synthetic(),
    });
    r.module_bindings
        .insert("Err".to_string(), stdlib.result_err);
    r.register_def(Definition::Variant {
        def_id: stdlib.result_err,
        parent_def_id: stdlib.result_type,
        name: "Err".to_string(),
        span: Span::synthetic(),
    });
    let mut result_variants = HashMap::new();
    result_variants.insert("Ok".to_string(), stdlib.result_ok);
    result_variants.insert("Err".to_string(), stdlib.result_err);
    r.enum_variants.insert(stdlib.result_type, result_variants);

    // Register Option<T> type + variant constructors
    r.module_bindings
        .insert("Option".to_string(), stdlib.option_type);
    r.register_def(Definition::Enum {
        def_id: stdlib.option_type,
        name: "Option".to_string(),
        span: Span::synthetic(),
    });
    r.module_bindings
        .insert("Some".to_string(), stdlib.option_some);
    r.register_def(Definition::Variant {
        def_id: stdlib.option_some,
        parent_def_id: stdlib.option_type,
        name: "Some".to_string(),
        span: Span::synthetic(),
    });
    r.module_bindings
        .insert("None".to_string(), stdlib.option_none);
    r.register_def(Definition::Variant {
        def_id: stdlib.option_none,
        parent_def_id: stdlib.option_type,
        name: "None".to_string(),
        span: Span::synthetic(),
    });
    let mut option_variants = HashMap::new();
    option_variants.insert("Some".to_string(), stdlib.option_some);
    option_variants.insert("None".to_string(), stdlib.option_none);
    r.enum_variants.insert(stdlib.option_type, option_variants);

    // ParseError enum + variants
    r.module_bindings
        .insert("ParseError".to_string(), stdlib.parse_error_type);
    r.register_def(Definition::Enum {
        def_id: stdlib.parse_error_type,
        name: "ParseError".to_string(),
        span: Span::synthetic(),
    });
    // Variants are namespaced (not in module_bindings) — accessed via ParseError::InvalidInteger
    r.register_def(Definition::Variant {
        def_id: stdlib.parse_error_invalid_integer,
        parent_def_id: stdlib.parse_error_type,
        name: "InvalidInteger".to_string(),
        span: Span::synthetic(),
    });
    r.register_def(Definition::Variant {
        def_id: stdlib.parse_error_invalid_float,
        parent_def_id: stdlib.parse_error_type,
        name: "InvalidFloat".to_string(),
        span: Span::synthetic(),
    });
    r.register_def(Definition::Variant {
        def_id: stdlib.parse_error_invalid_bool,
        parent_def_id: stdlib.parse_error_type,
        name: "InvalidBool".to_string(),
        span: Span::synthetic(),
    });
    let mut parse_error_variants = HashMap::new();
    parse_error_variants.insert(
        "InvalidInteger".to_string(),
        stdlib.parse_error_invalid_integer,
    );
    parse_error_variants.insert("InvalidFloat".to_string(), stdlib.parse_error_invalid_float);
    parse_error_variants.insert("InvalidBool".to_string(), stdlib.parse_error_invalid_bool);
    r.enum_variants
        .insert(stdlib.parse_error_type, parse_error_variants);

    // IoError enum + variants
    r.module_bindings
        .insert("IoError".to_string(), stdlib.io_error_type);
    r.register_def(Definition::Enum {
        def_id: stdlib.io_error_type,
        name: "IoError".to_string(),
        span: Span::synthetic(),
    });
    r.register_def(Definition::Variant {
        def_id: stdlib.io_error_stdin_read_failed,
        parent_def_id: stdlib.io_error_type,
        name: "StdinReadFailed".to_string(),
        span: Span::synthetic(),
    });
    let mut io_error_variants = HashMap::new();
    io_error_variants.insert(
        "StdinReadFailed".to_string(),
        stdlib.io_error_stdin_read_failed,
    );
    r.enum_variants
        .insert(stdlib.io_error_type, io_error_variants);

    // Builtin traits: Eq, Hash
    r.register_def(Definition::Trait {
        def_id: stdlib.eq_trait,
        name: "Eq".to_string(),
        span: Span::synthetic(),
    });
    r.module_bindings.insert("Eq".to_string(), stdlib.eq_trait);

    r.register_def(Definition::Trait {
        def_id: stdlib.hash_trait,
        name: "Hash".to_string(),
        span: Span::synthetic(),
    });
    r.module_bindings
        .insert("Hash".to_string(), stdlib.hash_trait);

    r.register_def(Definition::Trait {
        def_id: stdlib.ord_trait,
        name: "Ord".to_string(),
        span: Span::synthetic(),
    });
    r.module_bindings
        .insert("Ord".to_string(), stdlib.ord_trait);

    r.register_def(Definition::Trait {
        def_id: stdlib.default_trait,
        name: "Default".to_string(),
        span: Span::synthetic(),
    });
    r.module_bindings
        .insert("Default".to_string(), stdlib.default_trait);

    r.register_def(Definition::Trait {
        def_id: stdlib.clone_trait,
        name: "Clone".to_string(),
        span: Span::synthetic(),
    });
    r.module_bindings
        .insert("Clone".to_string(), stdlib.clone_trait);
    r.register_def(Definition::Trait {
        def_id: stdlib.copy_trait,
        name: "Copy".to_string(),
        span: Span::synthetic(),
    });
    r.module_bindings
        .insert("Copy".to_string(), stdlib.copy_trait);

    r.stdlib = Some(stdlib);
}

// ── Pass 1: Collect module-level items ───────────────────────────────────────

fn collect_items(module: &Module, r: &mut Resolver) {
    collect_item_defs(module, r);
    collect_uses(module, r);
}

/// Sub-pass 1a: Register all item definitions (fn, struct, enum, trait, impl methods).
fn collect_item_defs(module: &Module, r: &mut Resolver) {
    for item in &module.items {
        match &item.node {
            Item::Fn(fn_def) => {
                let def_id = r.fresh_def_id();
                let def = Definition::Fn {
                    def_id,
                    name: fn_def.name.name.clone(),
                    span: fn_def.name.span,
                };
                r.item_visibility.insert(def_id, fn_def.is_public);
                if let Some(mid) = r.current_module_id {
                    r.item_module.insert(def_id, mid);
                }
                r.define_in_module(fn_def.name.name.clone(), def_id, fn_def.name.span);
                r.register_def(def);
            }
            Item::Struct(s) => {
                let def_id = r.fresh_def_id();
                let def = Definition::Struct {
                    def_id,
                    name: s.name.name.clone(),
                    span: s.name.span,
                };
                r.item_visibility.insert(def_id, s.is_public);
                if let Some(mid) = r.current_module_id {
                    r.item_module.insert(def_id, mid);
                }
                r.define_in_module(s.name.name.clone(), def_id, s.name.span);
                r.register_def(def);

                // Synthesize ::default() for #[derive(Default)]
                let has_derive_default = s.attributes.iter().any(|attr| {
                    attr.node.name == "derive" && attr.node.args.iter().any(|a| a == "Default")
                });
                if has_derive_default {
                    let fn_def_id = r.fresh_def_id();
                    r.register_def(Definition::Fn {
                        def_id: fn_def_id,
                        name: format!("{}::default", s.name.name),
                        span: s.name.span,
                    });
                    r.item_visibility.insert(fn_def_id, s.is_public);
                    r.assoc_fns
                        .entry(def_id)
                        .or_default()
                        .insert("default".to_string(), fn_def_id);
                    r.derived_default_fns.insert(def_id, fn_def_id);
                }
            }
            Item::Enum(e) => {
                let def_id = r.fresh_def_id();
                let def = Definition::Enum {
                    def_id,
                    name: e.name.name.clone(),
                    span: e.name.span,
                };
                r.item_visibility.insert(def_id, e.is_public);
                if let Some(mid) = r.current_module_id {
                    r.item_module.insert(def_id, mid);
                }
                r.define_in_module(e.name.name.clone(), def_id, e.name.span);
                r.register_def(def);

                // Register each variant under the enum
                let mut variants = HashMap::new();
                for variant in &e.variants {
                    let v_id = r.fresh_def_id();
                    let v_def = Definition::Variant {
                        def_id: v_id,
                        parent_def_id: def_id,
                        name: variant.node.name.name.clone(),
                        span: variant.node.name.span,
                    };
                    variants.insert(variant.node.name.name.clone(), v_id);
                    r.register_def(v_def);
                }
                r.enum_variants.insert(def_id, variants);
            }
            Item::Trait(t) => {
                let def_id = r.fresh_def_id();
                let def = Definition::Trait {
                    def_id,
                    name: t.name.name.clone(),
                    span: t.name.span,
                };
                r.item_visibility.insert(def_id, t.is_public);
                if let Some(mid) = r.current_module_id {
                    r.item_module.insert(def_id, mid);
                }
                r.define_in_module(t.name.name.clone(), def_id, t.name.span);
                r.register_def(def);

                // Register trait methods as Definition::Fn so type checker can find them
                for method in &t.methods {
                    let m_id = r.fresh_def_id();
                    let m_def = Definition::Fn {
                        def_id: m_id,
                        name: method.node.name.name.clone(),
                        span: method.node.name.span,
                    };
                    r.register_def(m_def);
                }
            }
            Item::Use(_) => {}
            Item::Impl(i) => {
                // Extract the type DefId for building assoc_fns
                let type_def_id = if let TypeExpr::Named { path, .. } = &i.self_ty.node {
                    if path.len() == 1 {
                        r.lookup(&path[0].name)
                    } else {
                        None
                    }
                } else {
                    None
                };

                // Register methods so the type checker can find them by name+span
                for method in &i.methods {
                    let def_id = r.fresh_def_id();
                    let def = Definition::Fn {
                        def_id,
                        name: method.node.name.name.clone(),
                        span: method.node.name.span,
                    };
                    // Don't define_in_module — methods aren't top-level names
                    r.register_def(def);
                    // Track which module this method belongs to (for field visibility)
                    if let Some(mid) = r.current_module_id {
                        r.item_module.insert(def_id, mid);
                    }

                    // Track static methods (no self param) for Type::method resolution
                    if method.node.self_param.is_none() {
                        if let Some(ty_did) = type_def_id {
                            r.assoc_fns
                                .entry(ty_did)
                                .or_default()
                                .insert(method.node.name.name.clone(), def_id);
                        }
                    }
                }
            }
            Item::Error => {}
        }
    }
}

/// Sub-pass 1b: Resolve `use` declarations now that all item defs are known.
fn collect_uses(module: &Module, r: &mut Resolver) {
    for item in &module.items {
        if let Item::Use(u) = &item.node {
            collect_use(u, r);
        }
    }
}

fn collect_use(u: &UseDef, r: &mut Resolver) {
    let imported_name = if let Some(alias) = &u.alias {
        alias.name.clone()
    } else if let Some(last) = u.path.last() {
        last.name.clone()
    } else {
        return;
    };

    let span = u
        .alias
        .as_ref()
        .map(|a| a.span)
        .or_else(|| u.path.last().map(|i| i.span))
        .unwrap_or(Span::synthetic());

    // Try cross-module import for multi-segment paths (e.g., `use math::add`)
    if u.path.len() >= 2 {
        let first = &u.path[0];
        let first_def_id = r.module_bindings.get(&first.name).copied();

        if let Some(first_def_id) = first_def_id {
            let first_resolved = r.resolve_alias(first_def_id);
            let module_id = r.module_def_ids.get(&first_resolved).copied();

            if let Some(module_id) = module_id {
                // Walk through intermediate module segments (for 3+ segment paths)
                let mut current_module = module_id;
                let mut resolved = true;
                for segment in &u.path[1..u.path.len() - 1] {
                    let next = r
                        .module_scopes
                        .get(&current_module)
                        .and_then(|s| s.get(&segment.name).copied());
                    match next {
                        Some(def_id) => {
                            match r.module_def_ids.get(&r.resolve_alias(def_id)).copied() {
                                Some(mid) => current_module = mid,
                                None => {
                                    resolved = false;
                                    break;
                                }
                            }
                        }
                        None => {
                            resolved = false;
                            break;
                        }
                    }
                }

                if resolved {
                    let last = &u.path[u.path.len() - 1];
                    let target = r
                        .module_scopes
                        .get(&current_module)
                        .and_then(|s| s.get(&last.name).copied());

                    if let Some(target_def_id) = target {
                        // Visibility check: is the target pub in an L1+ module?
                        let resolved_target = r.resolve_alias(target_def_id);
                        let module_name = u.path[..u.path.len() - 1]
                            .iter()
                            .map(|i| i.name.as_str())
                            .collect::<Vec<_>>()
                            .join("::");
                        if !r.check_cross_module_visibility(
                            resolved_target,
                            current_module,
                            &last.name,
                            last.span,
                            &module_name,
                        ) {
                            return;
                        }
                        // Create UseAlias for cross-module imports
                        let alias_def_id = r.fresh_def_id();
                        let alias = Definition::UseAlias {
                            def_id: alias_def_id,
                            name: imported_name.clone(),
                            span,
                            target_def_id: resolved_target,
                        };
                        r.register_def(alias);
                        r.define_in_module(imported_name, alias_def_id, span);
                        return;
                    }
                }

                // Could not resolve through modules
                let full = u
                    .path
                    .iter()
                    .map(|i| i.name.as_str())
                    .collect::<Vec<_>>()
                    .join("::");
                r.diagnostics.push(ResolveDiagnostic {
                    span: u.path.last().unwrap().span,
                    kind: ResolveDiagnosticKind::UnresolvedUse { path: full },
                });
                return;
            }
        }
    }

    // Single-segment or non-module multi-segment: existing behavior
    if let Some(first) = u.path.first() {
        if r.module_bindings.get(&first.name).is_none() {
            let full = u
                .path
                .iter()
                .map(|i| i.name.as_str())
                .collect::<Vec<_>>()
                .join("::");
            r.diagnostics.push(ResolveDiagnostic {
                span: first.span,
                kind: ResolveDiagnosticKind::UnresolvedUse { path: full },
            });
            return;
        }
    }

    // Look up the target this same-module use refers to.
    // Should always succeed — line 824 verified the name exists.
    let target = u
        .path
        .first()
        .and_then(|p| r.module_bindings.get(&p.name).copied())
        .map(|id| r.resolve_alias(id));

    debug_assert!(
        target.is_some(),
        "same-module use: name verified at line 824"
    );

    if let Some(target_def_id) = target {
        let def_id = r.fresh_def_id();
        let def = Definition::UseAlias {
            def_id,
            name: imported_name.clone(),
            span,
            target_def_id,
        };
        r.define_in_module(imported_name, def_id, span);
        r.register_def(def);
    }
}

// ── Pass 2: Full AST walk ────────────────────────────────────────────────────

fn resolve_module(module: &Module, r: &mut Resolver) {
    for item in &module.items {
        resolve_item(&item.node, r);
    }
}

fn resolve_item(item: &Item, r: &mut Resolver) {
    match item {
        Item::Fn(f) => resolve_fn_def(f, r),
        Item::Struct(s) => resolve_struct_def(s, r),
        Item::Enum(e) => resolve_enum_def(e, r),
        Item::Trait(t) => resolve_trait_def(t, r),
        Item::Impl(i) => resolve_impl_block(i, r),
        Item::Use(_) | Item::Error => {}
    }
}

// ── Item resolvers ───────────────────────────────────────────────────────────

fn resolve_fn_def(f: &FnDef, r: &mut Resolver) {
    r.scopes.push(ScopeKind::Function);
    define_generic_params(&f.generic_params, r);

    if let Some(self_param) = &f.self_param {
        let def_id = r.fresh_def_id();
        let def = Definition::SelfParam {
            def_id,
            span: self_param.span,
        };
        r.define_local("self".to_string(), def_id, self_param.span);
        r.register_def(def);
        r.record(self_param.id, def_id);
    }

    for param in &f.params {
        if let Some(ty) = &param.node.ty {
            resolve_type_expr(ty, r);
        }
        resolve_pattern_bindings(&param.node.pattern, r);
    }

    if let Some(ret_ty) = &f.return_ty {
        resolve_type_expr(ret_ty, r);
    }

    resolve_effects(&f.effects, r);

    if let Some(body) = &f.body {
        resolve_expr(body, r);
    }

    r.scopes.pop();
}

fn resolve_struct_def(s: &StructDef, r: &mut Resolver) {
    r.scopes.push(ScopeKind::Block);
    define_generic_params(&s.generic_params, r);
    resolve_struct_fields(&s.fields, r);
    r.scopes.pop();
}

fn resolve_enum_def(e: &EnumDef, r: &mut Resolver) {
    r.scopes.push(ScopeKind::Block);
    define_generic_params(&e.generic_params, r);
    for variant in &e.variants {
        resolve_struct_fields(&variant.node.fields, r);
    }
    r.scopes.pop();
}

fn resolve_trait_def(t: &TraitDef, r: &mut Resolver) {
    r.scopes.push(ScopeKind::Trait);
    define_generic_params(&t.generic_params, r);

    let self_def_id = r.fresh_def_id();
    let self_def = Definition::SelfType {
        def_id: self_def_id,
        span: t.name.span,
    };
    r.define_local("Self".to_string(), self_def_id, t.name.span);
    r.register_def(self_def);

    let prev_self = r.current_self_type.replace(self_def_id);

    for method in &t.methods {
        resolve_fn_def(&method.node, r);
    }

    r.current_self_type = prev_self;
    r.scopes.pop();
}

fn resolve_impl_block(i: &ImplBlock, r: &mut Resolver) {
    r.scopes.push(ScopeKind::Impl);
    define_generic_params(&i.generic_params, r);
    resolve_type_expr(&i.self_ty, r);

    let self_def_id = r.fresh_def_id();
    let self_def = Definition::SelfType {
        def_id: self_def_id,
        span: i.self_ty.span,
    };
    r.define_local("Self".to_string(), self_def_id, i.self_ty.span);
    r.register_def(self_def);

    let prev_self = r.current_self_type.replace(self_def_id);

    if let Some(trait_ty) = &i.trait_ty {
        resolve_type_expr(trait_ty, r);
    }

    for method in &i.methods {
        resolve_fn_def(&method.node, r);
    }

    r.current_self_type = prev_self;
    r.scopes.pop();
}

// ── Helpers ──────────────────────────────────────────────────────────────────

fn define_generic_params(params: &[Spanned<GenericParam>], r: &mut Resolver) {
    for gp in params {
        let def_id = r.fresh_def_id();
        let def = Definition::GenericParam {
            def_id,
            name: gp.node.name.name.clone(),
            span: gp.node.name.span,
        };
        r.define_local(gp.node.name.name.clone(), def_id, gp.node.name.span);
        r.register_def(def);

        for bound in &gp.node.bounds {
            resolve_type_expr(bound, r);
        }
    }
}

fn resolve_effects(effects: &Effects, r: &mut Resolver) {
    if let Some(Some(throws_ty)) = &effects.throws {
        resolve_type_expr(throws_ty, r);
    }
}

fn resolve_struct_fields(fields: &StructFields, r: &mut Resolver) {
    match fields {
        StructFields::Named(field_defs) => {
            for field in field_defs {
                resolve_type_expr(&field.ty, r);
            }
        }
        StructFields::Positional(types) => {
            for (_, ty) in types {
                resolve_type_expr(ty, r);
            }
        }
        StructFields::Unit => {}
    }
}

// ── Path resolution ──────────────────────────────────────────────────────────

fn resolve_path(path: &[Ident], node_id: NodeId, r: &mut Resolver) {
    if path.is_empty() {
        return;
    }

    let first = &path[0];

    // Skip error idents from parser recovery
    if first.name == "<error>" {
        return;
    }

    if first.name == "Self" {
        if let Some(self_def_id) = r.current_self_type {
            r.record(node_id, self_def_id);
        } else {
            r.diagnostics.push(ResolveDiagnostic {
                span: first.span,
                kind: ResolveDiagnosticKind::SelfTypeOutsideImpl,
            });
        }
        return;
    }

    if first.name == "self" && path.len() == 1 {
        if let Some(def_id) = r.lookup("self") {
            r.record(node_id, def_id);
        } else {
            r.diagnostics.push(ResolveDiagnostic {
                span: first.span,
                kind: ResolveDiagnosticKind::SelfOutsideMethod,
            });
        }
        return;
    }

    match path.len() {
        1 => {
            if let Some(def_id) = r.lookup(&first.name) {
                r.record(node_id, def_id);
            } else {
                r.diagnostics.push(ResolveDiagnostic {
                    span: first.span,
                    kind: ResolveDiagnosticKind::Undefined {
                        name: first.name.clone(),
                    },
                });
            }
        }
        2 => {
            let second = &path[1];
            if let Some(parent_def_id) = r.lookup(&first.name) {
                let parent_resolved = r.resolve_alias(parent_def_id);
                // Mark parent import as used if it's a UseAlias (e.g., `use money::Money; Money::from_dollars(...)`)
                if let Some(Definition::UseAlias { .. }) = r.definitions.get(&parent_def_id) {
                    r.used_imports.insert(parent_def_id);
                }
                // Pre-compute module lookup (avoids borrow conflicts)
                let module_result =
                    r.module_def_ids
                        .get(&parent_resolved)
                        .copied()
                        .map(|module_id| {
                            let target = r
                                .module_scopes
                                .get(&module_id)
                                .and_then(|s| s.get(&second.name).copied());
                            (module_id, target)
                        });

                if let Some((module_id, target_opt)) = module_result {
                    if let Some(target_def_id) = target_opt {
                        let target_resolved = r.resolve_alias(target_def_id);
                        // Visibility check: is the target pub in an L1+ module?
                        if !r.check_cross_module_visibility(
                            target_resolved,
                            module_id,
                            &second.name,
                            second.span,
                            &first.name,
                        ) {
                            return;
                        }
                        r.record(node_id, target_def_id);
                    } else {
                        r.diagnostics.push(ResolveDiagnostic {
                            span: second.span,
                            kind: ResolveDiagnosticKind::UndefinedMember {
                                parent: first.name.clone(),
                                member: second.name.clone(),
                            },
                        });
                    }
                } else if let Some(variants) = r.enum_variants.get(&parent_resolved) {
                    if let Some(&variant_def_id) = variants.get(&second.name) {
                        r.record(node_id, variant_def_id);
                    } else {
                        r.diagnostics.push(ResolveDiagnostic {
                            span: second.span,
                            kind: ResolveDiagnosticKind::UndefinedMember {
                                parent: first.name.clone(),
                                member: second.name.clone(),
                            },
                        });
                    }
                } else if let Some(methods) = r.assoc_fns.get(&parent_resolved) {
                    if let Some(&method_def_id) = methods.get(&second.name) {
                        r.record(node_id, method_def_id);
                    } else {
                        r.diagnostics.push(ResolveDiagnostic {
                            span: second.span,
                            kind: ResolveDiagnosticKind::UndefinedMember {
                                parent: first.name.clone(),
                                member: second.name.clone(),
                            },
                        });
                    }
                } else if let Some(stdlib) = &r.stdlib {
                    let key = format!("{}::{}", first.name, second.name);
                    if let Some(&def_id) = stdlib.functions.get(key.as_str()) {
                        r.record(node_id, def_id);
                    } else {
                        r.diagnostics.push(ResolveDiagnostic {
                            span: second.span,
                            kind: ResolveDiagnosticKind::UndefinedMember {
                                parent: first.name.clone(),
                                member: second.name.clone(),
                            },
                        });
                    }
                } else {
                    r.diagnostics.push(ResolveDiagnostic {
                        span: second.span,
                        kind: ResolveDiagnosticKind::UndefinedMember {
                            parent: first.name.clone(),
                            member: second.name.clone(),
                        },
                    });
                }
            } else {
                r.diagnostics.push(ResolveDiagnostic {
                    span: first.span,
                    kind: ResolveDiagnosticKind::Undefined {
                        name: first.name.clone(),
                    },
                });
            }
        }
        _ => {
            if let Some(first_def_id) = r.lookup(&first.name) {
                if resolve_module_chain(path, first_def_id, node_id, r) {
                    return;
                }
            }
            let full = path
                .iter()
                .map(|i| i.name.as_str())
                .collect::<Vec<_>>()
                .join("::");
            r.diagnostics.push(ResolveDiagnostic {
                span: Span::new(
                    path[0].span.file_id,
                    path[0].span.start,
                    path.last().unwrap().span.end,
                ),
                kind: ResolveDiagnosticKind::PathTooLong { path: full },
            });
        }
    }
}

/// Walk a multi-segment path through module scopes (e.g., `a::b::item`).
/// Returns `true` if the first segment was a module (even if resolution errored).
fn resolve_module_chain(
    path: &[Ident],
    first_def_id: DefId,
    node_id: NodeId,
    r: &mut Resolver,
) -> bool {
    let first_resolved = r.resolve_alias(first_def_id);
    // Mark first segment import as used if it's a UseAlias
    if let Some(Definition::UseAlias { .. }) = r.definitions.get(&first_def_id) {
        r.used_imports.insert(first_def_id);
    }
    let module_id = match r.module_def_ids.get(&first_resolved).copied() {
        Some(id) => id,
        None => return false, // not a module — let caller handle
    };

    // Walk intermediate segments (must each be modules)
    let mut current_module = module_id;
    for i in 1..path.len() - 1 {
        let next = r
            .module_scopes
            .get(&current_module)
            .and_then(|s| s.get(&path[i].name).copied());
        match next {
            Some(def_id) => match r.module_def_ids.get(&r.resolve_alias(def_id)).copied() {
                Some(mid) => current_module = mid,
                None => {
                    r.diagnostics.push(ResolveDiagnostic {
                        span: path[i].span,
                        kind: ResolveDiagnosticKind::UndefinedMember {
                            parent: path[i - 1].name.clone(),
                            member: path[i].name.clone(),
                        },
                    });
                    return true;
                }
            },
            None => {
                r.diagnostics.push(ResolveDiagnostic {
                    span: path[i].span,
                    kind: ResolveDiagnosticKind::UndefinedMember {
                        parent: path[i - 1].name.clone(),
                        member: path[i].name.clone(),
                    },
                });
                return true;
            }
        }
    }

    // Resolve final segment
    let last = &path[path.len() - 1];
    let target = r
        .module_scopes
        .get(&current_module)
        .and_then(|s| s.get(&last.name).copied());

    if let Some(target_def_id) = target {
        r.record(node_id, target_def_id);
    } else {
        r.diagnostics.push(ResolveDiagnostic {
            span: last.span,
            kind: ResolveDiagnosticKind::UndefinedMember {
                parent: path[path.len() - 2].name.clone(),
                member: last.name.clone(),
            },
        });
    }
    true
}

// ── Type expression resolution ───────────────────────────────────────────────

fn resolve_type_expr(ty: &Spanned<TypeExpr>, r: &mut Resolver) {
    match &ty.node {
        TypeExpr::Named { path, type_args } => {
            resolve_path(path, ty.id, r);
            for ta in type_args {
                resolve_type_expr(ta, r);
            }
        }
        TypeExpr::Tuple(types) => {
            for t in types {
                resolve_type_expr(t, r);
            }
        }
        TypeExpr::Function {
            params,
            return_ty,
            effects,
        } => {
            for p in params {
                resolve_type_expr(p, r);
            }
            resolve_type_expr(return_ty, r);
            resolve_effects(effects, r);
        }
        TypeExpr::Ref(inner) | TypeExpr::RefMut(inner) => {
            resolve_type_expr(inner, r);
        }
        TypeExpr::Infer | TypeExpr::Unit | TypeExpr::Error => {}
    }
}

// ── Pattern resolution ───────────────────────────────────────────────────────

fn resolve_pattern_bindings(pattern: &Spanned<Pattern>, r: &mut Resolver) {
    resolve_pattern_bindings_with_var(pattern, r, false);
}

fn resolve_pattern_bindings_with_var(pattern: &Spanned<Pattern>, r: &mut Resolver, is_var: bool) {
    match &pattern.node {
        Pattern::Binding { mutable, name } => {
            // Check if this name resolves to a variant (e.g., `None`).
            // If so, treat it as a variant match rather than a new binding.
            if let Some(existing_def_id) = r.lookup(&name.name) {
                if matches!(
                    r.definitions.get(&existing_def_id),
                    Some(Definition::Variant { .. })
                ) {
                    r.record(pattern.id, existing_def_id);
                    return;
                }
            }
            let def_id = r.fresh_def_id();
            let def = Definition::Local {
                def_id,
                name: name.name.clone(),
                mutable: is_var || *mutable,
                span: name.span,
            };
            r.define_local(name.name.clone(), def_id, name.span);
            r.register_def(def);
        }
        Pattern::Tuple(pats) => {
            for pat in pats {
                resolve_pattern_bindings_with_var(pat, r, is_var);
            }
        }
        Pattern::Struct { path, fields, .. } => {
            resolve_path(path, pattern.id, r);
            for field in fields {
                if let Some(inner_pat) = &field.pattern {
                    resolve_pattern_bindings_with_var(inner_pat, r, is_var);
                } else {
                    // Shorthand: `Point { x }` — `x` becomes a binding
                    let def_id = r.fresh_def_id();
                    let def = Definition::Local {
                        def_id,
                        name: field.name.name.clone(),
                        mutable: is_var,
                        span: field.name.span,
                    };
                    r.define_local(field.name.name.clone(), def_id, field.name.span);
                    r.register_def(def);
                }
            }
        }
        Pattern::Variant { path, fields } => {
            resolve_path(path, pattern.id, r);
            match fields {
                VariantPatternFields::Named(field_pats) => {
                    for fp in field_pats {
                        if let Some(inner) = &fp.pattern {
                            resolve_pattern_bindings_with_var(inner, r, is_var);
                        } else {
                            let def_id = r.fresh_def_id();
                            let def = Definition::Local {
                                def_id,
                                name: fp.name.name.clone(),
                                mutable: is_var,
                                span: fp.name.span,
                            };
                            r.define_local(fp.name.name.clone(), def_id, fp.name.span);
                            r.register_def(def);
                        }
                    }
                }
                VariantPatternFields::Positional(pats) => {
                    for pat in pats {
                        resolve_pattern_bindings_with_var(pat, r, is_var);
                    }
                }
                VariantPatternFields::Unit => {}
            }
        }
        Pattern::Or(alternatives) => {
            // Each alternative should bind the same names.
            // For now, just define bindings from all of them.
            for alt in alternatives {
                resolve_pattern_bindings_with_var(alt, r, is_var);
            }
        }
        Pattern::Literal(_) | Pattern::Wildcard | Pattern::Error => {}
    }
}

// ── Expression resolution ────────────────────────────────────────────────────

fn resolve_expr(expr: &Spanned<Expr>, r: &mut Resolver) {
    match &expr.node {
        Expr::Path(path) => {
            resolve_path(path, expr.id, r);
        }
        Expr::StructLiteral { path, fields, rest } => {
            resolve_path(path, expr.id, r);
            for field in fields {
                resolve_expr(&field.value, r);
            }
            if let Some(rest_expr) = rest {
                resolve_expr(rest_expr, r);
            }
        }
        Expr::Block(block) => {
            r.scopes.push(ScopeKind::Block);
            resolve_block(block, r);
            r.scopes.pop();
        }
        Expr::If {
            condition,
            then_branch,
            else_branch,
        } => {
            resolve_expr(condition, r);
            resolve_expr(then_branch, r);
            if let Some(el) = else_branch {
                resolve_expr(el, r);
            }
        }
        Expr::Match { scrutinee, arms } => {
            resolve_expr(scrutinee, r);
            for arm in arms {
                r.scopes.push(ScopeKind::MatchArm);
                resolve_pattern_bindings(&arm.pattern, r);
                if let Some(guard) = &arm.guard {
                    resolve_expr(guard, r);
                }
                resolve_expr(&arm.body, r);
                r.scopes.pop();
            }
        }
        Expr::For {
            pattern,
            iterable,
            body,
        } => {
            resolve_expr(iterable, r);
            r.scopes.push(ScopeKind::ForLoop);
            resolve_pattern_bindings(pattern, r);
            resolve_expr(body, r);
            r.scopes.pop();
        }
        Expr::While { condition, body } => {
            resolve_expr(condition, r);
            resolve_expr(body, r);
        }
        Expr::Loop { body } => {
            resolve_expr(body, r);
        }
        Expr::Closure {
            params,
            return_ty,
            body,
        } => {
            r.scopes.push(ScopeKind::Closure);
            for param in params {
                if let Some(ty) = &param.node.ty {
                    resolve_type_expr(ty, r);
                }
                resolve_pattern_bindings(&param.node.pattern, r);
            }
            if let Some(ret_ty) = return_ty {
                resolve_type_expr(ret_ty, r);
            }
            resolve_expr(body, r);
            r.scopes.pop();
        }
        Expr::Binary { left, right, .. } => {
            resolve_expr(left, r);
            resolve_expr(right, r);
        }
        Expr::Unary { operand, .. } => {
            resolve_expr(operand, r);
        }
        Expr::Call { callee, args } => {
            resolve_expr(callee, r);
            for arg in args {
                resolve_expr(arg, r);
            }
        }
        Expr::MethodCall {
            receiver,
            type_args,
            args,
            ..
        } => {
            resolve_expr(receiver, r);
            for ta in type_args {
                resolve_type_expr(ta, r);
            }
            for arg in args {
                resolve_expr(arg, r);
            }
        }
        Expr::Field { object, .. } => {
            resolve_expr(object, r);
        }
        Expr::Index { object, index } => {
            resolve_expr(object, r);
            resolve_expr(index, r);
        }
        Expr::Tuple(exprs) => {
            for e in exprs {
                resolve_expr(e, r);
            }
        }
        Expr::Return(val) | Expr::Break(val) => {
            if let Some(v) = val {
                resolve_expr(v, r);
            }
        }
        Expr::Try(e)
        | Expr::Propagate(e)
        | Expr::Await(e)
        | Expr::AwaitBlocking(e)
        | Expr::Raise(e) => {
            resolve_expr(e, r);
        }
        Expr::Cast { expr: e, ty } => {
            resolve_expr(e, r);
            resolve_type_expr(ty, r);
        }
        Expr::Interpolation(parts) => {
            for part in parts {
                resolve_expr(part, r);
            }
        }
        Expr::Range { start, end } => {
            resolve_expr(start, r);
            resolve_expr(end, r);
        }
        Expr::Literal(_) | Expr::Continue | Expr::Error => {}
    }
}

// ── Statement / block resolution ─────────────────────────────────────────────

fn resolve_block(block: &Block, r: &mut Resolver) {
    for stmt in &block.stmts {
        resolve_stmt(&stmt.node, r);
    }
    if let Some(tail) = &block.tail_expr {
        resolve_expr(tail, r);
    }
}

fn resolve_stmt(stmt: &Stmt, r: &mut Resolver) {
    match stmt {
        Stmt::Let(binding) => {
            // Resolve value FIRST (before binding is in scope)
            resolve_expr(&binding.value, r);
            if let Some(ty) = &binding.ty {
                resolve_type_expr(ty, r);
            }
            resolve_pattern_bindings(&binding.pattern, r);
        }
        Stmt::Var(binding) => {
            if let Some(val) = &binding.value {
                resolve_expr(val, r);
            }
            if let Some(ty) = &binding.ty {
                resolve_type_expr(ty, r);
            }
            resolve_pattern_bindings_with_var(&binding.pattern, r, true);
        }
        Stmt::Assign(a) => {
            resolve_expr(&a.target, r);
            resolve_expr(&a.value, r);
        }
        Stmt::AssignOp(a) => {
            resolve_expr(&a.target, r);
            resolve_expr(&a.value, r);
        }
        Stmt::Expr(e) => {
            resolve_expr(e, r);
        }
        Stmt::Error => {}
    }
}

// ── Tests ────────────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;

    /// Helper: parse source, resolve, return result.
    fn resolve_str(source: &str) -> ResolveResult {
        let parse_result = crate::parser::parse(source);
        assert!(
            !parse_result.has_errors(),
            "parse errors: {:?}",
            parse_result.diagnostics
        );
        resolve(&parse_result.module)
    }

    fn assert_no_errors(result: &ResolveResult) {
        assert!(
            result.diagnostics.is_empty(),
            "unexpected errors: {:?}",
            result.diagnostics
        );
    }

    fn assert_has_error(result: &ResolveResult, expected: &str) {
        let found = result.diagnostics.iter().any(|d| {
            let msg = format!("{:?}", d.kind);
            msg.contains(expected)
        });
        assert!(
            found,
            "expected error containing '{}', got: {:?}",
            expected, result.diagnostics
        );
    }

    // ── Forward references ───────────────────────────────────────────────

    #[test]
    fn forward_reference_fn() {
        let r = resolve_str(
            "fn main() { foo() }
             fn foo() { }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn forward_reference_struct() {
        let r = resolve_str(
            "fn make() -> Point { }
             struct Point { x: i32, y: i32 }",
        );
        // Point is used in return type before it's defined — should resolve
        // Note: i32 won't resolve (it's a builtin, not user-defined) but
        // we still get the Point resolution
        assert!(r.diagnostics.iter().all(|d| {
            // Only i32 errors are acceptable
            matches!(&d.kind, ResolveDiagnosticKind::Undefined { name } if name == "i32")
        }));
    }

    // ── Undefined names ──────────────────────────────────────────────────

    #[test]
    fn undefined_name() {
        let r = resolve_str("fn main() { foo() }");
        // "foo" is called but never defined (it IS defined as `main`, not `foo`)
        // Wait — `foo()` is `Call { callee: Path(["foo"]), args: [] }`
        // `foo` would be undefined since only `main` is defined
        assert_has_error(&r, "foo");
    }

    #[test]
    fn undefined_in_expr() {
        let r = resolve_str("fn f() { let x = y; }");
        assert_has_error(&r, "y");
    }

    // ── Duplicate definitions ────────────────────────────────────────────

    #[test]
    fn duplicate_fn() {
        let r = resolve_str("fn foo() {} fn foo() {}");
        assert_has_error(&r, "DuplicateDefinition");
    }

    // ── Enum variant paths ───────────────────────────────────────────────

    #[test]
    fn enum_variant_resolves() {
        let r = resolve_str(
            "enum Shape { Circle, Rect }
             fn f() { let x = Shape::Circle; }",
        );
        assert_no_errors(&r);
        // Verify the Path node for Shape::Circle resolved to a Variant DefId
        let variant_resolutions: Vec<_> = r
            .resolutions
            .values()
            .filter(|def_id| matches!(r.definitions.get(def_id), Some(Definition::Variant { .. })))
            .collect();
        assert!(!variant_resolutions.is_empty());
    }

    #[test]
    fn unknown_variant() {
        let r = resolve_str(
            "enum Shape { Circle }
             fn f() { let x = Shape::Rect; }",
        );
        assert_has_error(&r, "Rect");
    }

    // ── Local scoping ────────────────────────────────────────────────────

    #[test]
    fn local_visible_after_declaration() {
        let r = resolve_str("fn f() { let x = 1; let y = x; }");
        assert_no_errors(&r);
    }

    #[test]
    fn local_not_visible_outside_block() {
        let r = resolve_str(
            "fn f() {
                { let inner = 1; }
                let z = inner;
            }",
        );
        assert_has_error(&r, "inner");
    }

    // ── Shadowing ────────────────────────────────────────────────────────

    #[test]
    fn shadowing_in_nested_scope() {
        let r = resolve_str(
            "fn f() {
                let x = 1;
                {
                    let x = 2;
                    let y = x;
                }
                let z = x;
            }",
        );
        assert_no_errors(&r);
    }

    // ── Self / Self ──────────────────────────────────────────────────────

    #[test]
    fn self_in_method() {
        let r = resolve_str(
            "struct Foo {}
             impl Foo {
                fn bar(&self) { self }
             }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn self_type_in_impl() {
        let r = resolve_str(
            "struct Foo {}
             impl Foo {
                fn new() -> Self { }
             }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn self_outside_method() {
        let r = resolve_str("fn f() { self }");
        assert_has_error(&r, "SelfOutsideMethod");
    }

    #[test]
    fn self_type_outside_impl() {
        let r = resolve_str("fn f() -> Self { }");
        assert_has_error(&r, "SelfTypeOutsideImpl");
    }

    // ── Let ordering ─────────────────────────────────────────────────────

    #[test]
    fn let_value_resolved_before_binding() {
        // `let x = x;` with no prior x → error
        let r = resolve_str("fn f() { let x = x; }");
        assert_has_error(&r, "Undefined");
    }

    #[test]
    fn let_value_sees_outer_scope() {
        // `let x = x;` with x in outer scope → OK (shadows)
        let r = resolve_str(
            "fn f(x: i32) {
                let x = x;
            }",
        );
        // x as param is visible, then shadowed
        // i32 won't resolve but that's fine
        let non_builtin_errors: Vec<_> = r
            .diagnostics
            .iter()
            .filter(
                |d| !matches!(&d.kind, ResolveDiagnosticKind::Undefined { name } if name == "i32"),
            )
            .collect();
        assert!(non_builtin_errors.is_empty(), "{:?}", non_builtin_errors);
    }

    // ── Pattern bindings ─────────────────────────────────────────────────

    #[test]
    fn tuple_pattern_bindings() {
        let r = resolve_str(
            "fn f() {
                let (a, b) = (1, 2);
                let c = a;
                let d = b;
            }",
        );
        assert_no_errors(&r);
    }

    // ── Match arm scoping ────────────────────────────────────────────────

    #[test]
    fn match_arm_scoping() {
        let r = resolve_str(
            "enum Opt { Some, None }
             fn f() {
                match Opt::Some {
                    Opt::Some => { let v = 1; }
                    Opt::None => { let w = v; }
                }
            }",
        );
        // `v` from first arm should NOT be visible in second arm
        assert_has_error(&r, "Undefined");
    }

    // ── Generic params ───────────────────────────────────────────────────

    #[test]
    fn generic_param_in_type_and_body() {
        let r = resolve_str("fn identity<T>(x: T) -> T { x }");
        assert_no_errors(&r);
    }

    // ── For loop scoping ─────────────────────────────────────────────────

    #[test]
    fn for_loop_binding() {
        let r = resolve_str(
            "fn f() {
                for i in items {
                    let x = i;
                }
            }",
        );
        // `items` is undefined, but `i` should be visible in the body
        assert!(r.diagnostics.iter().all(|d| {
            matches!(&d.kind, ResolveDiagnosticKind::Undefined { name } if name == "items")
        }));
    }

    #[test]
    fn for_binding_not_visible_after() {
        let r = resolve_str(
            "fn f() {
                for i in items { }
                let x = i;
            }",
        );
        // `i` should not be visible after the for loop
        let has_i_error = r
            .diagnostics
            .iter()
            .any(|d| matches!(&d.kind, ResolveDiagnosticKind::Undefined { name } if name == "i"));
        assert!(has_i_error);
    }

    // ── Closures ─────────────────────────────────────────────────────────

    #[test]
    fn closure_captures_outer() {
        let r = resolve_str(
            "fn f() {
                let x = 1;
                let c = |y| x;
            }",
        );
        assert_no_errors(&r);
    }

    // ── Use aliases ──────────────────────────────────────────────────────

    #[test]
    fn use_alias() {
        let r = resolve_str(
            "struct FooBar {}
             use FooBar as FB;
             fn f() -> FB { }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn use_unresolved() {
        let r = resolve_str("use nonexistent;");
        assert_has_error(&r, "UnresolvedUse");
    }

    // ── Integration ──────────────────────────────────────────────────────

    #[test]
    fn integration_multi_item() {
        let r = resolve_str(
            "struct Point { x: f64, y: f64 }

             enum Shape {
                Circle(f64),
                Rect { w: f64, h: f64 },
             }

             trait Drawable {
                fn draw(&self);
             }

             impl Drawable for Point {
                fn draw(&self) { self }
             }

             fn area(s: Shape) -> f64 {
                match s {
                    Shape::Circle(r) => r,
                    Shape::Rect { w, h } => w,
                }
             }

             fn main() {
                let p = Point { x: 1.0, y: 2.0 };
                let a = area(Shape::Circle(5.0));
             }",
        );
        // Only builtin type errors (f64) should remain
        for d in &r.diagnostics {
            match &d.kind {
                ResolveDiagnosticKind::Undefined { name } => {
                    assert!(name == "f64", "unexpected undefined: {}", name);
                }
                other => panic!("unexpected diagnostic: {:?}", other),
            }
        }
    }

    // ── Cross-module resolution ─────────────────────────────────────────

    mod tree_tests {
        use super::*;
        use std::fs;
        use std::path::PathBuf;

        fn setup_temp_dir(name: &str) -> PathBuf {
            let dir = std::env::temp_dir().join(format!("alloy_resolve_test_{}", name));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).unwrap();
            dir
        }

        fn resolve_tree_files(dir: &PathBuf) -> ResolveResult {
            let main_path = dir.join("main.aly");
            let tree = crate::driver::ModuleTree::build(&main_path).unwrap();
            resolve_tree(&tree)
        }

        #[test]
        fn cross_module_use_resolves() {
            let dir = setup_temp_dir("cross_module_use");
            fs::write(
                dir.join("main.aly"),
                "use math::add;\nfn main() { add(1, 2) }",
            )
            .unwrap();
            fs::write(
                dir.join("math.aly"),
                "fn add(x: i32, y: i32) -> i32 { x + y }",
            )
            .unwrap();

            let result = resolve_tree_files(&dir);
            assert_no_errors(&result);

            // `add` in main should resolve to the same DefId as the fn in math
            let add_def = result
                .definitions
                .values()
                .find(|d| matches!(d, Definition::Fn { name, .. } if name == "add"))
                .unwrap();
            let add_def_id = add_def.def_id();

            // The `add(1, 2)` call's callee should resolve to that DefId
            let resolved_to_add = result
                .resolutions
                .values()
                .any(|&def_id| def_id == add_def_id);
            assert!(resolved_to_add, "add() call should resolve to math::add");

            let _ = fs::remove_dir_all(&dir);
        }

        #[test]
        fn cross_module_qualified_path() {
            let dir = setup_temp_dir("cross_module_path");
            fs::write(dir.join("main.aly"), "fn main() { math::add(1, 2) }").unwrap();
            fs::write(
                dir.join("math.aly"),
                "fn add(x: i32, y: i32) -> i32 { x + y }",
            )
            .unwrap();

            let result = resolve_tree_files(&dir);
            assert_no_errors(&result);

            let _ = fs::remove_dir_all(&dir);
        }

        #[test]
        fn cross_module_struct_import() {
            let dir = setup_temp_dir("cross_module_struct");
            fs::write(
                dir.join("main.aly"),
                "use math::Point;\nfn main() { let p = Point { x: 1, y: 2 }; }",
            )
            .unwrap();
            fs::write(dir.join("math.aly"), "struct Point { x: i32, y: i32 }").unwrap();

            let result = resolve_tree_files(&dir);
            assert_no_errors(&result);

            let _ = fs::remove_dir_all(&dir);
        }

        #[test]
        fn cross_module_undefined_member() {
            let dir = setup_temp_dir("cross_module_undef");
            fs::write(dir.join("main.aly"), "use math::nonexistent;").unwrap();
            fs::write(dir.join("math.aly"), "fn add() {}").unwrap();

            let result = resolve_tree_files(&dir);
            assert_has_error(&result, "UnresolvedUse");

            let _ = fs::remove_dir_all(&dir);
        }

        #[test]
        fn cross_module_undefined_module() {
            let dir = setup_temp_dir("cross_module_no_mod");
            fs::write(dir.join("main.aly"), "use nomodule::thing;").unwrap();

            let result = resolve_tree_files(&dir);
            assert_has_error(&result, "UnresolvedUse");

            let _ = fs::remove_dir_all(&dir);
        }

        #[test]
        fn single_file_through_resolve_tree() {
            let dir = setup_temp_dir("single_file_tree");
            fs::write(dir.join("main.aly"), "fn main() { let x = 42; }").unwrap();

            let result = resolve_tree_files(&dir);
            assert_no_errors(&result);

            let _ = fs::remove_dir_all(&dir);
        }

        #[test]
        fn l1_private_fn_not_accessible_via_use() {
            let dir = setup_temp_dir("l1_private_use");
            fs::write(dir.join("main.aly"), "use math::secret;\nfn main() {}").unwrap();
            fs::write(dir.join("math.aly"), "level L1;\nfn secret() {}").unwrap();

            let result = resolve_tree_files(&dir);
            assert_has_error(&result, "PrivateItem");

            let _ = fs::remove_dir_all(&dir);
        }

        #[test]
        fn l1_public_fn_accessible() {
            let dir = setup_temp_dir("l1_public");
            fs::write(
                dir.join("main.aly"),
                "use math::add;\nfn main() { add(1, 2) }",
            )
            .unwrap();
            fs::write(
                dir.join("math.aly"),
                "level L1;\npub fn add(x: i32, y: i32) -> i32 { x + y }",
            )
            .unwrap();

            let result = resolve_tree_files(&dir);
            assert_no_errors(&result);

            let _ = fs::remove_dir_all(&dir);
        }

        #[test]
        fn l0_no_visibility_check() {
            let dir = setup_temp_dir("l0_no_vis");
            fs::write(dir.join("main.aly"), "use math::secret;\nfn main() {}").unwrap();
            fs::write(dir.join("math.aly"), "fn secret() {}").unwrap();

            let result = resolve_tree_files(&dir);
            assert_no_errors(&result);

            let _ = fs::remove_dir_all(&dir);
        }

        #[test]
        fn l1_private_fn_not_accessible_via_path() {
            let dir = setup_temp_dir("l1_private_path");
            fs::write(dir.join("main.aly"), "fn main() { math::secret() }").unwrap();
            fs::write(dir.join("math.aly"), "level L1;\nfn secret() {}").unwrap();

            let result = resolve_tree_files(&dir);
            assert_has_error(&result, "PrivateItem");

            let _ = fs::remove_dir_all(&dir);
        }
    }
}
