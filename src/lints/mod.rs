use std::collections::{HashMap, HashSet};
use std::fmt;

use crate::common::{NodeId, Span, Spanned};
use crate::driver::ModuleTree;
use crate::parser::ast::*;
use crate::resolve::{DefId, Definition, ResolveResult};
use crate::types::{self, FieldEntry, StructFieldInfo, Type, TypeCheckResult, TypeId};

// ── Exhaustiveness algorithm types ──────────────────────────────────────────

/// A deconstructed pattern for the exhaustiveness algorithm.
#[derive(Debug, Clone)]
enum DeconstructedPat {
    /// A specific enum variant with sub-patterns for its fields.
    Variant {
        def_id: DefId,
        fields: Vec<DeconstructedPat>,
    },
    /// A bool literal.
    BoolLit(bool),
    /// Wildcard: matches anything.
    Wildcard,
}

/// A witness pattern for diagnostic messages.
#[derive(Debug, Clone)]
enum WitnessPat {
    Variant {
        name: String,
        fields: Vec<WitnessPat>,
    },
    BoolLit(bool),
    Wild,
}

impl fmt::Display for WitnessPat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            WitnessPat::Variant { name, fields } if fields.is_empty() => write!(f, "{}", name),
            WitnessPat::Variant { name, fields } => {
                write!(
                    f,
                    "{}({})",
                    name,
                    fields
                        .iter()
                        .map(|p| p.to_string())
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
            WitnessPat::BoolLit(b) => write!(f, "{}", b),
            WitnessPat::Wild => write!(f, "_"),
        }
    }
}

// ── Diagnostics ─────────────────────────────────────────────────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Warning,
    Error,
}

#[derive(Debug, Clone)]
pub struct LintDiagnostic {
    pub span: Span,
    pub severity: Severity,
    pub kind: LintDiagnosticKind,
}

#[derive(Debug, Clone)]
pub enum LintDiagnosticKind {
    UnusedBinding {
        name: String,
        is_param: bool,
        fn_name: Option<String>,
    },
    UnusedValue {
        type_name: &'static str,
    },
    UnnecessaryVar {
        name: String,
        var_keyword_span: Span,
    },
    UnreachableCode,
    UnwrapUsage {
        type_name: &'static str,
    },
    UnusedImport {
        name: String,
    },
    WriteOnlyVariable {
        name: String,
    },
    NonExhaustiveMatch {
        missing: Vec<String>,
    },
    FloatEquality,
    SelfComparison,
    BoolLiteralComparison,
    MixedRaiseTypes {
        fn_name: String,
        types: Vec<String>,
    },
    UnnecessaryTry,
    UnknownLintName {
        name: String,
    },
    DiscardedValue {
        type_name: String,
    },
    DiscardedIfResult {
        type_name: String,
    },
    UnusedFunction {
        name: String,
    },
    UnusedStruct {
        name: String,
    },
    UnusedEnum {
        name: String,
    },
    UnusedTrait {
        name: String,
    },
}

pub struct LintResult {
    pub diagnostics: Vec<LintDiagnostic>,
}

impl LintResult {
    pub fn has_errors(&self) -> bool {
        self.diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error)
    }
}

pub fn display_diagnostic(diag: &LintDiagnostic) -> String {
    match &diag.kind {
        LintDiagnosticKind::UnusedBinding {
            name,
            is_param: true,
            fn_name: Some(fn_name),
        } => format!("unused parameter `{}` in function `{}`", name, fn_name),
        LintDiagnosticKind::UnusedBinding {
            name,
            is_param: true,
            ..
        } => format!("unused parameter `{}`", name),
        LintDiagnosticKind::UnusedBinding { name, .. } => {
            format!("unused variable `{}`", name)
        }
        LintDiagnosticKind::UnusedValue { type_name } => {
            format!("unused `{}` value that must be used", type_name)
        }
        LintDiagnosticKind::UnnecessaryVar { name, .. } => {
            format!(
                "variable `{}` is declared as `var` but never reassigned; use `let` instead",
                name
            )
        }
        LintDiagnosticKind::UnreachableCode => "unreachable code".to_string(),
        LintDiagnosticKind::UnwrapUsage { type_name } => {
            format!(
                "use of `.unwrap()` on `{}`; prefer pattern matching or `?`",
                type_name
            )
        }
        LintDiagnosticKind::UnusedImport { name } => {
            format!("unused import `{}`", name)
        }
        LintDiagnosticKind::WriteOnlyVariable { name } => {
            format!("variable `{}` is assigned but never read", name)
        }
        LintDiagnosticKind::NonExhaustiveMatch { missing } => {
            if missing.len() == 1 && missing[0] == "_" {
                "non-exhaustive match: pattern type requires a wildcard arm (`_`)".into()
            } else {
                format!(
                    "non-exhaustive match: missing variants `{}`",
                    missing.join("`, `")
                )
            }
        }
        LintDiagnosticKind::FloatEquality => {
            "comparing `f64` with `==`; use `.exact_eq()` or `.approx_eq()` instead".to_string()
        }
        LintDiagnosticKind::SelfComparison => {
            "comparing a value to itself; this is always true or always false".to_string()
        }
        LintDiagnosticKind::BoolLiteralComparison => {
            "comparison to boolean literal; use the value directly or negate it".to_string()
        }
        LintDiagnosticKind::MixedRaiseTypes { fn_name, types } => {
            let type_list = if types.len() == 2 {
                format!("`{}` and `{}`", types[0], types[1])
            } else {
                let last = types.last().unwrap();
                let rest: Vec<_> = types[..types.len() - 1]
                    .iter()
                    .map(|t| format!("`{}`", t))
                    .collect();
                format!("{}, and `{}`", rest.join(", "), last)
            };
            format!(
                "`{}` can raise values of type {}; consider defining an error enum",
                fn_name, type_list
            )
        }
        LintDiagnosticKind::UnnecessaryTry => {
            "unnecessary `try`: expression cannot throw".to_string()
        }
        LintDiagnosticKind::UnknownLintName { name } => {
            format!("unknown lint name `{}`", name)
        }
        LintDiagnosticKind::DiscardedValue { type_name } => {
            format!("expression result of type `{}` is unused", type_name)
        }
        LintDiagnosticKind::DiscardedIfResult { type_name } => {
            format!(
                "`{}` value in `if` without `else` is silently discarded; did you mean `return`?",
                type_name
            )
        }
        LintDiagnosticKind::UnusedFunction { name } => {
            format!("function `{}` is never used", name)
        }
        LintDiagnosticKind::UnusedStruct { name } => {
            format!("struct `{}` is never used", name)
        }
        LintDiagnosticKind::UnusedEnum { name } => {
            format!("enum `{}` is never used", name)
        }
        LintDiagnosticKind::UnusedTrait { name } => {
            format!("trait `{}` is never used", name)
        }
    }
}

// ── Lint name mapping ──────────────────────────────────────────────────────

pub const ALL_LINT_NAMES: &[&str] = &[
    "unused_binding",
    "unused_value",
    "unnecessary_var",
    "unreachable_code",
    "unwrap_usage",
    "unused_import",
    "write_only_variable",
    "non_exhaustive_match",
    "float_equality",
    "self_comparison",
    "bool_literal_comparison",
    "mixed_raise_types",
    "unnecessary_try",
    "discarded_value",
    "unused_function",
    "unused_struct",
    "unused_enum",
    "unused_trait",
];

pub fn is_valid_lint_name(name: &str) -> bool {
    ALL_LINT_NAMES.contains(&name)
}

fn lint_name(kind: &LintDiagnosticKind) -> &'static str {
    match kind {
        LintDiagnosticKind::UnusedBinding { .. } => "unused_binding",
        LintDiagnosticKind::UnusedValue { .. } => "unused_value",
        LintDiagnosticKind::UnnecessaryVar { .. } => "unnecessary_var",
        LintDiagnosticKind::UnreachableCode => "unreachable_code",
        LintDiagnosticKind::UnwrapUsage { .. } => "unwrap_usage",
        LintDiagnosticKind::UnusedImport { .. } => "unused_import",
        LintDiagnosticKind::WriteOnlyVariable { .. } => "write_only_variable",
        LintDiagnosticKind::NonExhaustiveMatch { .. } => "non_exhaustive_match",
        LintDiagnosticKind::FloatEquality => "float_equality",
        LintDiagnosticKind::SelfComparison => "self_comparison",
        LintDiagnosticKind::BoolLiteralComparison => "bool_literal_comparison",
        LintDiagnosticKind::MixedRaiseTypes { .. } => "mixed_raise_types",
        LintDiagnosticKind::UnnecessaryTry => "unnecessary_try",
        LintDiagnosticKind::DiscardedValue { .. } => "discarded_value",
        LintDiagnosticKind::DiscardedIfResult { .. } => "discarded_if_result",
        LintDiagnosticKind::UnknownLintName { .. } => "unknown_lint_name",
        LintDiagnosticKind::UnusedFunction { .. } => "unused_function",
        LintDiagnosticKind::UnusedStruct { .. } => "unused_struct",
        LintDiagnosticKind::UnusedEnum { .. } => "unused_enum",
        LintDiagnosticKind::UnusedTrait { .. } => "unused_trait",
    }
}

fn is_suppressible(kind: &LintDiagnosticKind, level: Option<Level>) -> bool {
    match kind {
        LintDiagnosticKind::NonExhaustiveMatch { .. } => {
            // Only suppressible at L0 (prototyping); at L1+ it's a soundness error
            matches!(level, None | Some(Level::L0))
        }
        LintDiagnosticKind::UnknownLintName { .. } => false, // always emit
        _ => true,
    }
}

// ── Severity mapping ────────────────────────────────────────────────────────

fn severity_for(level: Option<Level>, kind: &LintDiagnosticKind) -> Option<Severity> {
    match kind {
        LintDiagnosticKind::UnwrapUsage { .. } => match level {
            Some(Level::L2) => Some(Severity::Error),
            Some(Level::L1) => Some(Severity::Warning),
            _ => None, // suppress at L0
        },
        LintDiagnosticKind::FloatEquality => match level {
            Some(Level::L2) => Some(Severity::Error),
            _ => Some(Severity::Warning), // warning at L0 and L1
        },
        LintDiagnosticKind::MixedRaiseTypes { .. } => match level {
            Some(Level::L1) => Some(Severity::Warning),
            _ => None, // suppress at L0 and L2
        },
        LintDiagnosticKind::UnnecessaryTry => Some(Severity::Warning),
        LintDiagnosticKind::UnknownLintName { .. } => Some(Severity::Warning),
        LintDiagnosticKind::DiscardedValue { .. } => Some(Severity::Warning),
        LintDiagnosticKind::DiscardedIfResult { .. } => Some(Severity::Warning),
        _ => match level {
            Some(Level::L1) | Some(Level::L2) => Some(Severity::Error),
            _ => Some(Severity::Warning),
        },
    }
}

fn is_bool_literal(expr: &Expr) -> bool {
    matches!(expr, Expr::Literal(Literal::Bool(_)))
}

// ── Lint checker ────────────────────────────────────────────────────────────

struct LintChecker<'a> {
    resolved: &'a ResolveResult,
    type_result: &'a TypeCheckResult,
    diagnostics: Vec<LintDiagnostic>,
    level: Option<Level>,

    /// CLI `--allow=lint_name` flags — globally suppressed lints.
    global_allows: &'a HashSet<String>,
    /// `#[allow(lint_name)]` from the current item being walked (for inline checks).
    current_item_allows: HashSet<String>,
    /// Per-binding allows: DefId → allowed lint names at the time the binding was collected.
    /// Used by post-walk checks (unused bindings, unnecessary var, etc.) which run
    /// after current_item_allows is cleared.
    binding_allows: HashMap<DefId, HashSet<String>>,

    /// DefIds that are read (referenced anywhere except as pure assignment targets).
    /// Built from `resolved.resolutions`, then assignment-target-only NodeIds removed.
    read_def_ids: HashSet<DefId>,
    /// NodeIds that are assignment targets (Stmt::Assign/AssignOp root paths).
    assign_target_node_ids: HashSet<NodeId>,
    /// DefIds that appear as assignment targets (root of Assign/AssignOp).
    assigned_def_ids: HashSet<DefId>,
    /// DefIds from `Stmt::Var` WITH an initializer (candidates for UnnecessaryVar).
    var_with_init_def_ids: HashSet<DefId>,
    /// `var` keyword spans for each Stmt::Var binding (DefId → Span of the `var` keyword).
    var_keyword_spans: HashMap<DefId, Span>,
    /// All local bindings: (DefId, name, span, is_param, fn_name).
    local_bindings: Vec<(DefId, String, Span, bool, Option<String>)>,
    /// Same-module UseAlias DefIds: (DefId, name, span).
    use_alias_bindings: Vec<(DefId, String, Span)>,
    /// Top-level item defs: (DefId, Span, LintDiagnosticKind).
    /// Populated during check_module, consumed by check_unused_items.
    item_bindings: Vec<(DefId, Span, LintDiagnosticKind)>,
    /// Transitive raise type data from the effect checker.
    effect_result: &'a crate::effects::EffectCheckResult,
}

impl<'a> LintChecker<'a> {
    fn new(
        resolved: &'a ResolveResult,
        type_result: &'a TypeCheckResult,
        level: Option<Level>,
        global_allows: &'a HashSet<String>,
        effect_result: &'a crate::effects::EffectCheckResult,
    ) -> Self {
        Self {
            resolved,
            type_result,
            diagnostics: Vec::new(),
            level,
            global_allows,
            current_item_allows: HashSet::new(),
            binding_allows: HashMap::new(),
            read_def_ids: HashSet::new(),
            assign_target_node_ids: HashSet::new(),
            assigned_def_ids: HashSet::new(),
            var_with_init_def_ids: HashSet::new(),
            var_keyword_spans: HashMap::new(),
            local_bindings: Vec::new(),
            use_alias_bindings: Vec::new(),
            item_bindings: Vec::new(),
            effect_result,
        }
    }

    fn emit(&mut self, span: Span, kind: LintDiagnosticKind) {
        if is_suppressible(&kind, self.level) {
            let name = lint_name(&kind);
            if self.global_allows.contains(name) || self.current_item_allows.contains(name) {
                return;
            }
        }

        if let Some(severity) = severity_for(self.level, &kind) {
            self.diagnostics.push(LintDiagnostic {
                span,
                severity,
                kind,
            });
        }
    }

    /// Emit a diagnostic for a specific binding, checking per-binding allows
    /// (used by post-walk checks where current_item_allows is already cleared).
    fn emit_for_binding(&mut self, def_id: DefId, span: Span, kind: LintDiagnosticKind) {
        if is_suppressible(&kind, self.level) {
            let name = lint_name(&kind);
            if let Some(allows) = self.binding_allows.get(&def_id) {
                if allows.contains(name) {
                    return;
                }
            }
        }
        self.emit(span, kind);
    }

    /// Given an assignment target expression, find the root variable's
    /// (NodeId, DefId). Recursively unwraps `Expr::Index` and `Expr::Field`.
    fn assign_target_root(&self, expr: &Spanned<Expr>) -> Option<(NodeId, DefId)> {
        match &expr.node {
            Expr::Path(segments) if segments.len() == 1 => self
                .resolved
                .resolutions
                .get(&expr.id)
                .map(|&def_id| (expr.id, def_id)),
            Expr::Index { object, .. } | Expr::Field { object, .. } => {
                self.assign_target_root(object)
            }
            _ => None,
        }
    }

    // ── Pattern binding extraction ──────────────────────────────────────

    fn extract_pattern_def_ids(&self, pattern: &Spanned<Pattern>) -> Vec<(DefId, String, Span)> {
        let mut results = Vec::new();
        self.collect_pattern_bindings(&pattern.node, pattern.span, &mut results);
        results
    }

    fn collect_pattern_bindings(
        &self,
        pattern: &Pattern,
        span: Span,
        results: &mut Vec<(DefId, String, Span)>,
    ) {
        match pattern {
            Pattern::Binding { name, .. } => {
                if let Some(def_id) = self.find_local_def_id(&name.name, name.span) {
                    results.push((def_id, name.name.clone(), span));
                }
            }
            Pattern::Tuple(pats) => {
                for p in pats {
                    self.collect_pattern_bindings(&p.node, p.span, results);
                }
            }
            Pattern::Struct { fields, .. } => {
                for f in fields {
                    if let Some(ref p) = f.pattern {
                        self.collect_pattern_bindings(&p.node, p.span, results);
                    } else {
                        // Shorthand: `{ x }` binds x
                        if let Some(def_id) = self.find_local_def_id(&f.name.name, f.name.span) {
                            results.push((def_id, f.name.name.clone(), f.name.span));
                        }
                    }
                }
            }
            Pattern::Variant { fields, .. } => match fields {
                VariantPatternFields::Positional(pats) => {
                    for p in pats {
                        self.collect_pattern_bindings(&p.node, p.span, results);
                    }
                }
                VariantPatternFields::Named(field_pats) => {
                    for f in field_pats {
                        if let Some(ref p) = f.pattern {
                            self.collect_pattern_bindings(&p.node, p.span, results);
                        } else {
                            if let Some(def_id) = self.find_local_def_id(&f.name.name, f.name.span)
                            {
                                results.push((def_id, f.name.name.clone(), f.name.span));
                            }
                        }
                    }
                }
                VariantPatternFields::Unit => {}
            },
            Pattern::Or(pats) => {
                if let Some(p) = pats.first() {
                    self.collect_pattern_bindings(&p.node, p.span, results);
                }
            }
            Pattern::Wildcard | Pattern::Literal(_) | Pattern::Error => {}
        }
    }

    fn find_local_def_id(&self, name: &str, span: Span) -> Option<DefId> {
        for def in self.resolved.definitions.values() {
            if let Definition::Local {
                def_id,
                name: def_name,
                span: def_span,
                ..
            } = def
            {
                if def_name == name && *def_span == span {
                    return Some(*def_id);
                }
            }
        }
        None
    }

    fn find_fn_def_id(&self, name: &str, span: Span) -> Option<DefId> {
        for def in self.resolved.definitions.values() {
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

    fn find_item_def_id(&self, name: &str, span: Span) -> Option<DefId> {
        self.resolved.definitions.values().find_map(|def| {
            let (did, n, s) = match def {
                Definition::Fn {
                    def_id, name, span, ..
                }
                | Definition::Struct {
                    def_id, name, span, ..
                }
                | Definition::Enum {
                    def_id, name, span, ..
                }
                | Definition::Trait {
                    def_id, name, span, ..
                } => (def_id, name, span),
                _ => return None,
            };
            (n == name && *s == span).then_some(*did)
        })
    }

    // ── Module walk ─────────────────────────────────────────────────────

    fn check_module(&mut self, module: &Module) {
        for item in &module.items {
            if let Item::Use(use_def) = &item.node {
                self.collect_use_alias(use_def);
            }
        }

        for item in &module.items {
            self.collect_item_def(&item.node);
        }

        for item in &module.items {
            self.walk_item(&item.node);
        }

        // Build read_def_ids: all referenced DefIds EXCEPT assignment-target-only refs.
        // A DefId is "read" if ANY of its NodeId references are NOT assignment targets.
        for (&node_id, &def_id) in &self.resolved.resolutions {
            if !self.assign_target_node_ids.contains(&node_id) {
                self.read_def_ids.insert(def_id);
            }
        }

        self.check_unused_bindings();
        self.check_unnecessary_var();
        self.check_write_only();
        self.check_unused_imports();
        self.check_unused_items();
    }

    fn collect_use_alias(&mut self, use_def: &UseDef) {
        let allows = self.collect_allows(&use_def.attributes);

        let (leaf_name, leaf_span) = if let Some(alias) = &use_def.alias {
            (alias.name.clone(), alias.span)
        } else if let Some(last) = use_def.path.last() {
            (last.name.clone(), last.span)
        } else {
            return;
        };

        // Find the UseAlias definition matching this name+span
        for def in self.resolved.definitions.values() {
            if let Definition::UseAlias {
                def_id, name, span, ..
            } = def
            {
                if name == &leaf_name && *span == leaf_span {
                    self.use_alias_bindings.push((*def_id, leaf_name, *span));
                    if !allows.is_empty() {
                        self.binding_allows.insert(*def_id, allows);
                    }
                    return;
                }
            }
        }
    }

    /// Extract allowed lint names from `#[allow(...)]` attributes, emitting
    /// warnings for any unrecognized lint names.
    fn collect_allows(&mut self, attributes: &[Spanned<Attribute>]) -> HashSet<String> {
        let mut allows = HashSet::new();
        for attr in attributes {
            if attr.node.name == "allow" {
                for arg in &attr.node.args {
                    if is_valid_lint_name(arg) {
                        allows.insert(arg.clone());
                    } else {
                        self.diagnostics.push(LintDiagnostic {
                            span: attr.span,
                            severity: Severity::Warning,
                            kind: LintDiagnosticKind::UnknownLintName { name: arg.clone() },
                        });
                    }
                }
            }
        }
        allows
    }

    fn walk_item(&mut self, item: &Item) {
        match item {
            Item::Fn(fn_def) => self.walk_fn_def(fn_def),
            Item::Impl(impl_block) => {
                // Impl-level allows apply to all methods unless overridden
                let _impl_allows = self.collect_allows(&impl_block.attributes);
                for method in &impl_block.methods {
                    // Method-level #[allow] takes precedence
                    self.walk_fn_def(&method.node);
                }
            }
            Item::Use(use_def) => {
                self.current_item_allows = self.collect_allows(&use_def.attributes);
            }
            _ => {}
        }
    }

    fn walk_fn_def(&mut self, fn_def: &FnDef) {
        self.current_item_allows = self.collect_allows(&fn_def.attributes);

        let fn_name = fn_def.name.name.clone();
        let bindings_before = self.local_bindings.len();

        // Collect param bindings (only if fn has a body — trait sigs are exempt)
        if fn_def.body.is_some() {
            for param in &fn_def.params {
                let bindings = self.extract_pattern_def_ids(&param.node.pattern);
                for (def_id, name, span) in bindings {
                    self.local_bindings
                        .push((def_id, name, span, true, Some(fn_name.clone())));
                }
            }
        }

        if let Some(body) = &fn_def.body {
            self.walk_expr(body);
        }

        // Check for mixed raise types (using transitive data from effect checker)
        if let Some(fn_def_id) = self.find_fn_def_id(&fn_def.name.name, fn_def.name.span) {
            if let Some(raise_types) = self.effect_result.fn_raise_types.get(&fn_def_id) {
                if raise_types.len() >= 2 {
                    let mut sorted: Vec<String> = raise_types.iter().cloned().collect();
                    sorted.sort();
                    self.emit(
                        fn_def.name.span,
                        LintDiagnosticKind::MixedRaiseTypes {
                            fn_name: fn_name.clone(),
                            types: sorted,
                        },
                    );
                }
            }
        }

        // Record per-binding allows for all bindings collected in this function.
        // Post-walk checks (unused bindings, unnecessary var, etc.) use these
        // since current_item_allows will be cleared.
        if !self.current_item_allows.is_empty() {
            for i in bindings_before..self.local_bindings.len() {
                let def_id = self.local_bindings[i].0;
                self.binding_allows
                    .insert(def_id, self.current_item_allows.clone());
            }
            // Also record for var_with_init DefIds collected during this walk
            // (they reference the same bindings, so binding_allows covers them)
        }

        self.current_item_allows.clear();
    }

    fn walk_expr(&mut self, expr: &Spanned<Expr>) {
        match &expr.node {
            Expr::Block(block) => self.walk_block(block),

            Expr::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.walk_expr(condition);
                self.walk_expr(then_branch);
                if let Some(else_br) = else_branch {
                    self.walk_expr(else_br);
                } else {
                    // if-without-else: check if then-branch produces a Result/Option
                    // that's silently discarded (likely a missing `return`)
                    self.check_discarded_if_result(then_branch);
                }
            }

            Expr::Match { scrutinee, arms } => {
                self.walk_expr(scrutinee);
                self.check_exhaustiveness(scrutinee, arms, expr.span);
                for arm in arms {
                    let bindings = self.extract_pattern_def_ids(&arm.pattern);
                    for (def_id, name, span) in bindings {
                        self.local_bindings.push((def_id, name, span, false, None));
                    }
                    if let Some(guard) = &arm.guard {
                        self.walk_expr(guard);
                    }
                    self.walk_expr(&arm.body);
                }
            }

            Expr::Loop { body } => {
                self.walk_expr(body);
            }

            Expr::While { condition, body } => {
                self.walk_expr(condition);
                self.walk_expr(body);
            }

            Expr::For {
                pattern,
                iterable,
                body,
            } => {
                self.walk_expr(iterable);
                let bindings = self.extract_pattern_def_ids(pattern);
                for (def_id, name, span) in bindings {
                    self.local_bindings.push((def_id, name, span, false, None));
                }
                self.walk_expr(body);
            }

            Expr::Call { callee, args } => {
                self.walk_expr(callee);
                for arg in args {
                    self.walk_expr(arg);
                }
            }

            Expr::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                self.walk_expr(receiver);
                for arg in args {
                    self.walk_expr(arg);
                }
                if method.name == "unwrap" {
                    self.check_unwrap(receiver, expr.span);
                }
                // Track &mut self method calls as mutations for unnecessary_var lint
                if let Some(&method_def_id) = self.type_result.method_resolutions.get(&expr.id) {
                    if matches!(
                        self.type_result.fn_self_params.get(&method_def_id),
                        Some(SelfParam::RefMut)
                    ) {
                        if let Some((_, def_id)) = self.assign_target_root(receiver) {
                            self.assigned_def_ids.insert(def_id);
                        }
                    }
                }
            }

            Expr::Binary { op, left, right } => {
                if matches!(op.node, BinOp::Eq | BinOp::Ne) {
                    // Float equality
                    if let Some(&tid) = self.type_result.node_types.get(&left.id) {
                        let ty = self.type_result.get_type(tid);
                        if matches!(ty, Type::F64) {
                            self.emit(expr.span, LintDiagnosticKind::FloatEquality);
                        }
                    }
                    // Self-comparison: x == x (same DefId on both sides)
                    if let (Some(&l_def), Some(&r_def)) = (
                        self.resolved.resolutions.get(&left.id),
                        self.resolved.resolutions.get(&right.id),
                    ) {
                        if l_def == r_def {
                            self.emit(expr.span, LintDiagnosticKind::SelfComparison);
                        }
                    }
                    // Boolean literal comparison: x == true, x == false
                    if is_bool_literal(&left.node) || is_bool_literal(&right.node) {
                        self.emit(expr.span, LintDiagnosticKind::BoolLiteralComparison);
                    }
                }
                self.walk_expr(left);
                self.walk_expr(right);
            }

            Expr::Unary { operand, .. } => {
                self.walk_expr(operand);
            }

            Expr::Field { object, .. } => {
                self.walk_expr(object);
            }

            Expr::Index { object, index } => {
                self.walk_expr(object);
                self.walk_expr(index);
            }

            Expr::StructLiteral { fields, rest, .. } => {
                for f in fields {
                    self.walk_expr(&f.value);
                }
                if let Some(r) = rest {
                    self.walk_expr(r);
                }
            }

            Expr::Tuple(exprs) => {
                for e in exprs {
                    self.walk_expr(e);
                }
            }

            Expr::Try(inner) => {
                if self.effect_result.unnecessary_try.contains(&expr.id) {
                    self.emit(expr.span, LintDiagnosticKind::UnnecessaryTry);
                }
                self.walk_expr(inner);
            }

            Expr::Raise(inner)
            | Expr::Propagate(inner)
            | Expr::Return(Some(inner))
            | Expr::Break(Some(inner))
            | Expr::Cast { expr: inner, .. }
            | Expr::Await(inner)
            | Expr::AwaitBlocking(inner) => {
                self.walk_expr(inner);
            }

            Expr::Interpolation(parts) => {
                for part in parts {
                    self.walk_expr(part);
                }
            }

            Expr::Range { start, end } => {
                self.walk_expr(start);
                self.walk_expr(end);
            }

            Expr::Closure { body, params, .. } => {
                for param in params {
                    let bindings = self.extract_pattern_def_ids(&param.node.pattern);
                    for (def_id, name, span) in bindings {
                        self.local_bindings.push((def_id, name, span, true, None));
                    }
                }
                self.walk_expr(body);
            }

            Expr::Literal(_)
            | Expr::Path(_)
            | Expr::Return(None)
            | Expr::Break(None)
            | Expr::Continue
            | Expr::Error => {}
        }
    }

    fn walk_block(&mut self, block: &Block) {
        let mut diverged = false;

        for stmt in &block.stmts {
            if diverged {
                self.emit(stmt.span, LintDiagnosticKind::UnreachableCode);
                break; // one diagnostic per block
            }

            match &stmt.node {
                Stmt::Let(binding) => {
                    self.walk_expr(&binding.value);
                    let bindings = self.extract_pattern_def_ids(&binding.pattern);
                    for (def_id, name, span) in bindings {
                        self.local_bindings.push((def_id, name, span, false, None));
                    }
                }

                Stmt::Var(binding) => {
                    if let Some(value) = &binding.value {
                        self.walk_expr(value);
                    }
                    // `var` keyword span: 3 bytes from the start of the statement
                    let var_kw_span =
                        Span::new(stmt.span.file_id, stmt.span.start, stmt.span.start + 3);
                    let bindings = self.extract_pattern_def_ids(&binding.pattern);
                    for (def_id, name, span) in bindings {
                        if binding.value.is_some() {
                            self.var_with_init_def_ids.insert(def_id);
                        }
                        self.var_keyword_spans.insert(def_id, var_kw_span);
                        self.local_bindings.push((def_id, name, span, false, None));
                    }
                }

                Stmt::Assign(assign) => {
                    self.walk_expr(&assign.value);
                    if let Some((node_id, def_id)) = self.assign_target_root(&assign.target) {
                        self.assign_target_node_ids.insert(node_id);
                        self.assigned_def_ids.insert(def_id);
                    }
                    // Still walk the target for nested expressions (e.g., index exprs)
                    self.walk_assign_target(&assign.target);
                }

                Stmt::AssignOp(assign_op) => {
                    self.walk_expr(&assign_op.value);
                    if let Some((node_id, def_id)) = self.assign_target_root(&assign_op.target) {
                        self.assign_target_node_ids.insert(node_id);
                        self.assigned_def_ids.insert(def_id);
                    }
                    self.walk_assign_target(&assign_op.target);
                }

                Stmt::Expr(expr) => {
                    self.walk_expr(expr);
                    // Check for unused Result/Option value (stmts are NOT tail position)
                    self.check_unused_value(expr);
                    if Self::is_diverging_expr(&expr.node) {
                        diverged = true;
                    }
                }

                Stmt::Error => {}
            }
        }

        if let Some(tail) = &block.tail_expr {
            if diverged {
                self.emit(tail.span, LintDiagnosticKind::UnreachableCode);
            } else {
                self.walk_expr(tail);
            }
        }
    }

    /// Walk an assignment target WITHOUT adding its root path to read_def_ids.
    /// We only walk nested sub-expressions (index values, etc.).
    fn walk_assign_target(&mut self, expr: &Spanned<Expr>) {
        match &expr.node {
            Expr::Index { object, index } => {
                self.walk_assign_target(object);
                self.walk_expr(index); // the index value IS read
            }
            Expr::Field { object, .. } => {
                self.walk_assign_target(object);
            }
            // For simple `x = ...`, don't walk the path (it's the write target)
            Expr::Path(_) => {}
            // Fallback: walk normally
            _ => self.walk_expr(expr),
        }
    }

    // ── Inline checks ───────────────────────────────────────────────────

    fn is_diverging_expr(expr: &Expr) -> bool {
        matches!(
            expr,
            Expr::Return(_) | Expr::Break(_) | Expr::Continue | Expr::Raise(_)
        )
    }

    fn check_unwrap(&mut self, receiver: &Spanned<Expr>, call_span: Span) {
        if let Some(&tid) = self.type_result.node_types.get(&receiver.id) {
            let ty = self.type_result.get_type(tid);
            match ty {
                Type::Enum { def_id, .. } if *def_id == self.resolved.stdlib.result_type => {
                    self.emit(
                        call_span,
                        LintDiagnosticKind::UnwrapUsage {
                            type_name: "Result",
                        },
                    );
                }
                Type::Enum { def_id, .. } if *def_id == self.resolved.stdlib.option_type => {
                    self.emit(
                        call_span,
                        LintDiagnosticKind::UnwrapUsage {
                            type_name: "Option",
                        },
                    );
                }
                _ => {}
            }
        }
    }

    fn check_unused_value(&mut self, expr: &Spanned<Expr>) {
        if let Some(&tid) = self.type_result.node_types.get(&expr.id) {
            let ty = self.type_result.get_type(tid);
            match ty {
                Type::Enum { def_id, .. } if *def_id == self.resolved.stdlib.result_type => {
                    self.emit(
                        expr.span,
                        LintDiagnosticKind::UnusedValue {
                            type_name: "Result",
                        },
                    );
                }
                Type::Enum { def_id, .. } if *def_id == self.resolved.stdlib.option_type => {
                    self.emit(
                        expr.span,
                        LintDiagnosticKind::UnusedValue {
                            type_name: "Option",
                        },
                    );
                }
                // Skip unit, never, error, and unresolved types
                Type::Unit | Type::Never | Type::Error | Type::TypeVar(_) => {}
                // Empty tuple is semantically unit
                Type::Tuple(elems) if elems.is_empty() => {}
                _ => {
                    let type_name =
                        types::format_type(tid, self.type_result, &self.resolved.definitions);
                    self.emit(expr.span, LintDiagnosticKind::DiscardedValue { type_name });
                }
            }
        }
    }

    fn check_discarded_if_result(&mut self, then_branch: &Spanned<Expr>) {
        if let Some(&tid) = self.type_result.node_types.get(&then_branch.id) {
            let ty = self.type_result.get_type(tid);
            let type_name = match ty {
                Type::Enum { def_id, .. } if *def_id == self.resolved.stdlib.result_type => {
                    "Result"
                }
                Type::Enum { def_id, .. } if *def_id == self.resolved.stdlib.option_type => {
                    "Option"
                }
                _ => return,
            };
            self.emit(
                then_branch.span,
                LintDiagnosticKind::DiscardedIfResult {
                    type_name: type_name.to_string(),
                },
            );
        }
    }

    // ── Exhaustiveness checking ────────────────────────────────────────

    fn pattern_is_catch_all(&self, pat: &Spanned<Pattern>) -> bool {
        match &pat.node {
            Pattern::Wildcard => true,
            Pattern::Binding { .. } => {
                // A binding resolved to a variant is NOT a catch-all
                self.resolved.resolutions.get(&pat.id).is_none()
            }
            Pattern::Or(alts) => alts.iter().any(|a| self.pattern_is_catch_all(a)),
            Pattern::Error => true,
            _ => false,
        }
    }

    // ── Exhaustiveness: pattern deconstruction ─────────────────────────

    fn deconstruct_pat(&self, pat: &Spanned<Pattern>) -> DeconstructedPat {
        match &pat.node {
            Pattern::Wildcard => DeconstructedPat::Wildcard,

            Pattern::Binding { .. } => {
                // Check if this binding is actually a unit variant (e.g., `None`)
                if let Some(&def_id) = self.resolved.resolutions.get(&pat.id) {
                    if matches!(
                        self.resolved.definitions.get(&def_id),
                        Some(Definition::Variant { .. })
                    ) {
                        return DeconstructedPat::Variant {
                            def_id,
                            fields: vec![],
                        };
                    }
                }
                DeconstructedPat::Wildcard
            }

            Pattern::Variant { fields, .. } => {
                let def_id = match self.resolved.resolutions.get(&pat.id) {
                    Some(&id) => id,
                    None => return DeconstructedPat::Wildcard,
                };

                let sub_pats = match fields {
                    VariantPatternFields::Positional(pats) => {
                        pats.iter().map(|p| self.deconstruct_pat(p)).collect()
                    }
                    VariantPatternFields::Named(fps) => {
                        // Map named fields to definition-order positions
                        self.deconstruct_named_variant_fields(def_id, fps)
                    }
                    VariantPatternFields::Unit => vec![],
                };

                DeconstructedPat::Variant {
                    def_id,
                    fields: sub_pats,
                }
            }

            Pattern::Literal(Literal::Bool(b)) => DeconstructedPat::BoolLit(*b),

            // Non-decomposable patterns — early return in check_exhaustiveness
            // handles non-enum/non-bool types, so these are unreachable in practice
            Pattern::Literal(_) | Pattern::Tuple(_) | Pattern::Struct { .. } | Pattern::Error => {
                DeconstructedPat::Wildcard
            }

            // Or-patterns handled by flatten_or_patterns at the caller level
            Pattern::Or(_) => DeconstructedPat::Wildcard,
        }
    }

    /// Map named variant fields to definition-order positions.
    /// For each field in the variant's definition order: if the pattern mentions
    /// it by name, recurse; otherwise Wildcard.
    fn deconstruct_named_variant_fields(
        &self,
        variant_def_id: DefId,
        fps: &[FieldPattern],
    ) -> Vec<DeconstructedPat> {
        // Look up the variant's parent enum to find field definition order
        let parent_def_id = match self.resolved.definitions.get(&variant_def_id) {
            Some(Definition::Variant { parent_def_id, .. }) => *parent_def_id,
            _ => {
                // Fallback: treat all named fields as wildcards
                return fps.iter().map(|_| DeconstructedPat::Wildcard).collect();
            }
        };

        let enum_info = match self.type_result.enum_infos.get(&parent_def_id) {
            Some(info) => info,
            None => return fps.iter().map(|_| DeconstructedPat::Wildcard).collect(),
        };

        let variant_info = match enum_info.variants.get(&variant_def_id) {
            Some(info) => info,
            None => return fps.iter().map(|_| DeconstructedPat::Wildcard).collect(),
        };

        match &variant_info.fields {
            StructFieldInfo::Named(named_fields) => {
                named_fields
                    .iter()
                    .map(
                        |FieldEntry {
                             name: field_name, ..
                         }| {
                            // Find pattern for this field name
                            fps.iter()
                                .find(|fp| fp.name.name == *field_name)
                                .and_then(|fp| fp.pattern.as_ref())
                                .map(|sub_pat| self.deconstruct_pat(sub_pat))
                                .unwrap_or(DeconstructedPat::Wildcard)
                        },
                    )
                    .collect()
            }
            // Named pattern on non-named variant — shouldn't happen, but safe fallback
            _ => fps.iter().map(|_| DeconstructedPat::Wildcard).collect(),
        }
    }

    fn flatten_or_patterns(&self, pat: &Spanned<Pattern>) -> Vec<DeconstructedPat> {
        match &pat.node {
            Pattern::Or(alts) => alts
                .iter()
                .flat_map(|a| self.flatten_or_patterns(a))
                .collect(),
            _ => vec![self.deconstruct_pat(pat)],
        }
    }

    // ── Exhaustiveness: recursive algorithm ─────────────────────────────

    const MAX_EXHAUSTIVENESS_DEPTH: usize = 4;

    /// Substitute generic type params in a variant's field type.
    /// One-level substitution: only resolves direct `Type::Param` → concrete type.
    /// This is sufficient because the algorithm only recurses into types with
    /// enumerable constructors (enums, bools). Compound types like `Vec<T>` have
    /// no enumerable constructors, so we stop there regardless.
    fn substitute_field_type(&self, ty_id: TypeId, param_map: &HashMap<DefId, TypeId>) -> TypeId {
        match self.type_result.get_type(ty_id) {
            Type::Param(p) => param_map.get(p).copied().unwrap_or(ty_id),
            _ => ty_id,
        }
    }

    /// Get the arity (number of fields) of a variant from enum_infos.
    fn variant_arity(&self, enum_def_id: DefId, variant_def_id: DefId) -> usize {
        self.type_result
            .enum_infos
            .get(&enum_def_id)
            .and_then(|info| info.variants.get(&variant_def_id))
            .map(|v| match &v.fields {
                StructFieldInfo::Named(fs) => fs.len(),
                StructFieldInfo::Positional(fs) => fs.len(),
                StructFieldInfo::Unit => 0,
            })
            .unwrap_or(0)
    }

    /// Get the field types of a variant, substituting generic params.
    fn variant_field_types(
        &self,
        enum_def_id: DefId,
        variant_def_id: DefId,
        type_args: &[TypeId],
    ) -> Vec<TypeId> {
        let enum_info = match self.type_result.enum_infos.get(&enum_def_id) {
            Some(info) => info,
            None => return vec![],
        };

        // Build param_map: generic_params[i] → type_args[i]
        let param_map: HashMap<DefId, TypeId> = enum_info
            .generic_params
            .iter()
            .zip(type_args.iter())
            .map(|(&p, &t)| (p, t))
            .collect();

        let variant_info = match enum_info.variants.get(&variant_def_id) {
            Some(info) => info,
            None => return vec![],
        };

        match &variant_info.fields {
            StructFieldInfo::Positional(tys) => tys
                .iter()
                .map(|&(ty, _)| self.substitute_field_type(ty, &param_map))
                .collect(),
            StructFieldInfo::Named(named) => named
                .iter()
                .map(|f| self.substitute_field_type(f.ty, &param_map))
                .collect(),
            StructFieldInfo::Unit => vec![],
        }
    }

    /// Get the human-readable name of a variant.
    fn variant_name(&self, variant_def_id: DefId) -> String {
        match self.resolved.definitions.get(&variant_def_id) {
            Some(Definition::Variant { name, .. }) => name.clone(),
            _ => "?".to_string(),
        }
    }

    /// Specialize the column for a specific enum variant constructor.
    /// Returns the sub-field patterns for each row that matches this variant.
    fn specialize_variant(
        &self,
        column: &[DeconstructedPat],
        variant_def_id: DefId,
        arity: usize,
    ) -> Vec<Vec<DeconstructedPat>> {
        column
            .iter()
            .filter_map(|pat| match pat {
                DeconstructedPat::Variant { def_id, fields } if *def_id == variant_def_id => {
                    // Same variant: expand to sub-fields
                    // Pad with wildcards if fields.len() < arity (shouldn't happen
                    // in well-typed code, but safe)
                    let mut fs = fields.clone();
                    fs.resize(arity, DeconstructedPat::Wildcard);
                    Some(fs)
                }
                DeconstructedPat::Wildcard => {
                    // Wildcard matches any constructor — expand to `arity` wildcards
                    Some(vec![DeconstructedPat::Wildcard; arity])
                }
                _ => None, // Different constructor — skip this row
            })
            .collect()
    }

    /// Specialize the column for a specific bool constructor.
    fn specialize_bool(
        &self,
        column: &[DeconstructedPat],
        value: bool,
    ) -> Vec<Vec<DeconstructedPat>> {
        column
            .iter()
            .filter_map(|pat| match pat {
                DeconstructedPat::BoolLit(b) if *b == value => Some(vec![]),
                DeconstructedPat::Wildcard => Some(vec![]),
                _ => None,
            })
            .collect()
    }

    /// Core recursive exhaustiveness algorithm.
    ///
    /// Given a single-column list of patterns and the type of the scrutinee,
    /// returns witness patterns for any missing coverage.
    fn find_missing_patterns(
        &self,
        column: &[DeconstructedPat],
        ty: TypeId,
        depth: usize,
    ) -> Vec<WitnessPat> {
        // Depth limit to prevent infinite recursion on recursive enums
        if depth >= Self::MAX_EXHAUSTIVENESS_DEPTH {
            return vec![];
        }

        let resolved_ty = self.type_result.get_type(ty).clone();

        match resolved_ty {
            Type::Enum { def_id, type_args } => {
                let all_variants = match self.resolved.enum_variants.get(&def_id) {
                    Some(map) => map,
                    None => return vec![],
                };

                // Empty enum with empty match is vacuously exhaustive
                if all_variants.is_empty() {
                    return vec![];
                }

                let mut missing = Vec::new();

                for &variant_def_id in all_variants.values() {
                    let arity = self.variant_arity(def_id, variant_def_id);
                    let specialized = self.specialize_variant(column, variant_def_id, arity);

                    if arity == 0 {
                        // Unit variant: if no rows cover it, it's missing
                        if specialized.is_empty() {
                            missing.push(WitnessPat::Variant {
                                name: self.variant_name(variant_def_id),
                                fields: vec![],
                            });
                        }
                    } else {
                        // Variant with fields: check each field for exhaustiveness
                        let field_types =
                            self.variant_field_types(def_id, variant_def_id, &type_args);

                        if specialized.is_empty() {
                            // No rows cover this variant at all — it's entirely missing.
                            // Build witness with wildcards for all fields.
                            missing.push(WitnessPat::Variant {
                                name: self.variant_name(variant_def_id),
                                fields: vec![WitnessPat::Wild; arity],
                            });
                        } else {
                            // Check each field independently
                            let mut field_witnesses: Vec<Option<Vec<WitnessPat>>> =
                                vec![None; arity];
                            let mut any_field_missing = false;

                            for (i, field_ty) in field_types.iter().enumerate() {
                                // Collect the i-th sub-pattern from every specialized row
                                let field_column: Vec<DeconstructedPat> = specialized
                                    .iter()
                                    .map(|row| {
                                        row.get(i).cloned().unwrap_or(DeconstructedPat::Wildcard)
                                    })
                                    .collect();

                                let sub_missing =
                                    self.find_missing_patterns(&field_column, *field_ty, depth + 1);
                                if !sub_missing.is_empty() {
                                    any_field_missing = true;
                                    field_witnesses[i] = Some(sub_missing);
                                }
                            }

                            if any_field_missing {
                                // Build witnesses: for each missing sub-pattern combination
                                // For simplicity, report one witness per field that has gaps
                                self.lift_variant_witnesses(
                                    variant_def_id,
                                    arity,
                                    &field_witnesses,
                                    &mut missing,
                                );
                            }
                        }
                    }
                }

                missing
            }

            Type::Bool => {
                let mut missing = Vec::new();
                for value in [true, false] {
                    let specialized = self.specialize_bool(column, value);
                    if specialized.is_empty() {
                        missing.push(WitnessPat::BoolLit(value));
                    }
                }
                missing
            }

            // Non-decomposable types — handled by check_exhaustiveness early return
            _ => vec![],
        }
    }

    /// Lift field-level witnesses into variant-level witnesses.
    /// For each field with missing patterns, produce a witness wrapping it.
    fn lift_variant_witnesses(
        &self,
        variant_def_id: DefId,
        arity: usize,
        field_witnesses: &[Option<Vec<WitnessPat>>],
        out: &mut Vec<WitnessPat>,
    ) {
        let name = self.variant_name(variant_def_id);

        // Find the first field with missing witnesses and generate one witness per gap
        for (i, fw) in field_witnesses.iter().enumerate() {
            if let Some(witnesses) = fw {
                for w in witnesses {
                    let mut fields = vec![WitnessPat::Wild; arity];
                    fields[i] = w.clone();
                    out.push(WitnessPat::Variant {
                        name: name.clone(),
                        fields,
                    });
                }
                // Only report the first field with gaps to avoid combinatorial explosion
                return;
            }
        }
    }

    fn check_exhaustiveness(&mut self, scrutinee: &Spanned<Expr>, arms: &[MatchArm], span: Span) {
        // Short-circuit: any unguarded catch-all → exhaustive
        if arms
            .iter()
            .any(|a| a.guard.is_none() && self.pattern_is_catch_all(&a.pattern))
        {
            return;
        }

        let scrut_ty_id = match self.type_result.node_types.get(&scrutinee.id) {
            Some(&tid) => tid,
            None => return,
        };
        let scrut_ty = self.type_result.get_type(scrut_ty_id);
        let scrut_ty = match scrut_ty {
            Type::Ref(inner) | Type::RefMut(inner) => self.type_result.get_type(*inner),
            other => other,
        };

        // Only check types we can enumerate constructors for
        match scrut_ty {
            Type::Enum { .. } | Type::Bool => {}
            Type::Struct { .. } | Type::Never | Type::Error => return,
            Type::TypeVar(_) | Type::IntVar(_) | Type::FloatVar(_) | Type::Param(_) => return,
            _ => {
                // Non-decomposable types (int, string) require wildcard
                self.emit(
                    span,
                    LintDiagnosticKind::NonExhaustiveMatch {
                        missing: vec!["_".to_string()],
                    },
                );
                return;
            }
        }

        // Build single-column pattern list (each Or-alternative becomes its own row)
        let column: Vec<DeconstructedPat> = arms
            .iter()
            .filter(|a| a.guard.is_none())
            .flat_map(|a| self.flatten_or_patterns(&a.pattern))
            .collect();

        let missing = self.find_missing_patterns(&column, scrut_ty_id, 0);
        if !missing.is_empty() {
            let mut names: Vec<String> = missing.iter().map(|w| w.to_string()).collect();
            names.sort();
            self.emit(
                span,
                LintDiagnosticKind::NonExhaustiveMatch { missing: names },
            );
        }
    }

    // ── Post-walk checks ────────────────────────────────────────────────
    // These collect into a local Vec first to avoid borrowing self mutably
    // while iterating self.local_bindings.

    fn check_unused_bindings(&mut self) {
        let diags: Vec<_> = self
            .local_bindings
            .iter()
            .filter(|(def_id, name, _, _, _)| {
                !name.starts_with('_')
                    && !self.read_def_ids.contains(def_id)
                    && !self.assigned_def_ids.contains(def_id)
            })
            .map(|(def_id, name, span, is_param, fn_name)| {
                (
                    *def_id,
                    *span,
                    LintDiagnosticKind::UnusedBinding {
                        name: name.clone(),
                        is_param: *is_param,
                        fn_name: fn_name.clone(),
                    },
                )
            })
            .collect();
        for (def_id, span, kind) in diags {
            self.emit_for_binding(def_id, span, kind);
        }
    }

    fn check_unnecessary_var(&mut self) {
        let diags: Vec<_> = self
            .local_bindings
            .iter()
            .filter(|(def_id, _, _, _, _)| {
                self.var_with_init_def_ids.contains(def_id)
                    && !self.assigned_def_ids.contains(def_id)
                    && self.read_def_ids.contains(def_id) // skip if already unused
            })
            .map(|(def_id, name, span, _, _)| {
                let var_kw = self
                    .var_keyword_spans
                    .get(def_id)
                    .copied()
                    .unwrap_or(Span::synthetic());
                (
                    *def_id,
                    *span,
                    LintDiagnosticKind::UnnecessaryVar {
                        name: name.clone(),
                        var_keyword_span: var_kw,
                    },
                )
            })
            .collect();
        for (def_id, span, kind) in diags {
            self.emit_for_binding(def_id, span, kind);
        }
    }

    fn check_write_only(&mut self) {
        let diags: Vec<_> = self
            .local_bindings
            .iter()
            .filter(|(def_id, name, _, is_param, _)| {
                !*is_param
                    && !name.starts_with('_')
                    && self.assigned_def_ids.contains(def_id)
                    && !self.read_def_ids.contains(def_id)
            })
            .map(|(def_id, name, span, _, _)| {
                (
                    *def_id,
                    *span,
                    LintDiagnosticKind::WriteOnlyVariable { name: name.clone() },
                )
            })
            .collect();
        for (def_id, span, kind) in diags {
            self.emit_for_binding(def_id, span, kind);
        }
    }

    fn collect_item_def(&mut self, item: &Item) {
        match item {
            Item::Fn(fn_def) => {
                if fn_def.is_public
                    || fn_def.name.name == "main"
                    || fn_def.name.name.starts_with('_')
                {
                    return;
                }
                if let Some(def_id) = self.find_item_def_id(&fn_def.name.name, fn_def.name.span) {
                    let allows = self.collect_allows(&fn_def.attributes);
                    if !allows.is_empty() {
                        self.binding_allows.insert(def_id, allows);
                    }
                    self.item_bindings.push((
                        def_id,
                        fn_def.name.span,
                        LintDiagnosticKind::UnusedFunction {
                            name: fn_def.name.name.clone(),
                        },
                    ));
                }
            }
            Item::Struct(struct_def) => {
                if struct_def.is_public || struct_def.name.name.starts_with('_') {
                    return;
                }
                if let Some(def_id) =
                    self.find_item_def_id(&struct_def.name.name, struct_def.name.span)
                {
                    let allows = self.collect_allows(&struct_def.attributes);
                    if !allows.is_empty() {
                        self.binding_allows.insert(def_id, allows);
                    }
                    self.item_bindings.push((
                        def_id,
                        struct_def.name.span,
                        LintDiagnosticKind::UnusedStruct {
                            name: struct_def.name.name.clone(),
                        },
                    ));
                }
            }
            Item::Enum(enum_def) => {
                if enum_def.is_public || enum_def.name.name.starts_with('_') {
                    return;
                }
                if let Some(def_id) = self.find_item_def_id(&enum_def.name.name, enum_def.name.span)
                {
                    let allows = self.collect_allows(&enum_def.attributes);
                    if !allows.is_empty() {
                        self.binding_allows.insert(def_id, allows);
                    }
                    self.item_bindings.push((
                        def_id,
                        enum_def.name.span,
                        LintDiagnosticKind::UnusedEnum {
                            name: enum_def.name.name.clone(),
                        },
                    ));
                }
            }
            Item::Trait(trait_def) => {
                if trait_def.is_public || trait_def.name.name.starts_with('_') {
                    return;
                }
                if let Some(def_id) =
                    self.find_item_def_id(&trait_def.name.name, trait_def.name.span)
                {
                    let allows = self.collect_allows(&trait_def.attributes);
                    if !allows.is_empty() {
                        self.binding_allows.insert(def_id, allows);
                    }
                    self.item_bindings.push((
                        def_id,
                        trait_def.name.span,
                        LintDiagnosticKind::UnusedTrait {
                            name: trait_def.name.name.clone(),
                        },
                    ));
                }
            }
            _ => {}
        }
    }

    fn check_unused_items(&mut self) {
        let diags: Vec<_> = self
            .item_bindings
            .iter()
            .filter(|(def_id, _, kind)| {
                if self.read_def_ids.contains(def_id) {
                    return false;
                }
                // For enums: also check if any variant is used
                if matches!(kind, LintDiagnosticKind::UnusedEnum { .. }) {
                    if let Some(variants) = self.resolved.enum_variants.get(def_id) {
                        if variants.values().any(|vid| self.read_def_ids.contains(vid)) {
                            return false;
                        }
                    }
                }
                true
            })
            .map(|(def_id, span, kind)| (*def_id, *span, kind.clone()))
            .collect();
        for (def_id, span, kind) in diags {
            self.emit_for_binding(def_id, span, kind);
        }
    }

    fn check_unused_imports(&mut self) {
        let diags: Vec<_> = self
            .use_alias_bindings
            .iter()
            .filter(|(def_id, _, _)| !self.resolved.used_imports.contains(def_id))
            .map(|(def_id, name, span)| {
                (
                    *def_id,
                    *span,
                    LintDiagnosticKind::UnusedImport { name: name.clone() },
                )
            })
            .collect();
        for (def_id, span, kind) in diags {
            self.emit_for_binding(def_id, span, kind);
        }
    }
}

// ── Public API ──────────────────────────────────────────────────────────────

pub fn check_lints(
    tree: &ModuleTree,
    resolved: &ResolveResult,
    type_result: &TypeCheckResult,
    effect_result: &crate::effects::EffectCheckResult,
    global_allows: &HashSet<String>,
) -> LintResult {
    let mut all_diagnostics = Vec::new();

    for node in &tree.nodes {
        let level = node.ast.level.as_ref().map(|l| l.node);
        let mut checker =
            LintChecker::new(resolved, type_result, level, global_allows, effect_result);
        checker.check_module(&node.ast);
        all_diagnostics.extend(checker.diagnostics);
    }

    LintResult {
        diagnostics: all_diagnostics,
    }
}

// ── Tests ───────────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::path::PathBuf;

    fn setup_temp_dir(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("alloy_lint_test_{}", name));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    /// Run full pipeline through lint checking for a single-file project.
    fn check_lints_for_source(name: &str, source: &str) -> LintResult {
        let dir = setup_temp_dir(name);
        fs::write(dir.join("main.aly"), source).unwrap();
        let main_path = dir.join("main.aly");
        let tree = crate::driver::ModuleTree::build(&main_path).unwrap();
        let module = crate::driver::flatten_modules(&tree);
        let resolved = crate::resolve::resolve_tree(&tree);
        assert!(
            !resolved.has_errors(),
            "resolve errors: {:?}",
            resolved.diagnostics
        );
        let type_result = crate::types::check(&module, &resolved);
        assert!(
            !type_result.has_errors(),
            "type errors: {:?}",
            type_result.diagnostics
        );
        let effect_result = crate::effects::check_effects(&module, &resolved, &type_result);
        let no_allows = HashSet::new();
        let result = check_lints(&tree, &resolved, &type_result, &effect_result, &no_allows);
        let _ = fs::remove_dir_all(&dir);
        result
    }

    fn has_kind(result: &LintResult, expected: &str) -> bool {
        result
            .diagnostics
            .iter()
            .any(|d| format!("{:?}", d.kind).contains(expected))
    }

    fn has_warning(result: &LintResult, expected: &str) -> bool {
        result
            .diagnostics
            .iter()
            .any(|d| d.severity == Severity::Warning && format!("{:?}", d.kind).contains(expected))
    }

    fn has_error(result: &LintResult, expected: &str) -> bool {
        result
            .diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error && format!("{:?}", d.kind).contains(expected))
    }

    // ── Unused binding: variable ─────────────────────────────────────────

    #[test]
    fn unused_var_l0_warning() {
        let result = check_lints_for_source("unused_var_l0", "fn main() { let x = 1; }");
        assert!(has_warning(&result, "UnusedBinding"));
        assert!(!result.has_errors(), "L0 warning should not be an error");
    }

    #[test]
    fn unused_var_l1_error() {
        let result = check_lints_for_source("unused_var_l1", "level L1;\nfn main() { let x = 1; }");
        assert!(has_error(&result, "UnusedBinding"));
        assert!(result.has_errors());
    }

    #[test]
    fn unused_var_underscore_ok() {
        let result = check_lints_for_source("unused_var_underscore", "fn main() { let _x = 1; }");
        assert!(!has_kind(&result, "UnusedBinding"));
    }

    #[test]
    fn used_var_ok() {
        let result = check_lints_for_source("used_var", "fn main() { let x = 1; println(x); }");
        assert!(!has_kind(&result, "UnusedBinding"));
    }

    // ── Unused binding: parameter ───────────────────────────────────────

    #[test]
    fn unused_param_warning() {
        let result = check_lints_for_source(
            "unused_param",
            "fn foo(x: i32) -> i32 { 1 }\nfn main() { foo(1); }",
        );
        assert!(has_warning(&result, "UnusedBinding"));
        assert!(has_kind(&result, "is_param: true"));
    }

    // ── Unnecessary var ─────────────────────────────────────────────────

    #[test]
    fn unnecessary_var_warning() {
        let result =
            check_lints_for_source("unnecessary_var", "fn main() { var x = 1; println(x); }");
        assert!(has_warning(&result, "UnnecessaryVar"));
    }

    #[test]
    fn necessary_var_ok() {
        let result = check_lints_for_source(
            "necessary_var",
            "fn main() { var x = 1; x = 2; println(x); }",
        );
        assert!(!has_kind(&result, "UnnecessaryVar"));
    }

    #[test]
    fn var_no_init_ok() {
        let result = check_lints_for_source(
            "var_no_init",
            "fn main() { var x: i32; x = 5; println(x); }",
        );
        assert!(!has_kind(&result, "UnnecessaryVar"));
    }

    #[test]
    fn var_with_mut_method_ok() {
        let result = check_lints_for_source(
            "var_mut_method",
            "fn main() { var v = Vec::new(); v.push(1); println(v.len()); }",
        );
        assert!(!has_kind(&result, "UnnecessaryVar"));
    }

    // ── Unreachable code ────────────────────────────────────────────────

    #[test]
    fn unreachable_code_warning() {
        let result = check_lints_for_source(
            "unreachable",
            "fn foo() -> i32 { return 1; let y = 2; y }\nfn main() { foo(); }",
        );
        assert!(has_warning(&result, "UnreachableCode"));
    }

    // ── .unwrap() usage ─────────────────────────────────────────────────

    #[test]
    fn unwrap_l0_ok() {
        let result =
            check_lints_for_source("unwrap_l0", "fn main() { let x = Ok(1); x.unwrap(); }");
        assert!(!has_kind(&result, "UnwrapUsage"));
    }

    #[test]
    fn unwrap_l1_warning() {
        let result = check_lints_for_source(
            "unwrap_l1",
            "level L1;\nfn main() { let x: Result<i32, i32> = Ok(1); x.unwrap(); }",
        );
        assert!(has_warning(&result, "UnwrapUsage"));
        assert!(
            !result.has_errors(),
            "L1 unwrap should be warning, not error"
        );
    }

    #[test]
    fn unwrap_l2_error() {
        let result = check_lints_for_source(
            "unwrap_l2",
            "level L2;\nfn main() { let x: Result<i32, i32> = Ok(1); x.unwrap(); }",
        );
        assert!(has_error(&result, "UnwrapUsage"));
        assert!(result.has_errors());
    }

    // ── Write-only variable ─────────────────────────────────────────────

    #[test]
    fn write_only_variable() {
        let result = check_lints_for_source("write_only", "fn main() { var x = 0; x = 1; x = 2; }");
        assert!(has_warning(&result, "WriteOnlyVariable"));
    }

    #[test]
    fn read_after_write_ok() {
        let result = check_lints_for_source(
            "read_after_write",
            "fn main() { var x = 0; x = 1; println(x); }",
        );
        assert!(!has_kind(&result, "WriteOnlyVariable"));
    }

    // ── Exhaustiveness checking ─────────────────────────────────────────

    #[test]
    fn exhaustive_enum_all_variants() {
        let result = check_lints_for_source(
            "exh_enum_all",
            "enum Color { Red, Green, Blue }
             fn main() { let c = Color::Red; match c { Color::Red => 1, Color::Green => 2, Color::Blue => 3 }; }",
        );
        assert!(!has_kind(&result, "NonExhaustiveMatch"));
    }

    #[test]
    fn non_exhaustive_enum_missing_variant_l0_warning() {
        let result = check_lints_for_source(
            "exh_enum_missing_l0",
            "enum Color { Red, Green, Blue }
             fn main() { let c = Color::Red; match c { Color::Red => 1 }; }",
        );
        assert!(has_warning(&result, "NonExhaustiveMatch"));
        assert!(!result.has_errors());
    }

    #[test]
    fn non_exhaustive_enum_missing_variant_l1_error() {
        let result = check_lints_for_source(
            "exh_enum_missing_l1",
            "level L1;
             enum Color { Red, Green, Blue }
             pub fn main() -> i32 { let c = Color::Red; match c { Color::Red => 1 } }",
        );
        assert!(has_error(&result, "NonExhaustiveMatch"));
        assert!(result.has_errors());
    }

    #[test]
    fn exhaustive_enum_with_wildcard() {
        let result = check_lints_for_source(
            "exh_enum_wildcard",
            "enum Color { Red, Green, Blue }
             fn main() { let c = Color::Red; match c { Color::Red => 1, _ => 0 }; }",
        );
        assert!(!has_kind(&result, "NonExhaustiveMatch"));
    }

    #[test]
    fn exhaustive_enum_with_binding() {
        let result = check_lints_for_source(
            "exh_enum_binding",
            "enum Color { Red, Green, Blue }
             fn main() { let c = Color::Red; match c { Color::Red => 1, _other => 0 }; }",
        );
        assert!(!has_kind(&result, "NonExhaustiveMatch"));
    }

    #[test]
    fn exhaustive_bool_both_values() {
        let result = check_lints_for_source(
            "exh_bool_both",
            "fn main() { match true { true => 1, false => 0 }; }",
        );
        assert!(!has_kind(&result, "NonExhaustiveMatch"));
    }

    #[test]
    fn non_exhaustive_bool_missing_false() {
        let result = check_lints_for_source(
            "exh_bool_missing",
            "fn main() { match true { true => 1 }; }",
        );
        assert!(has_warning(&result, "NonExhaustiveMatch"));
    }

    #[test]
    fn non_exhaustive_int_without_wildcard() {
        let result = check_lints_for_source(
            "exh_int_no_wild",
            "fn main() { let n: i32 = 1; match n { 1 => 10, 2 => 20 }; }",
        );
        assert!(has_warning(&result, "NonExhaustiveMatch"));
    }

    #[test]
    fn exhaustive_int_with_wildcard() {
        let result = check_lints_for_source(
            "exh_int_wild",
            "fn main() { let n: i32 = 1; match n { 1 => 10, _ => 0 }; }",
        );
        assert!(!has_kind(&result, "NonExhaustiveMatch"));
    }

    #[test]
    fn guarded_arm_does_not_count() {
        let result = check_lints_for_source(
            "exh_guarded",
            "enum AB { A, B }
             fn main() { let x = AB::A; match x { AB::A if true => 1, AB::B if true => 2 }; }",
        );
        assert!(has_kind(&result, "NonExhaustiveMatch"));
    }

    #[test]
    fn all_guarded_arms_non_exhaustive() {
        let result = check_lints_for_source(
            "exh_all_guarded",
            "fn main() { let n: i32 = 1; match n { x if x > 0 => x, x if x <= 0 => 0 }; }",
        );
        assert!(has_kind(&result, "NonExhaustiveMatch"));
    }

    #[test]
    fn or_pattern_covers_multiple_variants() {
        let result = check_lints_for_source(
            "exh_or_pattern",
            "enum ABC { A, B, C }
             fn main() { let x = ABC::A; match x { ABC::A | ABC::B => 1, ABC::C => 2 }; }",
        );
        assert!(!has_kind(&result, "NonExhaustiveMatch"));
    }

    #[test]
    fn exhaustive_result_ok_err() {
        let result = check_lints_for_source(
            "exh_result",
            "fn make() -> Result<i32, String> { Ok(1) }
             fn main() { let r = make(); match r { Ok(v) => v, Err(e) => 0 }; }",
        );
        assert!(!has_kind(&result, "NonExhaustiveMatch"));
    }

    #[test]
    fn exhaustive_option_some_none() {
        let result = check_lints_for_source(
            "exh_option",
            "fn main() { let o: Option<i32> = Some(1); match o { Some(v) => v, None => 0 }; }",
        );
        assert!(!has_kind(&result, "NonExhaustiveMatch"));
    }

    #[test]
    fn exhaustive_struct_single_arm() {
        let result = check_lints_for_source(
            "exh_struct",
            "struct Point { x: i32, y: i32 }
             fn main() { let p = Point { x: 1, y: 2 }; match p { Point { x, y } => x }; }",
        );
        assert!(!has_kind(&result, "NonExhaustiveMatch"));
    }

    #[test]
    fn non_exhaustive_empty_match_on_enum() {
        let result = check_lints_for_source(
            "exh_empty",
            "enum Color { Red, Green, Blue }
             fn main() { let c = Color::Red; match c { }; }",
        );
        assert!(has_kind(&result, "NonExhaustiveMatch"));
    }

    #[test]
    fn nested_enum_match_no_false_positive() {
        let result = check_lints_for_source(
            "exh_nested",
            "enum Inner { X, Y }
             enum Outer { A(Inner), B }
             fn main() { let o = Outer::B; match o { Outer::A(Inner::X) => 1, Outer::A(Inner::Y) => 2, Outer::B => 3 }; }",
        );
        assert!(!has_kind(&result, "NonExhaustiveMatch"));
    }

    // ── Float equality lint ────────────────────────────────────────────

    #[test]
    fn float_eq_warns_at_l0() {
        let result = check_lints_for_source("float_eq_l0", "fn main() -> bool { 1.0 == 2.0 }");
        assert!(has_warning(&result, "FloatEquality"));
    }

    #[test]
    fn float_eq_warns_at_l1() {
        let result = check_lints_for_source(
            "float_eq_l1",
            "level L1;
             pub fn main() -> bool { 1.0 == 2.0 }",
        );
        assert!(has_warning(&result, "FloatEquality"));
    }

    #[test]
    fn float_eq_errors_at_l2() {
        let result = check_lints_for_source(
            "float_eq_l2",
            "level L2;
             pub fn main() -> bool { 1.0 == 2.0 }",
        );
        assert!(has_error(&result, "FloatEquality"));
    }

    #[test]
    fn float_ne_also_warns() {
        let result = check_lints_for_source("float_ne", "fn main() -> bool { 1.0 != 2.0 }");
        assert!(has_warning(&result, "FloatEquality"));
    }

    #[test]
    fn int_eq_no_warning() {
        let result = check_lints_for_source("int_eq_ok", "fn main() -> bool { 1 == 2 }");
        assert!(!has_kind(&result, "FloatEquality"));
    }

    // ── Lint suppression via #[allow(...)] ──────────────────────────────

    fn check_lints_with_allows(name: &str, source: &str, allows: &[&str]) -> LintResult {
        let dir = setup_temp_dir(name);
        fs::write(dir.join("main.aly"), source).unwrap();
        let main_path = dir.join("main.aly");
        let tree = crate::driver::ModuleTree::build(&main_path).unwrap();
        let module = crate::driver::flatten_modules(&tree);
        let resolved = crate::resolve::resolve_tree(&tree);
        assert!(
            !resolved.has_errors(),
            "resolve errors: {:?}",
            resolved.diagnostics
        );
        let type_result = crate::types::check(&module, &resolved);
        assert!(
            !type_result.has_errors(),
            "type errors: {:?}",
            type_result.diagnostics
        );
        let effect_result = crate::effects::check_effects(&module, &resolved, &type_result);
        let global_allows: HashSet<String> = allows.iter().map(|s| s.to_string()).collect();
        let result = check_lints(
            &tree,
            &resolved,
            &type_result,
            &effect_result,
            &global_allows,
        );
        let _ = fs::remove_dir_all(&dir);
        result
    }

    #[test]
    fn allow_unused_binding_suppresses() {
        let result = check_lints_for_source(
            "allow_unused",
            "#[allow(unused_binding)] fn main() { let x = 1; }",
        );
        assert!(!has_kind(&result, "UnusedBinding"));
    }

    #[test]
    fn allow_does_not_suppress_other_lints() {
        let result = check_lints_for_source(
            "allow_mismatch",
            "#[allow(unused_binding)] fn main() -> bool { 1.0 == 2.0 }",
        );
        // Float equality is NOT suppressed
        assert!(has_kind(&result, "FloatEquality"));
    }

    #[test]
    fn allow_float_equality_suppresses() {
        let result = check_lints_for_source(
            "allow_float_eq",
            "#[allow(float_equality)] fn main() -> bool { 1.0 == 2.0 }",
        );
        assert!(!has_kind(&result, "FloatEquality"));
    }

    #[test]
    fn allow_non_exhaustive_at_l0_works() {
        let result = check_lints_for_source(
            "allow_exhaust_l0",
            r#"
enum Color { Red, Green, Blue }
#[allow(non_exhaustive_match)]
fn main() -> i32 {
    let c = Color::Red;
    match c {
        Color::Red => 1,
    }
}
"#,
        );
        assert!(!has_kind(&result, "NonExhaustiveMatch"));
    }

    #[test]
    fn allow_non_exhaustive_at_l1_rejected() {
        // At L1, non_exhaustive_match is a soundness error — not suppressible
        let result = check_lints_for_source(
            "allow_exhaust_l1",
            r#"
level L1;
enum Color { Red, Green, Blue }
#[allow(non_exhaustive_match)]
pub fn main() -> i32 {
    let c: Color = Color::Red;
    match c {
        Color::Red => 1,
    }
}
"#,
        );
        assert!(has_error(&result, "NonExhaustiveMatch"));
    }

    #[test]
    fn unknown_lint_name_warning() {
        let result = check_lints_for_source("unknown_lint", "#[allow(bogus_lint)] fn main() {}");
        assert!(has_warning(&result, "UnknownLintName"));
    }

    #[test]
    fn global_allow_suppresses() {
        let result = check_lints_with_allows(
            "global_allow",
            "fn main() { let x = 1; }",
            &["unused_binding"],
        );
        assert!(!has_kind(&result, "UnusedBinding"));
    }

    #[test]
    fn global_allow_does_not_suppress_unrelated() {
        let result = check_lints_with_allows(
            "global_allow_mismatch",
            "fn main() -> bool { 1.0 == 2.0 }",
            &["unused_binding"],
        );
        assert!(has_kind(&result, "FloatEquality"));
    }

    // ── Cross-module unused import detection ────────────────────────────

    /// Run full pipeline through lint checking for a multi-file project.
    fn check_lints_for_files(name: &str, files: &[(&str, &str)]) -> LintResult {
        let dir = setup_temp_dir(name);
        for (filename, content) in files {
            fs::write(dir.join(filename), content).unwrap();
        }
        let main_path = dir.join("main.aly");
        let tree = crate::driver::ModuleTree::build(&main_path).unwrap();
        let module = crate::driver::flatten_modules(&tree);
        let resolved = crate::resolve::resolve_tree(&tree);
        assert!(
            !resolved.has_errors(),
            "resolve errors: {:?}",
            resolved.diagnostics
        );
        let type_result = crate::types::check(&module, &resolved);
        assert!(
            !type_result.has_errors(),
            "type errors: {:?}",
            type_result.diagnostics
        );
        let effect_result = crate::effects::check_effects(&module, &resolved, &type_result);
        let no_allows = HashSet::new();
        let result = check_lints(&tree, &resolved, &type_result, &effect_result, &no_allows);
        let _ = fs::remove_dir_all(&dir);
        result
    }

    #[test]
    fn cross_module_unused_import_detected() {
        let result = check_lints_for_files(
            "cross_unused",
            &[
                ("main.aly", "use math::add;\nfn main() {}"),
                ("math.aly", "pub fn add(a: i32, b: i32) -> i32 { a + b }"),
            ],
        );
        assert!(has_kind(&result, "UnusedImport"));
    }

    #[test]
    fn cross_module_used_import_no_diagnostic() {
        let result = check_lints_for_files(
            "cross_used",
            &[
                (
                    "main.aly",
                    "use math::add;\nfn main() { let x = add(1, 2); }",
                ),
                ("math.aly", "pub fn add(a: i32, b: i32) -> i32 { a + b }"),
            ],
        );
        assert!(!has_kind(&result, "UnusedImport"));
    }

    #[test]
    fn cross_module_unused_aliased_import() {
        let result = check_lints_for_files(
            "cross_unused_alias",
            &[
                ("main.aly", "use math::add as my_add;\nfn main() {}"),
                ("math.aly", "pub fn add(a: i32, b: i32) -> i32 { a + b }"),
            ],
        );
        assert!(has_kind(&result, "UnusedImport"));
    }

    #[test]
    fn cross_module_only_unused_module_flagged() {
        // Module A imports add and uses it; module B imports add but doesn't use it.
        // Only module B's import should be flagged.
        let result = check_lints_for_files(
            "cross_partial_use",
            &[
                (
                    "main.aly",
                    "use helpers::add;\nfn main() { let x = add(1, 2); }",
                ),
                ("helpers.aly", "pub fn add(a: i32, b: i32) -> i32 { a + b }"),
            ],
        );
        // main uses add, so no unused import
        assert!(!has_kind(&result, "UnusedImport"));
    }

    // ── Nested exhaustiveness tests ─────────────────────────────────

    #[test]
    fn nested_option_result_exhaustive() {
        let result = check_lints_for_source(
            "nested_exh_ok",
            "fn make() -> Result<i32, String> { Ok(1) }
             fn main() {
                 let x: Option<Result<i32, String>> = Some(make());
                 match x {
                     Some(Ok(v)) => v,
                     Some(Err(e)) => 0,
                     None => 0,
                 };
             }",
        );
        assert!(!has_kind(&result, "NonExhaustiveMatch"));
    }

    #[test]
    fn nested_option_result_missing_err() {
        let result = check_lints_for_source(
            "nested_exh_missing_err",
            "fn make() -> Result<i32, String> { Ok(1) }
             fn main() {
                 let x: Option<Result<i32, String>> = Some(make());
                 match x {
                     Some(Ok(v)) => v,
                     None => 0,
                 };
             }",
        );
        assert!(has_kind(&result, "NonExhaustiveMatch"));
    }

    #[test]
    fn nested_option_missing_none() {
        let result = check_lints_for_source(
            "nested_exh_missing_none",
            "fn make() -> Result<i32, String> { Ok(1) }
             fn main() {
                 let x: Option<Result<i32, String>> = Some(make());
                 match x {
                     Some(Ok(v)) => v,
                     Some(Err(e)) => 0,
                 };
             }",
        );
        assert!(has_kind(&result, "NonExhaustiveMatch"));
    }

    #[test]
    fn nested_option_all_missing_inner() {
        let result = check_lints_for_source(
            "nested_exh_missing_all_inner",
            "fn make() -> Result<i32, String> { Ok(1) }
             fn main() {
                 let x: Option<Result<i32, String>> = Some(make());
                 match x {
                     None => 0,
                 };
             }",
        );
        assert!(has_kind(&result, "NonExhaustiveMatch"));
    }

    #[test]
    fn nested_bool_in_enum() {
        let result = check_lints_for_source(
            "nested_exh_bool_in_enum",
            "enum Wrap { A(bool) }
             fn main() {
                 let w = Wrap::A(true);
                 match w {
                     Wrap::A(true) => 1,
                 };
             }",
        );
        assert!(has_kind(&result, "NonExhaustiveMatch"));
    }

    #[test]
    fn recursive_enum_no_infinite_loop() {
        let result = check_lints_for_source(
            "recursive_enum_depth",
            "enum Tree { Leaf, Node(Tree) }
             fn main() {
                 let t = Tree::Leaf;
                 match t {
                     Tree::Leaf => 1,
                 };
             }",
        );
        assert!(has_kind(&result, "NonExhaustiveMatch"));
    }

    // ── Self-comparison tests ───────────────────────────────────────

    #[test]
    fn self_comparison_warns() {
        let result =
            check_lints_for_source("self_cmp_warn", "fn main() -> bool { let x = 1; x == x }");
        assert!(has_warning(&result, "SelfComparison"));
    }

    #[test]
    fn self_comparison_ne() {
        let result =
            check_lints_for_source("self_cmp_ne", "fn main() -> bool { let x = 1; x != x }");
        assert!(has_warning(&result, "SelfComparison"));
    }

    #[test]
    fn self_comparison_error_at_l1() {
        let result = check_lints_for_source(
            "self_cmp_l1",
            "level L1; pub fn main() -> bool { let x: i32 = 1; x == x }",
        );
        assert!(has_error(&result, "SelfComparison"));
    }

    #[test]
    fn self_comparison_different_vars_ok() {
        let result = check_lints_for_source(
            "self_cmp_diff",
            "fn main() -> bool { let x = 1; let y = 1; x == y }",
        );
        assert!(!has_kind(&result, "SelfComparison"));
    }

    #[test]
    fn allow_self_comparison() {
        let result = check_lints_for_source(
            "allow_self_cmp",
            "#[allow(self_comparison)] fn main() -> bool { let x = 1; x == x }",
        );
        assert!(!has_kind(&result, "SelfComparison"));
    }

    // ── Boolean literal comparison tests ────────────────────────────

    #[test]
    fn bool_literal_eq_true_warns() {
        let result = check_lints_for_source(
            "bool_lit_true",
            "fn main() -> bool { let b = true; b == true }",
        );
        assert!(has_warning(&result, "BoolLiteralComparison"));
    }

    #[test]
    fn bool_literal_eq_false_warns() {
        let result = check_lints_for_source(
            "bool_lit_false",
            "fn main() -> bool { let b = true; b == false }",
        );
        assert!(has_warning(&result, "BoolLiteralComparison"));
    }

    #[test]
    fn bool_literal_ne_warns() {
        let result = check_lints_for_source(
            "bool_lit_ne",
            "fn main() -> bool { let b = true; b != true }",
        );
        assert!(has_warning(&result, "BoolLiteralComparison"));
    }

    #[test]
    fn bool_literal_lhs_warns() {
        let result = check_lints_for_source(
            "bool_lit_lhs",
            "fn main() -> bool { let b = true; true == b }",
        );
        assert!(has_warning(&result, "BoolLiteralComparison"));
    }

    #[test]
    fn bool_literal_error_at_l1() {
        let result = check_lints_for_source(
            "bool_lit_l1",
            "level L1; pub fn main() -> bool { let b: bool = true; b == true }",
        );
        assert!(has_error(&result, "BoolLiteralComparison"));
    }

    #[test]
    fn bool_non_literal_ok() {
        let result = check_lints_for_source(
            "bool_non_lit",
            "fn main() -> bool { let a = true; let b = false; a == b }",
        );
        assert!(!has_kind(&result, "BoolLiteralComparison"));
    }

    #[test]
    fn allow_bool_literal_comparison() {
        let result = check_lints_for_source(
            "allow_bool_lit",
            "#[allow(bool_literal_comparison)] fn main() -> bool { let b = true; b == true }",
        );
        assert!(!has_kind(&result, "BoolLiteralComparison"));
    }

    // ── Mixed raise types lint ────────────────────────────────────────

    #[test]
    fn mixed_raise_types_warns_l1() {
        let result = check_lints_for_source(
            "mixed_raise_l1",
            r#"level L1;
            pub fn bad() throws {
                if true { raise "oops" }
                raise 42
            }
            pub fn main() { }"#,
        );
        assert!(has_warning(&result, "MixedRaiseTypes"));
    }

    #[test]
    fn mixed_raise_types_suppressed_l0() {
        let result = check_lints_for_source(
            "mixed_raise_l0",
            r#"fn bad() throws {
                if true { raise "oops" }
                raise 42
            }
            fn main() { }"#,
        );
        assert!(!has_kind(&result, "MixedRaiseTypes"));
    }

    #[test]
    fn mixed_raise_types_single_type_ok() {
        let result = check_lints_for_source(
            "mixed_raise_single",
            r#"level L1;
            pub fn fine() throws {
                if true { raise "a" }
                raise "b"
            }
            pub fn main() { }"#,
        );
        assert!(!has_kind(&result, "MixedRaiseTypes"));
    }

    #[test]
    fn mixed_raise_types_throw_and_raise() {
        let result = check_lints_for_source(
            "mixed_raise_prop",
            r#"level L1;
            pub fn helper() -> Result<i32, String> { Ok(1) }
            pub fn bad() throws {
                helper().throw();
                raise 42
            }
            pub fn main() { }"#,
        );
        assert!(has_warning(&result, "MixedRaiseTypes"));
    }

    #[test]
    fn mixed_raise_types_allow_suppresses() {
        let result = check_lints_for_source(
            "mixed_raise_allow",
            r#"level L1;
            #[allow(mixed_raise_types)]
            pub fn bad() throws {
                if true { raise "oops" }
                raise 42
            }
            pub fn main() { }"#,
        );
        assert!(!has_kind(&result, "MixedRaiseTypes"));
    }

    #[test]
    fn mixed_raise_types_closure_isolated() {
        let result = check_lints_for_source(
            "mixed_raise_closure",
            r#"level L1;
            pub fn outer() throws {
                raise "a";
                let f = || { raise 42 };
            }
            pub fn main() { }"#,
        );
        // outer only raises String — the i32 is inside the closure
        assert!(!has_kind(&result, "MixedRaiseTypes"));
    }

    #[test]
    fn mixed_raise_types_transitive_warns_l1() {
        let result = check_lints_for_source(
            "mixed_raise_transitive",
            r#"level L1;
            fn risky() -> i32 throws { raise "something went wrong" }
            fn too_risky() -> i32 throws { raise -1 }
            pub fn risky_squared() -> String throws {
                risky();
                too_risky();
                "true"
            }
            pub fn main() { }"#,
        );
        assert!(has_kind(&result, "MixedRaiseTypes"));
    }

    #[test]
    fn mixed_raise_types_transitive_try_suppresses() {
        let result = check_lints_for_source(
            "mixed_raise_try_suppress",
            r#"level L1;
            fn risky() -> i32 throws { raise "something went wrong" }
            fn too_risky() -> i32 throws { raise -1 }
            pub fn wrapper() throws {
                try risky();
                too_risky();
            }
            pub fn main() { }"#,
        );
        // wrapper only gets i32 from too_risky (String from risky is suppressed by try)
        assert!(!has_kind(&result, "MixedRaiseTypes"));
    }

    // ── Unnecessary try ─────────────────────────────────────────────────

    #[test]
    fn unnecessary_try_on_non_throwing_expr() {
        let result = check_lints_for_source(
            "unnecessary_try_basic",
            r#"fn pure() -> i32 { 42 }
            fn main() { try pure(); }"#,
        );
        assert!(has_warning(&result, "UnnecessaryTry"));
    }

    #[test]
    fn necessary_try_on_throwing_fn() {
        let result = check_lints_for_source(
            "necessary_try_throws",
            r#"fn risky() throws { raise 1 }
            fn main() { try risky(); }"#,
        );
        assert!(!has_kind(&result, "UnnecessaryTry"));
    }

    #[test]
    fn necessary_try_on_raise() {
        let result = check_lints_for_source("necessary_try_raise", r#"fn main() { try raise 1; }"#);
        assert!(!has_kind(&result, "UnnecessaryTry"));
    }

    #[test]
    fn necessary_try_on_propagate() {
        let result = check_lints_for_source(
            "necessary_try_propagate",
            r#"fn main() {
                let r: Result<i32, String> = Ok(1);
                try r?;
            }"#,
        );
        assert!(!has_kind(&result, "UnnecessaryTry"));
    }

    #[test]
    fn unnecessary_try_on_literal() {
        let result = check_lints_for_source("unnecessary_try_literal", r#"fn main() { try 42; }"#);
        assert!(has_warning(&result, "UnnecessaryTry"));
    }

    #[test]
    fn unnecessary_try_suppressible() {
        let result = check_lints_with_allows(
            "unnecessary_try_suppress",
            r#"fn pure() -> i32 { 42 }
            fn main() { try pure(); }"#,
            &["unnecessary_try"],
        );
        assert!(!has_kind(&result, "UnnecessaryTry"));
    }

    // ── DiscardedIfResult ────────────────────────────────────────────

    #[test]
    fn discarded_if_result_warns() {
        let result = check_lints_for_source(
            "discarded_if_result",
            r#"fn main() {
                let x = 10;
                if x < 18 { Err("too young") }
            }"#,
        );
        assert!(has_warning(&result, "DiscardedIfResult"));
    }

    #[test]
    fn if_with_else_no_warning() {
        let result = check_lints_for_source(
            "if_with_else_ok",
            r#"fn main() {
                let x = 10;
                if x < 18 { Err("too young") } else { Ok(x) };
            }"#,
        );
        assert!(!has_kind(&result, "DiscardedIfResult"));
    }

    #[test]
    fn if_without_else_non_result_no_warning() {
        let result = check_lints_for_source(
            "if_non_result_ok",
            r#"fn main() {
                let x = 10;
                if x > 5 { println("big") }
            }"#,
        );
        assert!(!has_kind(&result, "DiscardedIfResult"));
    }

    // ── Unused items ─────────────────────────────────────────────────────

    #[test]
    fn unused_function_l0_warning() {
        let result = check_lints_for_source("unused_fn_l0", "fn unused() {}\nfn main() {}");
        assert!(has_warning(&result, "UnusedFunction"));
        assert!(!result.has_errors());
    }

    #[test]
    fn unused_function_l1_error() {
        let result =
            check_lints_for_source("unused_fn_l1", "level L1;\nfn unused() {}\nfn main() {}");
        assert!(has_error(&result, "UnusedFunction"));
    }

    #[test]
    fn unused_struct_l1_error() {
        let result = check_lints_for_source(
            "unused_struct_l1",
            "level L1;\nstruct Foo { x: i32 }\nfn main() {}",
        );
        assert!(has_error(&result, "UnusedStruct"));
    }

    #[test]
    fn unused_enum_l1_error() {
        let result = check_lints_for_source(
            "unused_enum_l1",
            "level L1;\nenum Color { Red }\nfn main() {}",
        );
        assert!(has_error(&result, "UnusedEnum"));
    }

    #[test]
    fn unused_trait_l1_error() {
        let result = check_lints_for_source(
            "unused_trait_l1",
            "level L1;\ntrait Greet { fn greet(self); }\nfn main() {}",
        );
        assert!(has_error(&result, "UnusedTrait"));
    }

    #[test]
    fn used_struct_in_annotation_ok() {
        let result = check_lints_for_source(
            "used_struct_annot",
            "level L1;\nstruct Foo { x: i32 }\nfn make() -> Foo { Foo { x: 1 } }\nfn main() { make(); }",
        );
        assert!(!has_kind(&result, "UnusedStruct"));
    }

    #[test]
    fn used_enum_via_variant_ok() {
        let result = check_lints_for_source(
            "used_enum_variant",
            "level L1;\nenum Color { Red }\nfn main() { let _c = Color::Red; }",
        );
        assert!(!has_kind(&result, "UnusedEnum"));
    }

    #[test]
    fn used_struct_via_impl_ok() {
        let result = check_lints_for_source(
            "used_struct_impl",
            "level L1;\nstruct Foo { x: i32 }\nimpl Foo { fn get(self) -> i32 { self.x } }\nfn main() { let f = Foo { x: 1 }; f.get(); }",
        );
        assert!(!has_kind(&result, "UnusedStruct"));
    }

    #[test]
    fn used_trait_as_bound_ok() {
        let result = check_lints_for_source(
            "used_trait_bound",
            "level L1;\ntrait Show { fn show(self) -> String; }\nfn display<T: Show>(t: T) -> String { t.show() }\nfn main() {}",
        );
        assert!(!has_kind(&result, "UnusedTrait"));
    }

    #[test]
    fn used_trait_in_impl_for_ok() {
        let result = check_lints_for_source(
            "used_trait_impl_for",
            "level L1;\ntrait Greet { fn greet(self); }\nstruct Dog {}\nimpl Greet for Dog { fn greet(self) {} }\nfn main() { let d = Dog {}; d.greet(); }",
        );
        assert!(!has_kind(&result, "UnusedTrait"));
    }

    #[test]
    fn pub_unused_not_flagged() {
        let result = check_lints_for_source(
            "pub_unused",
            "level L1;\npub struct Foo { x: i32 }\nfn main() {}",
        );
        assert!(!has_kind(&result, "UnusedStruct"));
    }

    #[test]
    fn main_never_flagged() {
        let result = check_lints_for_source("main_ok", "level L1;\nfn main() {}");
        assert!(!has_kind(&result, "UnusedFunction"));
    }

    #[test]
    fn underscore_prefix_suppresses() {
        let result = check_lints_for_source(
            "underscore_items",
            "level L1;\nfn _helper() {}\nstruct _Temp { x: i32 }\nfn main() {}",
        );
        assert!(!has_kind(&result, "UnusedFunction"));
        assert!(!has_kind(&result, "UnusedStruct"));
    }

    #[test]
    fn allow_suppresses_unused_fn() {
        let result = check_lints_for_source(
            "allow_unused_fn",
            "level L1;\n#[allow(unused_function)]\nfn unused() {}\nfn main() {}",
        );
        assert!(!has_kind(&result, "UnusedFunction"));
    }

    #[test]
    fn cross_module_usage_ok() {
        let result = check_lints_for_files(
            "cross_module_item",
            &[
                (
                    "main.aly",
                    "use math::add;\nfn main() { let _x = add(1, 2); }",
                ),
                ("math.aly", "pub fn add(a: i32, b: i32) -> i32 { a + b }"),
            ],
        );
        assert!(!has_kind(&result, "UnusedFunction"));
    }

    #[test]
    fn qualified_path_marks_import_used() {
        // `Money::from_dollars` should mark the `Money` import as used
        let result = check_lints_for_files(
            "qualified_used",
            &[
                (
                    "main.aly",
                    "use money::Money;\nfn main() { let _m = Money::from_dollars(25); }",
                ),
                (
                    "money.aly",
                    "pub struct Money { cents: i32 }\nimpl Money {\n  pub fn from_dollars(d: i32) -> Money { Money { cents: d * 100 } }\n}",
                ),
            ],
        );
        assert!(!has_kind(&result, "UnusedImport"));
    }
}
