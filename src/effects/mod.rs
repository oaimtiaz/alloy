use std::collections::{HashMap, HashSet};

use crate::common::{NodeId, Span};
use crate::parser::ast::*;
use crate::resolve::{DefId, Definition, ResolveResult};
use crate::types::{Type, TypeCheckResult};

// ── Effect set ──────────────────────────────────────────────────────────────

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct EffectSet {
    pub throws: bool,
    pub blocking: bool,
    pub is_async: bool,
}

impl EffectSet {
    /// Returns true if `self` has strictly more effects than `other`.
    fn is_superset_of(&self, other: &EffectSet) -> bool {
        (self.throws || !other.throws)
            && (self.blocking || !other.blocking)
            && (self.is_async || !other.is_async)
            && self != other
    }
}

// ── Diagnostics ─────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub struct EffectDiagnostic {
    pub span: Span,
    pub kind: EffectDiagnosticKind,
}

#[derive(Debug, Clone)]
pub enum EffectDiagnosticKind {
    BlockingInAsyncContext { callee: String },
}

pub struct EffectCheckResult {
    pub fn_effects: HashMap<DefId, EffectSet>,
    pub fn_raise_types: HashMap<DefId, HashSet<String>>,
    pub diagnostics: Vec<EffectDiagnostic>,
    /// NodeIds of `try` expressions whose inner expression cannot throw.
    pub unnecessary_try: HashSet<NodeId>,
    /// For each function that infers `throws`, the span+message of the first throw source.
    pub fn_throw_sources: HashMap<DefId, (Span, String)>,
}

impl EffectCheckResult {
    pub fn has_errors(&self) -> bool {
        !self.diagnostics.is_empty()
    }
}

pub fn display_diagnostic(diag: &EffectDiagnostic) -> String {
    match &diag.kind {
        EffectDiagnosticKind::BlockingInAsyncContext { callee } => {
            format!(
                "cannot call blocking function `{}` from async context without `await blocking {{ }}`",
                callee
            )
        }
    }
}

// ── EffectChecker ───────────────────────────────────────────────────────────

struct EffectChecker<'a> {
    resolutions: &'a HashMap<NodeId, DefId>,
    definitions: &'a HashMap<DefId, Definition>,
    typed: &'a TypeCheckResult,
    stdlib_result_type: DefId,
    stdlib_option_type: DefId,
    fn_effects: HashMap<DefId, EffectSet>,
    current_fn_effects: EffectSet,
    fn_raise_types: HashMap<DefId, HashSet<String>>,
    current_raise_types: HashSet<String>,
    in_try: bool,
    in_await_blocking: bool,
    current_fn_returns_result: bool,
    validating: bool,
    diagnostics: Vec<EffectDiagnostic>,
    /// Tracks whether any throw-inducing action occurred inside the current `try`.
    threw_in_current_try: bool,
    /// Collected during validation: `try` NodeIds where inner never throws.
    unnecessary_try: HashSet<NodeId>,
    /// During validation: the first throw source found in the current function.
    current_throw_source: Option<(Span, String)>,
    /// Collected during validation: first throw source per function.
    fn_throw_sources: HashMap<DefId, (Span, String)>,
}

impl<'a> EffectChecker<'a> {
    fn new(resolved: &'a ResolveResult, typed: &'a TypeCheckResult) -> Self {
        Self {
            resolutions: &resolved.resolutions,
            definitions: &resolved.definitions,
            typed,
            stdlib_result_type: resolved.stdlib.result_type,
            stdlib_option_type: resolved.stdlib.option_type,
            fn_effects: HashMap::new(),
            current_fn_effects: EffectSet::default(),
            fn_raise_types: HashMap::new(),
            current_raise_types: HashSet::new(),
            in_try: false,
            in_await_blocking: false,
            current_fn_returns_result: false,
            validating: false,
            diagnostics: Vec::new(),
            threw_in_current_try: false,
            unnecessary_try: HashSet::new(),
            current_throw_source: None,
            fn_throw_sources: HashMap::new(),
        }
    }

    fn emit(&mut self, span: Span, kind: EffectDiagnosticKind) {
        self.diagnostics.push(EffectDiagnostic { span, kind });
    }

    fn find_def_id_for_name(&self, name: &str, span: Span) -> Option<DefId> {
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

    fn def_id_name(&self, def_id: DefId) -> String {
        match self.definitions.get(&def_id) {
            Some(Definition::Fn { name, .. }) => name.clone(),
            _ => "<unknown>".to_string(),
        }
    }

    fn with_try<F: FnOnce(&mut Self)>(&mut self, f: F) {
        let prev = self.in_try;
        self.in_try = true;
        f(self);
        self.in_try = prev;
    }

    fn with_await_blocking<F: FnOnce(&mut Self)>(&mut self, f: F) {
        let prev = self.in_await_blocking;
        self.in_await_blocking = true;
        f(self);
        self.in_await_blocking = prev;
    }

    fn collect_fn_effects(&mut self, module: &Module) {
        for item in &module.items {
            match &item.node {
                Item::Fn(f) => self.collect_one_fn(f),
                Item::Impl(i) => {
                    for method in &i.methods {
                        self.collect_one_fn(&method.node);
                    }
                }
                Item::Trait(t) => {
                    for method in &t.methods {
                        self.collect_one_fn(&method.node);
                    }
                }
                _ => {}
            }
        }
    }

    fn collect_one_fn(&mut self, f: &FnDef) {
        let def_id = match self.find_def_id_for_name(&f.name.name, f.name.span) {
            Some(id) => id,
            None => return,
        };

        let effects = EffectSet {
            throws: f.effects.throws.is_some(),
            blocking: f.effects.blocking.is_some(),
            is_async: f.effects.is_async.is_some(),
        };

        self.fn_effects.insert(def_id, effects);
    }

    fn infer_and_validate(&mut self, module: &Module) {
        let fn_bodies = self.collect_fn_bodies(module);
        // Safety: both EffectSet (3 booleans) and raise type sets (union-only with finite
        // universe of type strings) are monotonically increasing. Each iteration must add
        // at least one new boolean flip or (DefId, type) pair, so max_iters = N+1 suffices.
        let max_iters = self.fn_effects.len() + 1;

        // Fixed-point inference
        for iter in 0..max_iters {
            let mut changed = false;

            for &(def_id, fn_def) in &fn_bodies {
                self.current_fn_effects = self.fn_effects.get(&def_id).copied().unwrap_or_default();
                self.current_raise_types = self
                    .fn_raise_types
                    .get(&def_id)
                    .cloned()
                    .unwrap_or_default();
                self.in_try = false;
                self.in_await_blocking = false;
                self.current_fn_returns_result = self.typed.fn_sigs.get(&def_id)
                    .map(|sig| {
                        let ty = self.typed.get_type(sig.ret);
                        matches!(ty, Type::Enum { def_id, .. } if *def_id == self.stdlib_result_type)
                    })
                    .unwrap_or(false);
                self.validating = false;

                if let Some(body) = &fn_def.body {
                    self.check_expr(body);
                }

                let old = self.fn_effects.get(&def_id).copied().unwrap_or_default();
                if self.current_fn_effects != old && self.current_fn_effects.is_superset_of(&old) {
                    self.fn_effects.insert(def_id, self.current_fn_effects);
                    changed = true;
                }

                // Use set equality — safe because sets only grow (union-only)
                let old_raise = self.fn_raise_types.get(&def_id);
                if old_raise != Some(&self.current_raise_types) {
                    self.fn_raise_types
                        .insert(def_id, self.current_raise_types.clone());
                    changed = true;
                }
            }

            if !changed {
                break;
            }

            assert!(
                iter < max_iters - 1,
                "effect inference did not converge after {} iterations (bug)",
                max_iters
            );
        }

        self.validating = true;
        for &(def_id, fn_def) in &fn_bodies {
            self.current_fn_effects = self.fn_effects.get(&def_id).copied().unwrap_or_default();
            self.in_try = false;
            self.in_await_blocking = false;
            self.current_fn_returns_result = self.typed.fn_sigs.get(&def_id)
                .map(|sig| {
                    let ty = self.typed.get_type(sig.ret);
                    matches!(ty, Type::Enum { def_id, .. } if *def_id == self.stdlib_result_type)
                })
                .unwrap_or(false);
            self.current_throw_source = None;

            if let Some(body) = &fn_def.body {
                self.check_expr(body);
            }

            if let Some(source) = self.current_throw_source.take() {
                self.fn_throw_sources.insert(def_id, source);
            }
        }
    }

    fn collect_fn_bodies<'m>(&self, module: &'m Module) -> Vec<(DefId, &'m FnDef)> {
        let mut bodies = Vec::new();
        for item in &module.items {
            match &item.node {
                Item::Fn(f) => {
                    if let Some(def_id) = self.find_def_id_for_name(&f.name.name, f.name.span) {
                        bodies.push((def_id, f));
                    }
                }
                Item::Impl(i) => {
                    for method in &i.methods {
                        if let Some(def_id) =
                            self.find_def_id_for_name(&method.node.name.name, method.node.name.span)
                        {
                            bodies.push((def_id, &method.node));
                        }
                    }
                }
                Item::Trait(t) => {
                    for method in &t.methods {
                        if let Some(def_id) =
                            self.find_def_id_for_name(&method.node.name.name, method.node.name.span)
                        {
                            bodies.push((def_id, &method.node));
                        }
                    }
                }
                _ => {}
            }
        }
        bodies
    }

    fn check_expr(&mut self, expr: &Spanned<Expr>) {
        match &expr.node {
            Expr::Call { callee, args } => {
                self.check_expr(callee);
                for arg in args {
                    self.check_expr(arg);
                }
                self.check_callee_effects(callee.id, expr.span);
            }

            Expr::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                self.check_expr(receiver);
                for arg in args {
                    self.check_expr(arg);
                }
                self.check_method_effects(expr.id, expr.span);
                if method.name == "throw" {
                    if let Some(&tid) = self.typed.node_types.get(&receiver.id) {
                        let ty = self.typed.get_type(tid);
                        if let Type::Enum { def_id, type_args } = ty {
                            if *def_id == self.stdlib_result_type && type_args.len() == 2 {
                                let ty_name = crate::types::format_type(
                                    type_args[1],
                                    self.typed,
                                    self.definitions,
                                );
                                self.current_raise_types.insert(ty_name);
                                if self.in_try {
                                    self.threw_in_current_try = true;
                                } else {
                                    self.current_fn_effects.throws = true;
                                    if self.validating && self.current_throw_source.is_none() {
                                        self.current_throw_source = Some((expr.span, "`.throw()` can raise here".into()));
                                    }
                                }
                            } else if *def_id == self.stdlib_option_type && type_args.len() == 1 {
                                self.current_raise_types.insert("String".to_string());
                                if self.in_try {
                                    self.threw_in_current_try = true;
                                } else {
                                    self.current_fn_effects.throws = true;
                                    if self.validating && self.current_throw_source.is_none() {
                                        self.current_throw_source = Some((expr.span, "`.throw()` can raise here".into()));
                                    }
                                }
                            }
                        }
                    }
                }
            }

            Expr::Try(inner) => {
                let prev_threw = self.threw_in_current_try;
                self.threw_in_current_try = false;
                self.with_try(|this| this.check_expr(inner));
                if self.validating && !self.threw_in_current_try {
                    self.unnecessary_try.insert(expr.id);
                }
                self.threw_in_current_try = prev_threw;
            }

            Expr::Propagate(inner) => {
                // `?` propagates errors — infers throws on the enclosing function
                // (same as `raise`), unless inside a `try` block or in a Result-returning fn
                self.check_expr(inner);
                if self.in_try {
                    self.threw_in_current_try = true;
                } else if !self.current_fn_returns_result {
                    // Only infer throws when NOT in a Result-returning fn.
                    // In Result fns, `?` early-returns Err(e) through the return channel.
                    self.current_fn_effects.throws = true;
                    if self.validating && self.current_throw_source.is_none() {
                        self.current_throw_source = Some((expr.span, "`?` propagates error here".into()));
                    }
                    if let Some(&tid) = self.typed.node_types.get(&inner.id) {
                        let ty = self.typed.get_type(tid);
                        if let Type::Enum { def_id, type_args } = ty {
                            if *def_id == self.stdlib_result_type && type_args.len() == 2 {
                                let ty_name = crate::types::format_type(
                                    type_args[1],
                                    self.typed,
                                    self.definitions,
                                );
                                self.current_raise_types.insert(ty_name);
                            }
                        }
                    }
                }
            }

            Expr::Await(inner) => {
                self.current_fn_effects.is_async = true;
                self.check_expr(inner);
            }

            Expr::AwaitBlocking(inner) => {
                self.current_fn_effects.is_async = true;
                self.with_await_blocking(|this| this.check_expr(inner));
            }

            // Closures: skip body — closures are separate callable units
            Expr::Closure { .. } => {}

            Expr::Block(block) => self.check_block(block),

            Expr::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.check_expr(condition);
                self.check_expr(then_branch);
                if let Some(el) = else_branch {
                    self.check_expr(el);
                }
            }

            Expr::Match { scrutinee, arms } => {
                self.check_expr(scrutinee);
                for arm in arms {
                    if let Some(guard) = &arm.guard {
                        self.check_expr(guard);
                    }
                    self.check_expr(&arm.body);
                }
            }

            Expr::Loop { body } => self.check_expr(body),

            Expr::While { condition, body } => {
                self.check_expr(condition);
                self.check_expr(body);
            }

            Expr::For { iterable, body, .. } => {
                self.check_expr(iterable);
                self.check_expr(body);
            }

            Expr::Binary { left, right, .. } => {
                self.check_expr(left);
                self.check_expr(right);
            }

            Expr::Unary { operand, .. } => self.check_expr(operand),

            Expr::Return(val) | Expr::Break(val) => {
                if let Some(v) = val {
                    self.check_expr(v);
                }
            }

            Expr::Raise(inner) => {
                self.check_expr(inner);
                if self.in_try {
                    self.threw_in_current_try = true;
                }
                self.current_fn_effects.throws = true;
                if self.validating && self.current_throw_source.is_none() {
                    self.current_throw_source = Some((expr.span, "raise expression here".into()));
                }
                if let Some(&tid) = self.typed.node_types.get(&inner.id) {
                    let ty_name = crate::types::format_type(tid, self.typed, self.definitions);
                    self.current_raise_types.insert(ty_name);
                }
            }

            Expr::Field { object, .. } => self.check_expr(object),

            Expr::Index { object, index } => {
                self.check_expr(object);
                self.check_expr(index);
            }

            Expr::StructLiteral { fields, rest, .. } => {
                for field in fields {
                    self.check_expr(&field.value);
                }
                if let Some(r) = rest {
                    self.check_expr(r);
                }
            }

            Expr::Tuple(elems) => {
                for elem in elems {
                    self.check_expr(elem);
                }
            }

            Expr::Cast { expr, .. } => self.check_expr(expr),

            Expr::Interpolation(parts) => {
                for part in parts {
                    self.check_expr(part);
                }
            }

            Expr::Range { start, end } => {
                self.check_expr(start);
                self.check_expr(end);
            }

            Expr::Literal(_) | Expr::Path(_) | Expr::Continue | Expr::Error => {}
        }
    }

    fn check_block(&mut self, block: &Block) {
        for stmt in &block.stmts {
            self.check_stmt(stmt);
        }
        if let Some(tail) = &block.tail_expr {
            self.check_expr(tail);
        }
    }

    fn check_stmt(&mut self, stmt: &Spanned<Stmt>) {
        match &stmt.node {
            Stmt::Let(binding) => self.check_expr(&binding.value),
            Stmt::Var(binding) => {
                if let Some(val) = &binding.value {
                    self.check_expr(val);
                }
            }
            Stmt::Assign(a) => {
                self.check_expr(&a.target);
                self.check_expr(&a.value);
            }
            Stmt::AssignOp(a) => {
                self.check_expr(&a.target);
                self.check_expr(&a.value);
            }
            Stmt::Expr(e) => self.check_expr(e),
            Stmt::Error => {}
        }
    }

    fn check_callee_effects(&mut self, callee_node_id: NodeId, call_span: Span) {
        let def_id = match self.resolutions.get(&callee_node_id) {
            Some(&id) => id,
            None => return,
        };
        self.apply_callee_effects(def_id, call_span);
    }

    fn check_method_effects(&mut self, expr_node_id: NodeId, call_span: Span) {
        let def_id = match self.typed.method_resolutions.get(&expr_node_id) {
            Some(&id) => id,
            None => return,
        };
        self.apply_callee_effects(def_id, call_span);
    }

    fn apply_callee_effects(&mut self, callee_def_id: DefId, call_span: Span) {
        let callee_effects = match self.fn_effects.get(&callee_def_id) {
            Some(&e) => e,
            None => return,
        };

        if callee_effects.throws {
            if self.in_try {
                self.threw_in_current_try = true;
            } else {
                self.current_fn_effects.throws = true;
                if self.validating && self.current_throw_source.is_none() {
                    let name = self.def_id_name(callee_def_id);
                    self.current_throw_source = Some((call_span, format!("call to `{}` can throw", name)));
                }
                // Transitively propagate raise types from callee
                if let Some(callee_types) = self.fn_raise_types.get(&callee_def_id).cloned() {
                    self.current_raise_types.extend(callee_types);
                }
            }
        }

        if callee_effects.blocking {
            self.current_fn_effects.blocking = true;

            // Hard error: blocking in async without await blocking { }
            if self.validating && self.current_fn_effects.is_async && !self.in_await_blocking {
                let callee_name = self.def_id_name(callee_def_id);
                self.emit(
                    call_span,
                    EffectDiagnosticKind::BlockingInAsyncContext {
                        callee: callee_name,
                    },
                );
            }
        }
    }
}

// ── Public API ──────────────────────────────────────────────────────────────

pub fn check_effects(
    module: &Module,
    resolved: &ResolveResult,
    typed: &TypeCheckResult,
) -> EffectCheckResult {
    let mut checker = EffectChecker::new(resolved, typed);
    checker.collect_fn_effects(module);

    // Seed stdlib effects: input is blocking
    if let Some(&def_id) = resolved.stdlib.functions.get("input") {
        checker.fn_effects.insert(
            def_id,
            EffectSet {
                throws: false,
                blocking: true,
                is_async: false,
            },
        );
    }

    checker.infer_and_validate(module);

    EffectCheckResult {
        fn_effects: checker.fn_effects,
        fn_raise_types: checker.fn_raise_types,
        diagnostics: checker.diagnostics,
        unnecessary_try: checker.unnecessary_try,
        fn_throw_sources: checker.fn_throw_sources,
    }
}

// ── Tests ───────────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;

    fn check_str(source: &str) -> EffectCheckResult {
        let parse_result = crate::parser::parse(source);
        assert!(
            !parse_result.has_errors(),
            "parse errors: {:?}",
            parse_result.diagnostics
        );
        let resolved = crate::resolve::resolve(&parse_result.module);
        assert!(
            !resolved.has_errors(),
            "resolve errors: {:?}",
            resolved.diagnostics
        );
        let typed = crate::types::check(&parse_result.module, &resolved);
        assert!(!typed.has_errors(), "type errors: {:?}", typed.diagnostics);
        check_effects(&parse_result.module, &resolved, &typed)
    }

    fn assert_no_errors(result: &EffectCheckResult) {
        assert!(
            result.diagnostics.is_empty(),
            "unexpected effect errors: {:?}",
            result.diagnostics
        );
    }

    fn assert_has_error(result: &EffectCheckResult, expected: &str) {
        let found = result.diagnostics.iter().any(|d| {
            let msg = display_diagnostic(d);
            msg.contains(expected)
        });
        assert!(
            found,
            "expected error containing '{}', got: {:?}",
            expected,
            result
                .diagnostics
                .iter()
                .map(display_diagnostic)
                .collect::<Vec<_>>()
        );
    }

    fn assert_fn_has_effect(
        result: &EffectCheckResult,
        source: &str,
        fn_name: &str,
        check: impl Fn(&EffectSet) -> bool,
    ) {
        let parse_result = crate::parser::parse(source);
        let resolved = crate::resolve::resolve(&parse_result.module);
        // Find the DefId for fn_name
        let def_id = resolved
            .definitions
            .values()
            .find_map(|d| {
                if let Definition::Fn { def_id, name, .. } = d {
                    if name == fn_name { Some(*def_id) } else { None }
                } else {
                    None
                }
            })
            .unwrap_or_else(|| panic!("function `{}` not found in definitions", fn_name));

        let effects = result
            .fn_effects
            .get(&def_id)
            .unwrap_or_else(|| panic!("no effects for function `{}`", fn_name));

        assert!(
            check(effects),
            "effect check failed for `{}`: {:?}",
            fn_name,
            effects
        );
    }

    // ── Phase 1: Collection ─────────────────────────────────────────────

    #[test]
    fn no_effects_no_errors() {
        let r = check_str("fn f() { }");
        assert_no_errors(&r);
    }

    #[test]
    fn declared_throws_collected() {
        let src = "fn f() throws { }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_has_effect(&r, src, "f", |e| e.throws);
    }

    #[test]
    fn declared_blocking_collected() {
        let src = "fn f() blocking { }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_has_effect(&r, src, "f", |e| e.blocking);
    }

    #[test]
    fn declared_async_collected() {
        let src = "fn f() async { }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_has_effect(&r, src, "f", |e| e.is_async);
    }

    #[test]
    fn declared_multiple_effects_collected() {
        let src = "fn f() throws blocking { }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_has_effect(&r, src, "f", |e| e.throws && e.blocking);
    }

    // ── Phase 2: Inference + validation ─────────────────────────────────

    #[test]
    fn l0_infers_throws_from_call() {
        let src = "fn throwy() throws { }
                    fn caller() { throwy() }";
        let r = check_str(src);
        assert_no_errors(&r); // L0: silent inference
        assert_fn_has_effect(&r, src, "caller", |e| e.throws);
    }

    #[test]
    fn l0_infers_throws_transitively() {
        let src = "fn a() throws { }
                    fn b() { a() }
                    fn c() { b() }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_has_effect(&r, src, "b", |e| e.throws);
        assert_fn_has_effect(&r, src, "c", |e| e.throws);
    }

    #[test]
    fn try_suppresses_throws_inference() {
        let src = "fn throwy() throws { }
                    fn caller() { try throwy() }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_has_effect(&r, src, "caller", |e| !e.throws);
    }

    #[test]
    fn l0_forward_reference_throws() {
        let src = "fn caller() { callee() }
                    fn callee() throws { }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_has_effect(&r, src, "caller", |e| e.throws);
    }

    #[test]
    fn l0_infers_blocking_transitively() {
        let src = "fn io() blocking { }
                    fn mid() { io() }
                    fn top() { mid() }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_has_effect(&r, src, "mid", |e| e.blocking);
        assert_fn_has_effect(&r, src, "top", |e| e.blocking);
    }

    #[test]
    fn l0_infers_async_from_await() {
        let src = "fn work() async { }
                    fn caller() { work().await }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_has_effect(&r, src, "caller", |e| e.is_async);
    }

    #[test]
    fn blocking_in_async_without_await_blocking_error() {
        let src = "fn io() blocking { }
                    fn handler() async { io() }";
        let r = check_str(src);
        assert_has_error(&r, "cannot call blocking function `io` from async context");
    }

    #[test]
    fn blocking_in_async_with_await_blocking_ok() {
        let src = "fn io() blocking { }
                    fn handler() async { io().await.blocking }";
        let r = check_str(src);
        assert_no_errors(&r);
    }

    #[test]
    fn inferred_async_calling_blocking_still_error() {
        let src = "fn work() async { }
                    fn io() blocking { }
                    fn handler() { work().await; io() }";
        let r = check_str(src);
        assert_has_error(&r, "cannot call blocking function `io` from async context");
    }

    #[test]
    fn propagate_in_non_result_fn_is_type_error() {
        // `?` in a non-Result fn is now a type error (caught before effects)
        let src = "fn caller() -> i32 {
                        let r: Result<i32, String> = Ok(42);
                        r?
                    }";
        let parse_result = crate::parser::parse(src);
        let resolved = crate::resolve::resolve(&parse_result.module);
        let typed = crate::types::check(&parse_result.module, &resolved);
        assert!(typed.has_errors(), "expected type error for ? in non-Result fn");
    }

    #[test]
    fn mutual_recursion_with_throws() {
        // Both must be annotated throws for auto-propagation
        let src = "fn a() throws { b() }
                    fn b() throws { a() }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_has_effect(&r, src, "a", |e| e.throws);
        assert_fn_has_effect(&r, src, "b", |e| e.throws);
    }

    // ── Phase 3: Edge cases ─────────────────────────────────────────────

    #[test]
    fn no_crash_on_empty_fn() {
        let r = check_str(
            "fn f() { }
                            fn g() { f() }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn mutual_recursion_no_effects() {
        let src = "fn a() { b() }
                    fn b() { a() }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_has_effect(&r, src, "a", |e| !e.throws && !e.blocking && !e.is_async);
        assert_fn_has_effect(&r, src, "b", |e| !e.throws && !e.blocking && !e.is_async);
    }

    #[test]
    fn diamond_call_graph() {
        let src = "fn d() throws { }
                    fn b() { d() }
                    fn c() { d() }
                    fn a() { b(); c() }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_has_effect(&r, src, "a", |e| e.throws);
        assert_fn_has_effect(&r, src, "b", |e| e.throws);
        assert_fn_has_effect(&r, src, "c", |e| e.throws);
    }

    #[test]
    fn closure_skipped_in_enclosing_fn() {
        let src = "fn throwy() throws { }
                    fn f() {
                        let c = |x: i32| throwy();
                    }";
        let r = check_str(src);
        assert_no_errors(&r);
        // Closure body is skipped — f does NOT become throws
        assert_fn_has_effect(&r, src, "f", |e| !e.throws);
    }

    #[test]
    fn try_plus_blocking_combined() {
        let src = "fn risky() throws blocking { }
                    fn caller() { try risky() }";
        let r = check_str(src);
        assert_no_errors(&r);
        // try suppresses throws, but blocking still propagates
        assert_fn_has_effect(&r, src, "caller", |e| !e.throws && e.blocking);
    }

    // ── Raise keyword ───────────────────────────────────────────────────

    #[test]
    fn raise_infers_throws() {
        let src = "fn fail() { raise 42 }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_has_effect(&r, src, "fail", |e| e.throws);
    }

    #[test]
    fn raise_propagates_throws_transitively() {
        let src = "fn fail() { raise 42 }
                    fn caller() { fail() }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_has_effect(&r, src, "fail", |e| e.throws);
        assert_fn_has_effect(&r, src, "caller", |e| e.throws);
    }

    #[test]
    fn raise_in_try_suppressed() {
        let src = "fn fail() { raise 42 }
                    fn caller() { try fail() }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_has_effect(&r, src, "caller", |e| !e.throws);
    }

    // ── Raise type tracking ─────────────────────────────────────────────

    fn assert_fn_raise_types(
        result: &EffectCheckResult,
        source: &str,
        fn_name: &str,
        expected: &[&str],
    ) {
        let parse_result = crate::parser::parse(source);
        let resolved = crate::resolve::resolve(&parse_result.module);
        let def_id = resolved
            .definitions
            .values()
            .find_map(|d| {
                if let Definition::Fn { def_id, name, .. } = d {
                    if name == fn_name { Some(*def_id) } else { None }
                } else {
                    None
                }
            })
            .unwrap_or_else(|| panic!("function `{}` not found", fn_name));

        let raise_types = result.fn_raise_types.get(&def_id);
        let mut actual: Vec<String> = raise_types
            .map(|s| s.iter().cloned().collect())
            .unwrap_or_default();
        actual.sort();
        let mut exp: Vec<String> = expected.iter().map(|s| s.to_string()).collect();
        exp.sort();
        assert_eq!(
            actual, exp,
            "raise types for `{}`: expected {:?}, got {:?}",
            fn_name, exp, actual
        );
    }

    #[test]
    fn transitive_raise_types_propagated() {
        let src = "fn a() { raise \"s\" }
                    fn b() { raise 1 }
                    fn c() { a(); b() }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_raise_types(&r, src, "a", &["String"]);
        assert_fn_raise_types(&r, src, "b", &["i32"]);
        assert_fn_raise_types(&r, src, "c", &["String", "i32"]);
    }

    #[test]
    fn transitive_raise_types_single_ok() {
        let src = "fn a() { raise \"s\" }
                    fn b() { a() }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_raise_types(&r, src, "b", &["String"]);
    }

    #[test]
    fn try_suppresses_transitive_raise_types() {
        let src = "fn a() { raise \"s\" }
                    fn b() { try a() }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_raise_types(&r, src, "b", &[]);
    }

    #[test]
    fn raise_types_not_propagated_for_non_throws() {
        let src = "fn a() { }
                    fn b() { a() }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_raise_types(&r, src, "b", &[]);
    }

    #[test]
    fn mutual_recursion_raise_types() {
        let src = "fn a() throws { raise \"s\"; b() }
                    fn b() throws { raise 1; a() }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_raise_types(&r, src, "a", &["String", "i32"]);
        assert_fn_raise_types(&r, src, "b", &["String", "i32"]);
    }

    #[test]
    fn diamond_raise_types() {
        let src = "fn d() { raise \"s\" }
                    fn b() { d() }
                    fn c() { raise 1 }
                    fn a() { b(); c() }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_raise_types(&r, src, "a", &["String", "i32"]);
    }

    #[test]
    fn propagate_in_result_fn_no_throws() {
        // `?` in a Result-returning fn should NOT infer throws
        let src = "fn f() -> Result<i32, String> {
                        let r: Result<i32, String> = Ok(1);
                        Ok(r?)
                    }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_has_effect(&r, src, "f", |e| !e.throws);
    }

    // ── Throw source tracking ─────────────────────────────────────────────

    fn find_def_id_by_name(source: &str, fn_name: &str) -> DefId {
        let parse_result = crate::parser::parse(source);
        let resolved = crate::resolve::resolve(&parse_result.module);
        resolved
            .definitions
            .values()
            .find_map(|d| {
                if let Definition::Fn { def_id, name, .. } = d {
                    if name == fn_name { Some(*def_id) } else { None }
                } else {
                    None
                }
            })
            .unwrap_or_else(|| panic!("function `{}` not found", fn_name))
    }

    #[test]
    fn throw_source_from_callee() {
        let src = "fn throwy() throws { }
                    fn caller() { throwy() }";
        let r = check_str(src);
        let def_id = find_def_id_by_name(src, "caller");
        let source = r.fn_throw_sources.get(&def_id);
        assert!(source.is_some(), "expected throw source for `caller`");
        let (_, msg) = source.unwrap();
        assert!(msg.contains("throwy"), "expected message to mention `throwy`, got: {}", msg);
    }

    #[test]
    fn throw_source_from_raise() {
        let src = "fn fail() { raise 42 }";
        let r = check_str(src);
        let def_id = find_def_id_by_name(src, "fail");
        let source = r.fn_throw_sources.get(&def_id);
        assert!(source.is_some(), "expected throw source for `fail`");
        let (_, msg) = source.unwrap();
        assert!(msg.contains("raise"), "expected message to mention raise, got: {}", msg);
    }

    #[test]
    fn try_suppresses_throw_source_for_callee() {
        // When a throwing call is wrapped in try, no throw source for the enclosing fn
        let src = "fn throwy() throws { }
                    fn caller() { try throwy() }";
        let r = check_str(src);
        let def_id = find_def_id_by_name(src, "caller");
        assert!(
            r.fn_throw_sources.get(&def_id).is_none(),
            "expected no throw source for `caller` when call is wrapped in try"
        );
    }

    #[test]
    fn option_throw_infers_throws() {
        let src = "fn f() { let o: Option<i32> = Some(1); o.throw() }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_has_effect(&r, src, "f", |e| e.throws);
    }

    #[test]
    fn option_throw_raise_type_is_string() {
        let src = "fn f() { let o: Option<i32> = Some(1); o.throw() }";
        let r = check_str(src);
        let def_id = find_def_id_by_name(src, "f");
        let raise_types = r.fn_raise_types.get(&def_id).unwrap();
        assert!(raise_types.contains("String"), "expected String raise type, got: {:?}", raise_types);
    }

    #[test]
    fn option_throw_in_try_suppressed() {
        let src = "fn f() { let o: Option<i32> = Some(1); try { o.throw() } }";
        let r = check_str(src);
        assert_no_errors(&r);
        assert_fn_has_effect(&r, src, "f", |e| !e.throws);
    }
}
