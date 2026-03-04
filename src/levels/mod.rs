use crate::common::Span;
use crate::driver::ModuleTree;
use crate::effects::EffectCheckResult;
use crate::parser::ast::*;
use crate::resolve::{DefId, ResolveResult};
use crate::types::{TypeCheckResult, TypeId};

// ── Diagnostics ─────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub struct LevelDiagnostic {
    pub span: Span,
    pub kind: LevelDiagnosticKind,
    /// Optional secondary span pointing to the source of the issue (e.g., the throwing call).
    pub related: Option<(Span, String)>,
}

#[derive(Debug, Clone)]
pub enum LevelDiagnosticKind {
    // L1+: annotation requirements
    MissingParamType { fn_name: String, param_name: String },
    MissingReturnType { fn_name: String },
    MissingThrowsDecl { fn_name: String },
    MissingBlockingDecl { fn_name: String },
    MissingAsyncDecl { fn_name: String },
    // L2: throws forbidden
    ThrowsForbidden { fn_name: String },
    ThrowsInferredForbidden { fn_name: String },
    RaiseForbidden,
    // L2: infer type `_` forbidden
    InferTypeForbidden,
    // L2: structural types forbidden
    TupleTypeForbidden,
    FunctionTypeForbidden,
    TupleLiteralForbidden,
}

pub struct LevelCheckResult {
    pub diagnostics: Vec<LevelDiagnostic>,
}

impl LevelCheckResult {
    pub fn has_errors(&self) -> bool {
        !self.diagnostics.is_empty()
    }
}

pub fn display_diagnostic(diag: &LevelDiagnostic) -> String {
    match &diag.kind {
        LevelDiagnosticKind::MissingParamType { fn_name, param_name } => {
            format!(
                "function `{}` requires a type annotation for parameter `{}`",
                fn_name, param_name
            )
        }
        LevelDiagnosticKind::MissingReturnType { fn_name } => {
            format!(
                "function `{}` requires a return type annotation",
                fn_name
            )
        }
        LevelDiagnosticKind::MissingThrowsDecl { fn_name } => {
            format!(
                "function `{}` has inferred `throws` but does not declare it; add `throws` or wrap throwing calls in `try {{ }}`",
                fn_name
            )
        }
        LevelDiagnosticKind::MissingBlockingDecl { fn_name } => {
            format!(
                "function `{}` has inferred `blocking` but does not declare it",
                fn_name
            )
        }
        LevelDiagnosticKind::MissingAsyncDecl { fn_name } => {
            format!(
                "function `{}` has inferred `async` but does not declare it",
                fn_name
            )
        }
        LevelDiagnosticKind::ThrowsForbidden { fn_name } => {
            format!(
                "`throws` is forbidden at L2; function `{}` must use `Result` instead",
                fn_name
            )
        }
        LevelDiagnosticKind::ThrowsInferredForbidden { fn_name } => {
            format!(
                "function `{}` calls a throwing function without `try`; wrap the call in `try {{ }}` to handle errors as `Result`",
                fn_name
            )
        }
        LevelDiagnosticKind::RaiseForbidden => {
            "`raise` is forbidden at L2; use `Err(...)` to return errors".to_string()
        }
        LevelDiagnosticKind::InferTypeForbidden => {
            "inferred type `_` is forbidden at L2; write the type explicitly".to_string()
        }
        LevelDiagnosticKind::TupleTypeForbidden => {
            "tuple types are structural and forbidden at L2; use a named struct instead".to_string()
        }
        LevelDiagnosticKind::FunctionTypeForbidden => {
            "function types are structural and forbidden at L2".to_string()
        }
        LevelDiagnosticKind::TupleLiteralForbidden => {
            "tuple literals are forbidden at L2; use a named struct instead".to_string()
        }
    }
}

// ── Level checker ───────────────────────────────────────────────────────────

struct LevelChecker<'a> {
    tree: &'a ModuleTree,
    resolved: &'a ResolveResult,
    typed: &'a TypeCheckResult,
    effects: &'a EffectCheckResult,
    diagnostics: Vec<LevelDiagnostic>,
}

impl<'a> LevelChecker<'a> {
    fn new(
        tree: &'a ModuleTree,
        resolved: &'a ResolveResult,
        typed: &'a TypeCheckResult,
        effects: &'a EffectCheckResult,
    ) -> Self {
        Self {
            tree,
            resolved,
            typed,
            effects,
            diagnostics: Vec::new(),
        }
    }

    fn check_all(&mut self) {
        for node in &self.tree.nodes {
            let level = node.ast.level.as_ref().map(|l| l.node);
            if !matches!(level, Some(Level::L1) | Some(Level::L2)) {
                continue;
            }
            let level = level.unwrap(); // safe: we just checked L1|L2
            self.check_module(&node.ast, level);
        }
    }

    fn check_module(&mut self, module: &Module, level: Level) {
        for item in &module.items {
            match &item.node {
                Item::Fn(fn_def) => self.check_fn(fn_def, level),
                Item::Impl(impl_block) => {
                    for method in &impl_block.methods {
                        self.check_fn(&method.node, level);
                    }
                    if level == Level::L2 {
                        self.check_type_expr(&impl_block.self_ty);
                    }
                }
                Item::Trait(trait_def) => {
                    for method in &trait_def.methods {
                        self.check_trait_method(&method.node, trait_def, level);
                    }
                }
                Item::Struct(struct_def) if level == Level::L2 => {
                    self.check_struct_fields(struct_def);
                }
                Item::Enum(enum_def) if level == Level::L2 => {
                    self.check_enum_fields(enum_def);
                }
                _ => {}
            }
        }
    }

    // ── Function annotation checking ────────────────────────────────────

    fn check_fn(&mut self, fn_def: &FnDef, level: Level) {
        if level == Level::L1 && !fn_def.is_public {
            return;
        }

        let fn_name = &fn_def.name.name;

        if level == Level::L2 && fn_def.effects.throws.is_some() {
            self.diagnostics.push(LevelDiagnostic {
                span: fn_def.name.span,
                kind: LevelDiagnosticKind::ThrowsForbidden {
                    fn_name: fn_name.clone(),
                },
                related: None,
            });
        }

        for param in &fn_def.params {
            if param.node.ty.is_none() {
                let param_name = self.pattern_name(&param.node.pattern.node);
                self.diagnostics.push(LevelDiagnostic {
                    span: param.span,
                    kind: LevelDiagnosticKind::MissingParamType {
                        fn_name: fn_name.clone(),
                        param_name,
                    },
                    related: None,
                });
            }
            if level == Level::L2 {
                if let Some(ty) = &param.node.ty {
                    self.check_type_expr(ty);
                }
            }
        }

        // Check return type annotation (fns with body must have return type,
        // unless the function returns unit — omitting `-> ()` is always fine)
        if fn_def.body.is_some() && fn_def.return_ty.is_none() {
            let is_unit = self.find_def_id(fn_def)
                .and_then(|did| self.typed.fn_sigs.get(&did))
                .map(|sig| sig.ret == TypeId::UNIT)
                .unwrap_or(false);
            if !is_unit {
                self.diagnostics.push(LevelDiagnostic {
                    span: fn_def.name.span,
                    kind: LevelDiagnosticKind::MissingReturnType {
                        fn_name: fn_name.clone(),
                    },
                    related: None,
                });
            }
        }

        if level == Level::L2 {
            if let Some(ret_ty) = &fn_def.return_ty {
                self.check_type_expr(ret_ty);
            }
        }

        if let Some(def_id) = self.find_def_id(fn_def) {
            if let Some(inferred) = self.effects.fn_effects.get(&def_id) {
                if inferred.throws && fn_def.effects.throws.is_none() {
                    let related = self.effects.fn_throw_sources.get(&def_id).cloned();
                    if level == Level::L2 {
                        self.diagnostics.push(LevelDiagnostic {
                            span: fn_def.name.span,
                            kind: LevelDiagnosticKind::ThrowsInferredForbidden {
                                fn_name: fn_name.clone(),
                            },
                            related,
                        });
                    } else {
                        self.diagnostics.push(LevelDiagnostic {
                            span: fn_def.name.span,
                            kind: LevelDiagnosticKind::MissingThrowsDecl {
                                fn_name: fn_name.clone(),
                            },
                            related,
                        });
                    }
                }
                if inferred.blocking && fn_def.effects.blocking.is_none() {
                    self.diagnostics.push(LevelDiagnostic {
                        span: fn_def.name.span,
                        kind: LevelDiagnosticKind::MissingBlockingDecl {
                            fn_name: fn_name.clone(),
                        },
                        related: None,
                    });
                }
                if inferred.is_async && fn_def.effects.is_async.is_none() {
                    self.diagnostics.push(LevelDiagnostic {
                        span: fn_def.name.span,
                        kind: LevelDiagnosticKind::MissingAsyncDecl {
                            fn_name: fn_name.clone(),
                        },
                        related: None,
                    });
                }
            }
        }

        if level == Level::L2 {
            if let Some(body) = &fn_def.body {
                self.walk_body(body);
            }
        }
    }

    fn check_trait_method(&mut self, fn_def: &FnDef, trait_def: &TraitDef, level: Level) {
        if level == Level::L1 && !trait_def.is_public {
            return;
        }

        let fn_name = &fn_def.name.name;

        if level == Level::L2 && fn_def.effects.throws.is_some() {
            self.diagnostics.push(LevelDiagnostic {
                span: fn_def.name.span,
                kind: LevelDiagnosticKind::ThrowsForbidden {
                    fn_name: fn_name.clone(),
                },
                related: None,
            });
        }

        for param in &fn_def.params {
            if param.node.ty.is_none() {
                let param_name = self.pattern_name(&param.node.pattern.node);
                self.diagnostics.push(LevelDiagnostic {
                    span: param.span,
                    kind: LevelDiagnosticKind::MissingParamType {
                        fn_name: fn_name.clone(),
                        param_name,
                    },
                    related: None,
                });
            }
            if level == Level::L2 {
                if let Some(ty) = &param.node.ty {
                    self.check_type_expr(ty);
                }
            }
        }

        // Trait methods: require return type unless the method returns unit.
        // Bodyless trait methods with no return type → returns (), always fine.
        // Trait methods with a body → check inferred type.
        if fn_def.return_ty.is_none() {
            let is_unit = if fn_def.body.is_some() {
                self.find_def_id(fn_def)
                    .and_then(|did| self.typed.fn_sigs.get(&did))
                    .map(|sig| sig.ret == TypeId::UNIT)
                    .unwrap_or(false)
            } else {
                true // no body, no return type → ()
            };
            if !is_unit {
                self.diagnostics.push(LevelDiagnostic {
                    span: fn_def.name.span,
                    kind: LevelDiagnosticKind::MissingReturnType {
                        fn_name: fn_name.clone(),
                    },
                    related: None,
                });
            }
        }

        if level == Level::L2 {
            if let Some(ret_ty) = &fn_def.return_ty {
                self.check_type_expr(ret_ty);
            }
        }
    }

    // ── L2 body walk (raise, binding types, structural types) ───────────

    fn walk_body(&mut self, expr: &Spanned<Expr>) {
        match &expr.node {
            Expr::Block(block) => {
                for stmt in &block.stmts {
                    self.walk_stmt(stmt);
                }
                if let Some(tail) = &block.tail_expr {
                    self.walk_body(tail);
                }
            }

            Expr::Raise(_) => {
                self.diagnostics.push(LevelDiagnostic {
                    span: expr.span,
                    kind: LevelDiagnosticKind::RaiseForbidden,
                    related: None,
                });
            }

            Expr::Tuple(_) => {
                self.diagnostics.push(LevelDiagnostic {
                    span: expr.span,
                    kind: LevelDiagnosticKind::TupleLiteralForbidden,
                    related: None,
                });
            }

            Expr::If { condition, then_branch, else_branch } => {
                self.walk_body(condition);
                self.walk_body(then_branch);
                if let Some(el) = else_branch {
                    self.walk_body(el);
                }
            }

            Expr::Match { scrutinee, arms } => {
                self.walk_body(scrutinee);
                for arm in arms {
                    if let Some(guard) = &arm.guard {
                        self.walk_body(guard);
                    }
                    self.walk_body(&arm.body);
                }
            }

            Expr::Loop { body } => self.walk_body(body),

            Expr::While { condition, body } => {
                self.walk_body(condition);
                self.walk_body(body);
            }

            Expr::For { iterable, body, .. } => {
                self.walk_body(iterable);
                self.walk_body(body);
            }

            Expr::Call { callee, args } => {
                self.walk_body(callee);
                for arg in args {
                    self.walk_body(arg);
                }
            }

            Expr::MethodCall { receiver, args, .. } => {
                self.walk_body(receiver);
                for arg in args {
                    self.walk_body(arg);
                }
            }

            Expr::Binary { left, right, .. } => {
                self.walk_body(left);
                self.walk_body(right);
            }

            Expr::Unary { operand, .. } => self.walk_body(operand),

            Expr::Field { object, .. } => self.walk_body(object),

            Expr::Index { object, index } => {
                self.walk_body(object);
                self.walk_body(index);
            }

            Expr::Return(val) | Expr::Break(val) => {
                if let Some(v) = val {
                    self.walk_body(v);
                }
            }

            Expr::Propagate(inner) | Expr::Try(inner) |
            Expr::Await(inner) | Expr::AwaitBlocking(inner) => {
                self.walk_body(inner);
            }

            Expr::Closure { params, return_ty, body } => {
                for param in params {
                    if param.node.ty.is_none() {
                        let param_name = self.pattern_name(&param.node.pattern.node);
                        self.diagnostics.push(LevelDiagnostic {
                            span: param.span,
                            kind: LevelDiagnosticKind::MissingParamType {
                                fn_name: "<closure>".to_string(),
                                param_name,
                            },
                            related: None,
                        });
                    }
                    if let Some(ty) = &param.node.ty {
                        self.check_type_expr(ty);
                    }
                }
                if let Some(ret_ty) = return_ty {
                    self.check_type_expr(ret_ty);
                }
                self.walk_body(body);
            }

            Expr::StructLiteral { fields, rest, .. } => {
                for field in fields {
                    self.walk_body(&field.value);
                }
                if let Some(r) = rest {
                    self.walk_body(r);
                }
            }

            Expr::Cast { expr, ty } => {
                self.walk_body(expr);
                self.check_type_expr(ty);
            }

            Expr::Interpolation(parts) => {
                for part in parts {
                    self.walk_body(part);
                }
            }

            Expr::Range { start, end } => {
                self.walk_body(start);
                self.walk_body(end);
            }

            Expr::Literal(_) | Expr::Path(_) | Expr::Continue | Expr::Error => {}
        }
    }

    fn walk_stmt(&mut self, stmt: &Spanned<Stmt>) {
        match &stmt.node {
            Stmt::Let(binding) => {
                if let Some(ty) = &binding.ty {
                    self.check_type_expr(ty);
                }
                self.walk_body(&binding.value);
            }
            Stmt::Var(binding) => {
                if let Some(ty) = &binding.ty {
                    self.check_type_expr(ty);
                }
                if let Some(val) = &binding.value {
                    self.walk_body(val);
                }
            }
            Stmt::Assign(a) => {
                self.walk_body(&a.target);
                self.walk_body(&a.value);
            }
            Stmt::AssignOp(a) => {
                self.walk_body(&a.target);
                self.walk_body(&a.value);
            }
            Stmt::Expr(e) => self.walk_body(e),
            Stmt::Error => {}
        }
    }

    // ── L2 structural type checking ─────────────────────────────────────

    fn check_type_expr(&mut self, ty: &Spanned<TypeExpr>) {
        match &ty.node {
            TypeExpr::Tuple(_) => {
                self.diagnostics.push(LevelDiagnostic {
                    span: ty.span,
                    kind: LevelDiagnosticKind::TupleTypeForbidden,
                    related: None,
                });
            }
            TypeExpr::Function { .. } => {
                self.diagnostics.push(LevelDiagnostic {
                    span: ty.span,
                    kind: LevelDiagnosticKind::FunctionTypeForbidden,
                    related: None,
                });
            }
            TypeExpr::Infer => {
                self.diagnostics.push(LevelDiagnostic {
                    span: ty.span,
                    kind: LevelDiagnosticKind::InferTypeForbidden,
                    related: None,
                });
            }
            // Recurse into type arguments of named types (e.g., Vec<(i32, i32)>)
            TypeExpr::Named { type_args, .. } => {
                for arg in type_args {
                    self.check_type_expr(arg);
                }
            }
            TypeExpr::Ref(inner) | TypeExpr::RefMut(inner) => {
                self.check_type_expr(inner);
            }
            TypeExpr::Unit | TypeExpr::Error => {}
        }
    }

    // ── L2 struct/enum field checks ─────────────────────────────────────

    fn check_struct_fields(&mut self, struct_def: &StructDef) {
        match &struct_def.fields {
            StructFields::Named(fields) => {
                for field in fields {
                    self.check_type_expr(&field.ty);
                }
            }
            StructFields::Positional(types) => {
                for (_, ty) in types {
                    self.check_type_expr(ty);
                }
            }
            StructFields::Unit => {}
        }
    }

    fn check_enum_fields(&mut self, enum_def: &EnumDef) {
        for variant in &enum_def.variants {
            match &variant.node.fields {
                StructFields::Named(fields) => {
                    for field in fields {
                        self.check_type_expr(&field.ty);
                    }
                }
                StructFields::Positional(types) => {
                    for (_, ty) in types {
                        self.check_type_expr(ty);
                    }
                }
                StructFields::Unit => {}
            }
        }
    }

    // ── Helpers ─────────────────────────────────────────────────────────

    fn find_def_id(&self, fn_def: &FnDef) -> Option<DefId> {
        self.resolved
            .find_fn_def_id(&fn_def.name.name, fn_def.name.span)
    }

    fn pattern_name(&self, pattern: &Pattern) -> String {
        match pattern {
            Pattern::Binding { name, .. } => name.name.clone(),
            _ => "<pattern>".to_string(),
        }
    }
}

// ── Public API ──────────────────────────────────────────────────────────────

pub fn check_levels(
    tree: &ModuleTree,
    resolved: &ResolveResult,
    typed: &TypeCheckResult,
    effects: &EffectCheckResult,
) -> LevelCheckResult {
    let mut checker = LevelChecker::new(tree, resolved, typed, effects);
    checker.check_all();
    LevelCheckResult {
        diagnostics: checker.diagnostics,
    }
}

// ── Tests ───────────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::path::PathBuf;

    fn setup_temp_dir(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("alloy_level_test_{}", name));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    /// Run full pipeline through level checking for a temp dir project.
    fn check_levels_for_dir(dir: &PathBuf) -> LevelCheckResult {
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
        let effect_result =
            crate::effects::check_effects(&module, &resolved, &type_result);
        assert!(
            !effect_result.has_errors(),
            "effect errors: {:?}",
            effect_result.diagnostics
        );
        check_levels(&tree, &resolved, &type_result, &effect_result)
    }

    fn assert_no_errors(result: &LevelCheckResult) {
        assert!(
            result.diagnostics.is_empty(),
            "expected no errors, got: {:?}",
            result.diagnostics
        );
    }

    fn assert_has_error(result: &LevelCheckResult, expected: &str) {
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

    // ── L0 backward compatibility ──────────────────────────────────────────

    #[test]
    fn l0_no_annotations_required() {
        let dir = setup_temp_dir("l0_compat");
        fs::write(
            dir.join("main.aly"),
            "pub fn add(x, y) { x }\nfn main() {}",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_no_errors(&result);
        let _ = fs::remove_dir_all(&dir);
    }

    // ── Param type annotations ─────────────────────────────────────────────

    #[test]
    fn l1_pub_fn_missing_param_type() {
        let dir = setup_temp_dir("l1_missing_param");
        fs::write(
            dir.join("main.aly"),
            "level L1;\npub fn add(x, y: i32) -> i32 { y }\nfn main() {}",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_has_error(&result, "MissingParamType");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn l1_private_fn_no_param_type_ok() {
        let dir = setup_temp_dir("l1_private_ok");
        fs::write(
            dir.join("main.aly"),
            "level L1;\nfn helper(x) { x }\nfn main() {}",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_no_errors(&result);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn l1_pub_fn_all_annotations_ok() {
        let dir = setup_temp_dir("l1_annotated_ok");
        fs::write(
            dir.join("main.aly"),
            "level L1;\npub fn add(x: i32, y: i32) -> i32 { x + y }\nfn main() {}",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_no_errors(&result);
        let _ = fs::remove_dir_all(&dir);
    }

    // ── Return type annotations ────────────────────────────────────────────

    #[test]
    fn l1_pub_fn_missing_return_type() {
        let dir = setup_temp_dir("l1_missing_return");
        fs::write(
            dir.join("main.aly"),
            "level L1;\npub fn add(x: i32, y: i32) { x + y }\nfn main() {}",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_has_error(&result, "MissingReturnType");
        let _ = fs::remove_dir_all(&dir);
    }

    // ── Effect declarations ────────────────────────────────────────────────

    #[test]
    fn l1_pub_fn_inferred_throws_not_declared() {
        let dir = setup_temp_dir("l1_throws_missing");
        fs::write(
            dir.join("main.aly"),
            "level L1;\npub fn fail(x: i32) -> i32 { raise 42 }\nfn main() {}",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_has_error(&result, "MissingThrowsDecl");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn l1_pub_fn_declared_throws_ok() {
        let dir = setup_temp_dir("l1_throws_declared");
        fs::write(
            dir.join("main.aly"),
            "level L1;\npub fn fail(x: i32) -> i32 throws { raise 42 }\nfn main() {}",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_no_errors(&result);
        let _ = fs::remove_dir_all(&dir);
    }

    // ── Impl methods ───────────────────────────────────────────────────────

    #[test]
    fn l1_impl_pub_method_missing_annotation() {
        let dir = setup_temp_dir("l1_impl_method");
        fs::write(
            dir.join("main.aly"),
            "level L1;\nstruct Foo { x: i32 }\nimpl Foo {\n    pub fn get(self) { self.x }\n}\nfn main() {}",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_has_error(&result, "MissingReturnType");
        let _ = fs::remove_dir_all(&dir);
    }

    // ── Cross-level interop ────────────────────────────────────────────────

    #[test]
    fn l1_importing_from_l0_ok() {
        let dir = setup_temp_dir("l1_import_l0");
        fs::write(
            dir.join("main.aly"),
            "level L1;\nuse math::add;\npub fn main() -> i32 { add(1, 2) }",
        )
        .unwrap();
        fs::write(
            dir.join("math.aly"),
            "fn add(x: i32, y: i32) -> i32 { x + y }",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_no_errors(&result);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn l0_importing_from_l1_pub_ok() {
        let dir = setup_temp_dir("l0_import_l1");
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
        let result = check_levels_for_dir(&dir);
        assert_no_errors(&result);
        let _ = fs::remove_dir_all(&dir);
    }

    // ── L2: throws forbidden ──────────────────────────────────────────────

    #[test]
    fn l2_throws_fn_forbidden() {
        let dir = setup_temp_dir("l2_throws_forbidden");
        fs::write(
            dir.join("main.aly"),
            "level L2;\nfn fail(x: i32) -> i32 throws { raise 42 }\nfn main() -> i32 { 0 }",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_has_error(&result, "ThrowsForbidden");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn l2_raise_in_body_forbidden() {
        let dir = setup_temp_dir("l2_raise_forbidden");
        fs::write(
            dir.join("main.aly"),
            "level L2;\nfn fail(x: i32) -> i32 { raise 42 }\nfn main() -> i32 { 0 }",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_has_error(&result, "RaiseForbidden");
        let _ = fs::remove_dir_all(&dir);
    }

    // ── L2: all annotations required (not just public) ────────────────────

    #[test]
    fn l2_private_fn_missing_param_type() {
        let dir = setup_temp_dir("l2_private_param");
        fs::write(
            dir.join("main.aly"),
            "level L2;\nfn helper(x) -> i32 { x }\nfn main() -> i32 { helper(1) }",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_has_error(&result, "MissingParamType");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn l2_private_fn_missing_return_type() {
        let dir = setup_temp_dir("l2_private_return");
        fs::write(
            dir.join("main.aly"),
            "level L2;\nfn helper(x: i32) { x }\nfn main() -> i32 { 0 }",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_has_error(&result, "MissingReturnType");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn l1_private_fn_missing_types_still_ok() {
        // Regression: L1 should NOT check private fns
        let dir = setup_temp_dir("l1_private_regression");
        fs::write(
            dir.join("main.aly"),
            "level L1;\nfn helper(x) { x }\nfn main() {}",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_no_errors(&result);
        let _ = fs::remove_dir_all(&dir);
    }

    // ── L2: local type annotations inferred (not required) ─────────────────

    #[test]
    fn l2_let_without_type_ok() {
        let dir = setup_temp_dir("l2_let_no_type");
        fs::write(
            dir.join("main.aly"),
            "level L2;\nfn main() -> i32 { let x = 5; x }",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_no_errors(&result);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn l2_let_with_type_ok() {
        let dir = setup_temp_dir("l2_let_typed");
        fs::write(
            dir.join("main.aly"),
            "level L2;\nfn main() -> i32 { let x: i32 = 5; x }",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_no_errors(&result);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn l2_var_without_type_ok() {
        let dir = setup_temp_dir("l2_var_no_type");
        fs::write(
            dir.join("main.aly"),
            "level L2;\nfn main() -> i32 { var x = 5; x = 10; x }",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_no_errors(&result);
        let _ = fs::remove_dir_all(&dir);
    }

    // ── L2: structural types forbidden ────────────────────────────────────

    #[test]
    fn l2_tuple_type_in_param_forbidden() {
        let dir = setup_temp_dir("l2_tuple_type_param");
        fs::write(
            dir.join("main.aly"),
            "level L2;\nfn foo(x: (i32, i32)) -> i32 { 0 }\nfn main() -> i32 { 0 }",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_has_error(&result, "TupleTypeForbidden");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn l2_tuple_literal_in_body_forbidden() {
        let dir = setup_temp_dir("l2_tuple_literal");
        fs::write(
            dir.join("main.aly"),
            "level L2;\nfn main() -> i32 { let _x: i32 = 1; (1, 2); 0 }",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_has_error(&result, "TupleLiteralForbidden");
        let _ = fs::remove_dir_all(&dir);
    }

    // Note: fn(i32) -> i32 type syntax is not yet parseable in Alloy
    // (fn is only a keyword for definitions). The FunctionTypeForbidden check
    // exists for when function type syntax is added. For now, closures are the
    // only function-typed values and they're exempt from the structural ban.

    #[test]
    fn l2_structural_type_in_struct_field_forbidden() {
        let dir = setup_temp_dir("l2_struct_field_tuple");
        fs::write(
            dir.join("main.aly"),
            "level L2;\nstruct Foo { pair: (i32, i32) }\nfn main() -> i32 { 0 }",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_has_error(&result, "TupleTypeForbidden");
        let _ = fs::remove_dir_all(&dir);
    }

    // ── L2: trait method annotations ──────────────────────────────────────

    #[test]
    fn l2_pub_trait_method_unit_return_ok() {
        // Bodyless trait method with no return type → returns (), allowed
        let dir = setup_temp_dir("l2_trait_method");
        fs::write(
            dir.join("main.aly"),
            "level L2;\npub trait Greet {\n    fn greet(self);\n}\nfn main() -> i32 { 0 }",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_no_errors(&result);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn l1_pub_trait_method_unit_return_ok() {
        // Bodyless trait method with no return type → returns (), allowed
        let dir = setup_temp_dir("l1_trait_method");
        fs::write(
            dir.join("main.aly"),
            "level L1;\npub trait Greet {\n    fn greet(self);\n}\nfn main() {}",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_no_errors(&result);
        let _ = fs::remove_dir_all(&dir);
    }

    // ── L2: fully annotated module compiles ───────────────────────────────

    #[test]
    fn l2_fully_annotated_module_ok() {
        let dir = setup_temp_dir("l2_full_ok");
        fs::write(
            dir.join("main.aly"),
            r#"level L2;

struct Point { x: i32, y: i32 }

fn add(a: i32, b: i32) -> i32 { a + b }

fn make_point(x: i32, y: i32) -> Point {
    Point { x: x, y: y }
}

fn main() -> i32 {
    let p: Point = make_point(1, 2);
    let result: i32 = add(p.x, p.y);
    result
}"#,
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_no_errors(&result);
        let _ = fs::remove_dir_all(&dir);
    }

    // ── L2: closure param annotations required ────────────────────────────

    #[test]
    fn l2_closure_missing_param_type() {
        let dir = setup_temp_dir("l2_closure_param");
        fs::write(
            dir.join("main.aly"),
            "level L2;\nfn main() -> i32 { let f: i32 = (|x| x)(1); f }",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_has_error(&result, "MissingParamType");
        let _ = fs::remove_dir_all(&dir);
    }

    // ── L1: throws without declaration ─────────────────────────────────────

    #[test]
    fn l1_pub_fn_calls_throws_without_decl_or_try() {
        // L1 public fn calls throws fn without declaring throws or using try → error
        let dir = setup_temp_dir("l1_throws_no_decl");
        fs::write(
            dir.join("main.aly"),
            "level L1;\n\
             fn thrower(x: i32) -> i32 throws { raise x }\n\
             pub fn caller(x: i32) -> i32 { thrower(x) }\n\
             fn main() -> i32 { 0 }",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_has_error(&result, "MissingThrowsDecl");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn l1_pub_fn_calls_throws_with_try_ok() {
        // L1 public fn wraps throws call in try → no error
        let dir = setup_temp_dir("l1_throws_try_ok");
        fs::write(
            dir.join("main.aly"),
            "level L1;\n\
             fn thrower(x: i32) -> i32 throws { raise x }\n\
             pub fn caller(x: i32) -> Result<i32, i32> {\n\
                 try { thrower(x) }\n\
             }\n\
             fn main() -> i32 { 0 }",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_no_errors(&result);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn l1_pub_fn_declares_throws_ok() {
        // L1 public fn declares throws → no error
        let dir = setup_temp_dir("l1_throws_decl_ok");
        fs::write(
            dir.join("main.aly"),
            "level L1;\n\
             fn thrower(x: i32) -> i32 throws { raise x }\n\
             pub fn caller(x: i32) -> i32 throws { thrower(x) }\n\
             fn main() -> i32 { 0 }",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_no_errors(&result);
        let _ = fs::remove_dir_all(&dir);
    }

    // ── L2: inferred throws forbidden ──────────────────────────────────────

    #[test]
    fn l2_fn_calls_throws_without_try() {
        // L2 fn calls throws fn without try → ThrowsInferredForbidden
        let dir = setup_temp_dir("l2_inferred_throws");
        fs::write(
            dir.join("main.aly"),
            "level L2;\n\
             fn thrower(x: i32) -> i32 throws { raise x }\n\
             fn caller(x: i32) -> i32 { thrower(x) }\n\
             fn main() -> i32 { 0 }",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_has_error(&result, "ThrowsInferredForbidden");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn l2_fn_calls_throws_with_try_ok() {
        // L2 fn wraps throws call in try → no throws-related error
        let dir = setup_temp_dir("l2_throws_try_ok");
        fs::write(
            dir.join("main.aly"),
            "level L2;\n\
             fn thrower(x: i32) -> i32 throws { raise x }\n\
             fn caller(x: i32) -> Result<i32, i32> {\n\
                 try { thrower(x) }\n\
             }\n\
             fn main() -> i32 { 0 }",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        // Should NOT have ThrowsInferredForbidden (try suppresses throws)
        // May still have ThrowsForbidden for thrower — that's the declared throws fn
        // Let's check no ThrowsInferred specifically
        let has_inferred = result.diagnostics.iter().any(|d| {
            matches!(d.kind, LevelDiagnosticKind::ThrowsInferredForbidden { .. })
        });
        assert!(!has_inferred, "unexpected ThrowsInferredForbidden: {:?}", result.diagnostics);
        let _ = fs::remove_dir_all(&dir);
    }

    // ── Omitting -> () on unit-returning fns ────────────────────────────────

    #[test]
    fn l2_fn_returning_unit_no_annotation_ok() {
        let dir = setup_temp_dir("l2_unit_no_ret");
        fs::write(
            dir.join("main.aly"),
            "level L2;\nfn f() { }\nfn main() -> i32 { f(); 0 }",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_no_errors(&result);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn l1_pub_fn_returning_unit_no_annotation_ok() {
        let dir = setup_temp_dir("l1_pub_unit_no_ret");
        fs::write(
            dir.join("main.aly"),
            "level L1;\npub fn f() { }\nfn main() {}",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        assert_no_errors(&result);
        let _ = fs::remove_dir_all(&dir);
    }

    // ── Throw source related info ──────────────────────────────────────────

    #[test]
    fn l1_missing_throws_has_related_span() {
        let dir = setup_temp_dir("l1_throws_related");
        fs::write(
            dir.join("main.aly"),
            "level L1;\n\
             fn thrower(x: i32) -> i32 throws { raise x }\n\
             pub fn caller(x: i32) -> i32 { thrower(x) }\n\
             fn main() -> i32 { 0 }",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        let diag = result.diagnostics.iter().find(|d| {
            matches!(d.kind, LevelDiagnosticKind::MissingThrowsDecl { .. })
        });
        assert!(diag.is_some(), "expected MissingThrowsDecl diagnostic");
        let diag = diag.unwrap();
        assert!(
            diag.related.is_some(),
            "expected related span on MissingThrowsDecl, got None"
        );
        let (_, msg) = diag.related.as_ref().unwrap();
        assert!(
            msg.contains("thrower"),
            "expected related message to mention `thrower`, got: {}",
            msg
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn l2_throws_inferred_has_related_span() {
        let dir = setup_temp_dir("l2_throws_inferred_related");
        fs::write(
            dir.join("main.aly"),
            "level L2;\n\
             fn thrower(x: i32) -> i32 throws { raise x }\n\
             fn caller(x: i32) -> i32 { thrower(x) }\n\
             fn main() -> i32 { 0 }",
        )
        .unwrap();
        let result = check_levels_for_dir(&dir);
        let diag = result.diagnostics.iter().find(|d| {
            matches!(d.kind, LevelDiagnosticKind::ThrowsInferredForbidden { .. })
        });
        assert!(diag.is_some(), "expected ThrowsInferredForbidden diagnostic");
        let diag = diag.unwrap();
        assert!(
            diag.related.is_some(),
            "expected related span on ThrowsInferredForbidden, got None"
        );
        let _ = fs::remove_dir_all(&dir);
    }
}
