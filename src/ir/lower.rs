use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use crate::common::{FileId, NodeId, Span, Spanned};
use crate::parser::ast::{self, Block, Expr, FieldInit, Literal, Module, Pattern, Stmt};
use crate::resolve::{DefId, Definition, ResolveResult};
use crate::types::{TypeCheckResult, TypeId};

use super::*;

// ── Public API ──────────────────────────────────────────────────────────────

pub fn lower(module: &Module, resolved: &ResolveResult, typed: &TypeCheckResult) -> IrModule {
    let lowerer = Lowerer::new(resolved, typed);
    lowerer.lower_module(module)
}

// ── Lowerer ─────────────────────────────────────────────────────────────────

struct Lowerer<'a> {
    resolved: &'a ResolveResult,
    typed: &'a TypeCheckResult,
    /// Fast index: (name, file_id, span_start) → DefId for local variables.
    local_index: HashMap<(String, FileId, u32), DefId>,
    /// Closure bodies stored by index; drained into IrModule.closures at end.
    closures: RefCell<Vec<IrExpr>>,
}

impl<'a> Lowerer<'a> {
    fn new(resolved: &'a ResolveResult, typed: &'a TypeCheckResult) -> Self {
        let mut local_index = HashMap::new();
        for (_, def) in &resolved.definitions {
            if let Definition::Local {
                def_id,
                name,
                span,
                ..
            } = def
            {
                local_index.insert((name.clone(), span.file_id, span.start), *def_id);
            }
        }
        Self {
            resolved,
            typed,
            local_index,
            closures: RefCell::new(Vec::new()),
        }
    }

    fn ty_of(&self, node_id: NodeId) -> TypeId {
        self.typed.node_types.get(&node_id).copied().unwrap_or(
            // Fallback for nodes without type info (e.g. Error nodes)
            TypeId::UNIT,
        )
    }

    fn resolve_def(&self, node_id: NodeId) -> Option<DefId> {
        self.resolved.resolutions.get(&node_id).copied()
    }

    fn lookup_def(&self, def_id: DefId) -> Option<&Definition> {
        self.resolved.definitions.get(&def_id)
    }

    fn local_def_id(&self, name: &str, file_id: FileId, span_start: u32) -> Option<DefId> {
        self.local_index.get(&(name.to_string(), file_id, span_start)).copied()
    }

    /// Look up the variant name and parent enum name for a variant DefId.
    fn variant_names(&self, def_id: DefId) -> (String, String) {
        if let Some(Definition::Variant { name, parent_def_id, .. }) = self.lookup_def(def_id) {
            let enum_name = match self.lookup_def(*parent_def_id) {
                Some(Definition::Enum { name, .. }) => name.clone(),
                _ => "?".to_string(),
            };
            (name.clone(), enum_name)
        } else {
            ("?".to_string(), "?".to_string())
        }
    }

    // ── Module lowering ─────────────────────────────────────────────────

    fn lower_module(&self, module: &Module) -> IrModule {
        let mut functions = Vec::new();
        let mut structs = HashMap::new();
        let mut enums = HashMap::new();

        for item in &module.items {
            match &item.node {
                ast::Item::Fn(f) => {
                    if let Some(ir_fn) = self.lower_fn(f, None) {
                        functions.push(ir_fn);
                    }
                }
                ast::Item::Struct(s) => {
                    if let Some((def_id, ir_struct)) = self.lower_struct(s) {
                        structs.insert(def_id, ir_struct);
                    }
                }
                ast::Item::Enum(e) => {
                    if let Some((def_id, ir_enum)) = self.lower_enum(e) {
                        enums.insert(def_id, ir_enum);
                    }
                }
                ast::Item::Impl(imp) => {
                    for method in &imp.methods {
                        if let Some(ir_fn) = self.lower_fn(&method.node, None) {
                            functions.push(ir_fn);
                        }
                    }
                }
                ast::Item::Trait(_) | ast::Item::Use(_) | ast::Item::Error => {}
            }
        }

        IrModule {
            functions,
            structs,
            enums,
            closures: self.closures.borrow().clone(),
        }
    }

    // ── Item lowering ───────────────────────────────────────────────────

    fn lower_fn(
        &self,
        f: &ast::FnDef,
        _parent_def_id: Option<DefId>,
    ) -> Option<IrFunction> {
        let def_id = self.find_fn_def_id(&f.name.name, f.name.span)?;

        let params: Vec<(String, TypeId)> = f
            .params
            .iter()
            .filter_map(|p| {
                let name = self.pattern_binding_name(&p.node.pattern.node)?;
                let ty = self.ty_of(p.node.pattern.id);
                Some((name, ty))
            })
            .collect();

        let body = f.body.as_ref().map(|b| self.lower_expr(b));
        let return_ty = body.as_ref().map(|b| b.ty).unwrap_or(TypeId::UNIT);

        let self_param = f.self_param.as_ref().map(|sp| sp.node);
        let self_def_id = f.self_param.as_ref().and_then(|sp| self.resolve_def(sp.id));

        Some(IrFunction {
            name: f.name.name.clone(),
            def_id,
            span: f.name.span,
            params,
            return_ty,
            body,
            self_param,
            self_def_id,
        })
    }

    fn lower_struct(&self, s: &ast::StructDef) -> Option<(DefId, IrStructDef)> {
        let def_id = self.find_struct_def_id(&s.name.name, s.name.span)?;
        let fields = match &s.fields {
            ast::StructFields::Named(fields) => fields
                .iter()
                .map(|f| {
                    let ty = self.resolve_field_type(def_id, &f.name.name);
                    (f.name.name.clone(), ty)
                })
                .collect(),
            ast::StructFields::Positional(types) => types
                .iter()
                .enumerate()
                .map(|(i, _)| (i.to_string(), TypeId::UNIT))
                .collect(),
            ast::StructFields::Unit => Vec::new(),
        };
        Some((
            def_id,
            IrStructDef {
                name: s.name.name.clone(),
                fields,
            },
        ))
    }

    fn lower_enum(&self, e: &ast::EnumDef) -> Option<(DefId, IrEnumDef)> {
        let def_id = self.find_enum_def_id(&e.name.name, e.name.span)?;
        let variants = e
            .variants
            .iter()
            .filter_map(|v| {
                let variant_def_id = self
                    .resolved
                    .enum_variants
                    .get(&def_id)?
                    .get(&v.node.name.name)?;
                let fields = match &v.node.fields {
                    ast::StructFields::Named(fields) => fields
                        .iter()
                        .map(|f| (f.name.name.clone(), TypeId::UNIT))
                        .collect(),
                    ast::StructFields::Positional(types) => types
                        .iter()
                        .enumerate()
                        .map(|(i, _)| (i.to_string(), TypeId::UNIT))
                        .collect(),
                    ast::StructFields::Unit => Vec::new(),
                };
                Some(IrVariantDef {
                    name: v.node.name.name.clone(),
                    def_id: *variant_def_id,
                    fields,
                })
            })
            .collect();
        Some((
            def_id,
            IrEnumDef {
                name: e.name.name.clone(),
                variants,
            },
        ))
    }

    // ── Expression lowering ─────────────────────────────────────────────

    fn lower_expr(&self, expr: &Spanned<Expr>) -> IrExpr {
        let ty = self.ty_of(expr.id);
        let kind = self.lower_expr_kind(expr);
        IrExpr { kind, ty }
    }

    fn lower_expr_kind(&self, expr: &Spanned<Expr>) -> IrExprKind {
        match &expr.node {
            Expr::Literal(lit) => self.lower_literal(lit),

            Expr::Path(segments) => self.lower_path(expr.id, segments),

            Expr::Unary { op, operand } => IrExprKind::Unary {
                op: op.node,
                operand: Box::new(self.lower_expr(operand)),
            },

            Expr::Binary { left, op, right } => IrExprKind::Binary {
                left: Box::new(self.lower_expr(left)),
                op: op.node,
                right: Box::new(self.lower_expr(right)),
            },

            Expr::Call { callee, args } => self.lower_call(expr.id, callee, args),

            Expr::MethodCall {
                receiver,
                method,
                args,
                ..
            } => self.lower_method_call(expr.id, receiver, method, args),

            Expr::Field { object, field } => IrExprKind::Field {
                object: Box::new(self.lower_expr(object)),
                field: field.name.clone(),
            },

            Expr::StructLiteral { path, fields, .. } => {
                self.lower_struct_literal(expr.id, path, fields)
            }

            Expr::Tuple(elems) => {
                IrExprKind::Tuple(elems.iter().map(|e| self.lower_expr(e)).collect())
            }

            Expr::Block(block) => self.lower_block(block),

            Expr::If {
                condition,
                then_branch,
                else_branch,
            } => IrExprKind::If {
                condition: Box::new(self.lower_expr(condition)),
                then_branch: Box::new(self.lower_expr(then_branch)),
                else_branch: else_branch.as_ref().map(|e| Box::new(self.lower_expr(e))),
            },

            Expr::Match { scrutinee, arms } => IrExprKind::Match {
                scrutinee: Box::new(self.lower_expr(scrutinee)),
                arms: arms.iter().map(|a| self.lower_match_arm(a)).collect(),
            },

            Expr::Loop { body } => IrExprKind::Loop {
                body: Box::new(self.lower_expr(body)),
            },

            Expr::While { condition, body } => IrExprKind::While {
                condition: Box::new(self.lower_expr(condition)),
                body: Box::new(self.lower_expr(body)),
            },

            Expr::Return(val) => {
                IrExprKind::Return(val.as_ref().map(|v| Box::new(self.lower_expr(v))))
            }

            Expr::Break(val) => {
                IrExprKind::Break(val.as_ref().map(|v| Box::new(self.lower_expr(v))))
            }

            Expr::Continue => IrExprKind::Continue,

            Expr::Raise(inner) => IrExprKind::Raise(Box::new(self.lower_expr(inner))),

            Expr::Interpolation(parts) => IrExprKind::Interpolation {
                parts: parts.iter().map(|p| self.lower_expr(p)).collect(),
            },

            Expr::Range { start, end } => IrExprKind::Range {
                start: Box::new(self.lower_expr(start)),
                end: Box::new(self.lower_expr(end)),
            },

            Expr::Cast { expr: inner, .. } => IrExprKind::Cast {
                expr: Box::new(self.lower_expr(inner)),
                target: self.ty_of(expr.id),
            },

            Expr::Index { object, index } => IrExprKind::Index {
                object: Box::new(self.lower_expr(object)),
                index: Box::new(self.lower_expr(index)),
            },

            Expr::For {
                pattern, iterable, body,
            } => {
                let (binding_name, binding) = self.pattern_binding_info(pattern);
                IrExprKind::ForIn {
                    binding,
                    binding_name,
                    iter: Box::new(self.lower_expr(iterable)),
                    body: Box::new(self.lower_expr(body)),
                }
            }

            Expr::Closure { params, body, .. } => {
                let param_infos: Vec<(String, DefId, TypeId)> = params
                    .iter()
                    .filter_map(|p| {
                        let (name, def_id) = self.pattern_binding_info(&p.node.pattern);
                        if def_id == DefId(u32::MAX) { return None; }
                        let ty = self.ty_of(p.node.pattern.id);
                        Some((name, def_id, ty))
                    })
                    .collect();
                let param_def_ids: HashSet<DefId> =
                    param_infos.iter().map(|(_, d, _)| *d).collect();

                let captures = self.collect_captures(body, &param_def_ids, body.span);

                let ir_body = self.lower_expr(body);
                let mut closures = self.closures.borrow_mut();
                let body_index = closures.len();
                closures.push(ir_body);

                IrExprKind::Closure {
                    params: param_infos,
                    captures,
                    body_index,
                }
            }
            Expr::Try(inner) => IrExprKind::TryBlock {
                body: Box::new(self.lower_expr(inner)),
            },
            Expr::Propagate(inner) => IrExprKind::Propagate {
                operand: Box::new(self.lower_expr(inner)),
            },
            Expr::Await(_) => IrExprKind::Unit,
            Expr::AwaitBlocking(_) => IrExprKind::Unit,
            Expr::Error => IrExprKind::Unit,
        }
    }

    fn lower_literal(&self, lit: &Literal) -> IrExprKind {
        match lit {
            Literal::Int(v) => IrExprKind::IntLit(*v),
            Literal::Float(v) => IrExprKind::FloatLit(*v),
            Literal::String(s) => IrExprKind::StringLit(s.clone()),
            Literal::Bool(b) => IrExprKind::BoolLit(*b),
            Literal::Char(c) => IrExprKind::CharLit(*c),
        }
    }

    fn lower_path(&self, node_id: NodeId, segments: &[crate::common::Ident]) -> IrExprKind {
        if let Some(def_id) = self.resolve_def(node_id) {
            if let Some(def) = self.lookup_def(def_id) {
                match def {
                    Definition::Local { name, .. } => IrExprKind::LocalVar {
                        name: name.clone(),
                        def_id,
                    },
                    Definition::SelfParam { .. } => IrExprKind::LocalVar {
                        name: "self".to_string(),
                        def_id,
                    },
                    Definition::Fn { name, .. } => {
                        // A bare path to a function — it's a function reference.
                        // This is typically used as `f(args)`, handled by lower_call.
                        // As a standalone expr, just produce a LocalVar (will be caught at call site).
                        IrExprKind::LocalVar {
                            name: name.clone(),
                            def_id,
                        }
                    }
                    Definition::Variant { .. } => {
                        // Unit variant used as an expression (e.g., `Color::Red`)
                        let (variant_name, enum_name) = self.variant_names(def_id);
                        IrExprKind::EnumVariant {
                            variant_def_id: def_id,
                            variant_name,
                            enum_name,
                            fields: Vec::new(),
                        }
                    }
                    _ => IrExprKind::Unit,
                }
            } else {
                IrExprKind::Unit
            }
        } else {
            // Unresolved path — use the name segments
            let name = segments
                .iter()
                .map(|s| s.name.as_str())
                .collect::<Vec<_>>()
                .join("::");
            IrExprKind::LocalVar {
                name,
                def_id: DefId(u32::MAX),
            }
        }
    }

    fn lower_call(
        &self,
        call_node_id: NodeId,
        callee: &Spanned<Expr>,
        args: &[Spanned<Expr>],
    ) -> IrExprKind {
        let ir_args: Vec<IrExpr> = args.iter().map(|a| self.lower_expr(a)).collect();

        if let Expr::Path(_) = &callee.node {
            if let Some(def_id) = self.resolve_def(callee.id) {
                match self.lookup_def(def_id) {
                    Some(Definition::Variant { .. }) => {
                        let (variant_name, enum_name) = self.variant_names(def_id);
                        let fields = ir_args
                            .into_iter()
                            .enumerate()
                            .map(|(i, arg)| (i.to_string(), arg))
                            .collect();
                        return IrExprKind::EnumVariant {
                            variant_def_id: def_id,
                            variant_name,
                            enum_name,
                            fields,
                        };
                    }
                    Some(Definition::SelfType { .. }) => {
                        // Look up the call's result type to find the real struct DefId
                        let result_ty = self.ty_of(call_node_id);
                        if let crate::types::Type::Struct {
                            def_id: struct_def_id,
                            ..
                        } = self.typed.get_type(result_ty)
                        {
                            let fields = ir_args
                                .into_iter()
                                .enumerate()
                                .map(|(i, arg)| (i.to_string(), arg))
                                .collect();
                            return IrExprKind::StructLiteral {
                                def_id: *struct_def_id,
                                fields,
                            };
                        }
                        // Fallback for non-struct Self (shouldn't happen after type check)
                        return IrExprKind::Call {
                            callee: def_id,
                            args: ir_args,
                        };
                    }
                    Some(Definition::Struct { .. }) => {
                        let fields = ir_args
                            .into_iter()
                            .enumerate()
                            .map(|(i, arg)| (i.to_string(), arg))
                            .collect();
                        return IrExprKind::StructLiteral {
                            def_id,
                            fields,
                        };
                    }
                    Some(Definition::Local { .. }) | Some(Definition::SelfParam { .. }) => {
                        return IrExprKind::CallClosure {
                            callee: Box::new(self.lower_expr(callee)),
                            args: ir_args,
                        };
                    }
                    // Static function call — Definition::Fn, Definition::Builtin,
                    // or None (namespaced stdlib like Vec::new without a Definition entry)
                    _ => {
                        return IrExprKind::Call {
                            callee: def_id,
                            args: ir_args,
                        };
                    }
                }
            }
        }

        // Non-path callee (IIFE, method result, etc.) — dynamic closure call
        IrExprKind::CallClosure {
            callee: Box::new(self.lower_expr(callee)),
            args: ir_args,
        }
    }

    fn lower_method_call(
        &self,
        expr_id: NodeId,
        receiver: &Spanned<Expr>,
        _method: &crate::common::Ident,
        args: &[Spanned<Expr>],
    ) -> IrExprKind {
        let ir_receiver = Box::new(self.lower_expr(receiver));
        let ir_args: Vec<IrExpr> = args.iter().map(|a| self.lower_expr(a)).collect();

        if let Some(&method_def_id) = self.typed.method_resolutions.get(&expr_id) {
            IrExprKind::MethodCall {
                receiver: ir_receiver,
                method_def_id,
                args: ir_args,
            }
        } else {
            // Unresolved method — should not happen after type checking
            IrExprKind::Unit
        }
    }

    fn lower_struct_literal(
        &self,
        _node_id: NodeId,
        path: &[crate::common::Ident],
        fields: &[FieldInit],
    ) -> IrExprKind {
        let first_name = path.first().map(|i| i.name.as_str()).unwrap_or("");
        let def_id = self
            .find_struct_def_id_by_name(first_name)
            .unwrap_or(DefId(u32::MAX));

        let ir_fields: Vec<(String, IrExpr)> = fields
            .iter()
            .map(|f| (f.name.name.clone(), self.lower_expr(&f.value)))
            .collect();

        IrExprKind::StructLiteral {
            def_id,
            fields: ir_fields,
        }
    }

    // ── Block & statement lowering ──────────────────────────────────────

    fn lower_block(&self, block: &Block) -> IrExprKind {
        let stmts: Vec<IrStmt> = block
            .stmts
            .iter()
            .map(|s| self.lower_stmt(&s.node))
            .collect();
        let tail = block.tail_expr.as_ref().map(|e| Box::new(self.lower_expr(e)));
        IrExprKind::Block { stmts, tail }
    }

    fn lower_stmt(&self, stmt: &Stmt) -> IrStmt {
        match stmt {
            Stmt::Let(binding) => {
                let (name, def_id) = self.pattern_binding_info(&binding.pattern);
                let ty = self.ty_of(binding.pattern.id);
                let value = self.lower_expr(&binding.value);
                IrStmt::Let {
                    name,
                    def_id,
                    ty,
                    value,
                }
            }
            Stmt::Var(binding) => {
                let (name, def_id) = self.pattern_binding_info(&binding.pattern);
                let ty = self.ty_of(binding.pattern.id);
                let value = binding.value.as_ref().map(|v| self.lower_expr(v));
                IrStmt::Var {
                    name,
                    def_id,
                    ty,
                    value,
                }
            }
            Stmt::Assign(assign) => IrStmt::Assign {
                target: self.lower_expr(&assign.target),
                value: self.lower_expr(&assign.value),
            },
            Stmt::AssignOp(assign) => IrStmt::AssignOp {
                target: self.lower_expr(&assign.target),
                op: assign.op.node,
                value: self.lower_expr(&assign.value),
            },
            Stmt::Expr(e) => IrStmt::Expr(self.lower_expr(e)),
            Stmt::Error => IrStmt::Expr(IrExpr {
                kind: IrExprKind::Unit,
                ty: TypeId::UNIT,
            }),
        }
    }

    // ── Pattern lowering ────────────────────────────────────────────────

    fn lower_match_arm(&self, arm: &ast::MatchArm) -> IrMatchArm {
        IrMatchArm {
            pattern: self.lower_pattern(&arm.pattern),
            guard: arm.guard.as_ref().map(|g| self.lower_expr(g)),
            body: self.lower_expr(&arm.body),
        }
    }

    fn lower_pattern(&self, pat: &Spanned<Pattern>) -> IrPattern {
        match &pat.node {
            Pattern::Wildcard => IrPattern::Wildcard,

            Pattern::Binding { name, .. } => {
                // Check if the resolver recognized this as a variant (e.g., `None`).
                if let Some(&def_id) = self.resolved.resolutions.get(&pat.id) {
                    if matches!(
                        self.resolved.definitions.get(&def_id),
                        Some(Definition::Variant { .. })
                    ) {
                        return IrPattern::Variant {
                            variant_def_id: def_id,
                            fields: Vec::new(),
                        };
                    }
                }
                let def_id = self
                    .local_def_id(&name.name, name.span.file_id, name.span.start)
                    .unwrap_or(DefId(u32::MAX));
                IrPattern::Binding {
                    name: name.name.clone(),
                    def_id,
                }
            }

            Pattern::Literal(lit) => match lit {
                Literal::Int(v) => IrPattern::LitInt(*v),
                Literal::Bool(b) => IrPattern::LitBool(*b),
                Literal::Char(c) => IrPattern::LitChar(*c),
                Literal::String(s) => IrPattern::LitString(s.clone()),
                Literal::Float(_) => IrPattern::Wildcard, // float patterns not supported
            },

            Pattern::Tuple(pats) => {
                IrPattern::Tuple(pats.iter().map(|p| self.lower_pattern(p)).collect())
            }

            Pattern::Struct {
                path, fields, ..
            } => {
                let def_id = self
                    .find_struct_def_id_by_name(&path.first().map(|i| i.name.as_str()).unwrap_or(""))
                    .unwrap_or(DefId(u32::MAX));
                let ir_fields = fields
                    .iter()
                    .map(|f| {
                        let sub_pat = f
                            .pattern
                            .as_ref()
                            .map(|p| self.lower_pattern(p))
                            .unwrap_or_else(|| {
                                let fdef_id = self
                                    .local_def_id(&f.name.name, f.name.span.file_id, f.name.span.start)
                                    .unwrap_or(DefId(u32::MAX));
                                IrPattern::Binding {
                                    name: f.name.name.clone(),
                                    def_id: fdef_id,
                                }
                            });
                        (f.name.name.clone(), sub_pat)
                    })
                    .collect();
                IrPattern::Struct {
                    def_id,
                    fields: ir_fields,
                }
            }

            Pattern::Variant { path, fields } => {
                // First try resolver's resolutions (handles bare names like Ok, Some),
                // then fall back to path-based lookup (handles Shape::Circle)
                let variant_def_id = self
                    .resolve_def(pat.id)
                    .or_else(|| self.resolve_variant_from_path(path))
                    .unwrap_or(DefId(u32::MAX));

                let ir_fields = match fields {
                    ast::VariantPatternFields::Named(named) => named
                        .iter()
                        .map(|f| {
                            let sub_pat = f
                                .pattern
                                .as_ref()
                                .map(|p| self.lower_pattern(p))
                                .unwrap_or_else(|| {
                                    let fdef_id = self
                                        .local_def_id(&f.name.name, f.name.span.file_id, f.name.span.start)
                                        .unwrap_or(DefId(u32::MAX));
                                    IrPattern::Binding {
                                        name: f.name.name.clone(),
                                        def_id: fdef_id,
                                    }
                                });
                            (f.name.name.clone(), sub_pat)
                        })
                        .collect(),
                    ast::VariantPatternFields::Positional(pats) => pats
                        .iter()
                        .enumerate()
                        .map(|(i, p)| (i.to_string(), self.lower_pattern(p)))
                        .collect(),
                    ast::VariantPatternFields::Unit => Vec::new(),
                };

                IrPattern::Variant {
                    variant_def_id,
                    fields: ir_fields,
                }
            }

            Pattern::Or(_pats) => {
                // Not fully supported yet — lower sub-patterns but this won't
                // be handled by the interpreter.
                IrPattern::Wildcard
            }

            Pattern::Error => IrPattern::Wildcard,
        }
    }

    // ── Capture detection ────────────────────────────────────────────────

    fn collect_captures(
        &self,
        body: &Spanned<Expr>,
        closure_param_def_ids: &HashSet<DefId>,
        body_span: Span,
    ) -> Vec<(String, DefId)> {
        let mut captures = Vec::new();
        let mut seen = HashSet::new();
        self.walk_for_captures(
            body,
            closure_param_def_ids,
            body_span,
            &mut captures,
            &mut seen,
        );
        captures
    }

    fn walk_for_captures(
        &self,
        expr: &Spanned<Expr>,
        exclude_def_ids: &HashSet<DefId>,
        body_span: Span,
        captures: &mut Vec<(String, DefId)>,
        seen: &mut HashSet<DefId>,
    ) {
        match &expr.node {
            Expr::Path(_) => {
                if let Some(def_id) = self.resolve_def(expr.id) {
                    if seen.contains(&def_id) || exclude_def_ids.contains(&def_id) {
                        return;
                    }
                    if let Some(def) = self.lookup_def(def_id) {
                        let is_outer = match def {
                            Definition::Local { span, name, .. } => {
                                // Outer if defined BEFORE the closure body
                                if span.start >= body_span.start && span.end <= body_span.end {
                                    false // body-local, not a capture
                                } else {
                                    seen.insert(def_id);
                                    captures.push((name.clone(), def_id));
                                    true
                                }
                            }
                            Definition::SelfParam { span, .. } => {
                                if span.start >= body_span.start && span.end <= body_span.end {
                                    false
                                } else {
                                    seen.insert(def_id);
                                    captures.push(("self".to_string(), def_id));
                                    true
                                }
                            }
                            _ => false,
                        };
                        let _ = is_outer;
                    }
                }
            }

            // Nested closure: recurse into body with extended exclusion set
            Expr::Closure { params, body, .. } => {
                let mut inner_exclude = exclude_def_ids.clone();
                for p in params {
                    let (name, def_id) = self.pattern_binding_info(&p.node.pattern);
                    if def_id != DefId(u32::MAX) {
                        inner_exclude.insert(def_id);
                    }
                    let _ = name;
                }
                self.walk_for_captures(body, &inner_exclude, body_span, captures, seen);
            }

            // Recursively walk all other expression types
            Expr::Block(block) => {
                for s in &block.stmts {
                    self.walk_stmt_for_captures(s, exclude_def_ids, body_span, captures, seen);
                }
                if let Some(tail) = &block.tail_expr {
                    self.walk_for_captures(tail, exclude_def_ids, body_span, captures, seen);
                }
            }
            Expr::If { condition, then_branch, else_branch } => {
                self.walk_for_captures(condition, exclude_def_ids, body_span, captures, seen);
                self.walk_for_captures(then_branch, exclude_def_ids, body_span, captures, seen);
                if let Some(e) = else_branch {
                    self.walk_for_captures(e, exclude_def_ids, body_span, captures, seen);
                }
            }
            Expr::Match { scrutinee, arms } => {
                self.walk_for_captures(scrutinee, exclude_def_ids, body_span, captures, seen);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        self.walk_for_captures(g, exclude_def_ids, body_span, captures, seen);
                    }
                    self.walk_for_captures(&arm.body, exclude_def_ids, body_span, captures, seen);
                }
            }
            Expr::Binary { left, right, .. } => {
                self.walk_for_captures(left, exclude_def_ids, body_span, captures, seen);
                self.walk_for_captures(right, exclude_def_ids, body_span, captures, seen);
            }
            Expr::Unary { operand, .. } => {
                self.walk_for_captures(operand, exclude_def_ids, body_span, captures, seen);
            }
            Expr::Call { callee, args } => {
                self.walk_for_captures(callee, exclude_def_ids, body_span, captures, seen);
                for a in args { self.walk_for_captures(a, exclude_def_ids, body_span, captures, seen); }
            }
            Expr::MethodCall { receiver, args, .. } => {
                self.walk_for_captures(receiver, exclude_def_ids, body_span, captures, seen);
                for a in args { self.walk_for_captures(a, exclude_def_ids, body_span, captures, seen); }
            }
            Expr::Field { object, .. } => {
                self.walk_for_captures(object, exclude_def_ids, body_span, captures, seen);
            }
            Expr::StructLiteral { fields, .. } => {
                for f in fields { self.walk_for_captures(&f.value, exclude_def_ids, body_span, captures, seen); }
            }
            Expr::Tuple(elems) => {
                for e in elems { self.walk_for_captures(e, exclude_def_ids, body_span, captures, seen); }
            }
            Expr::Loop { body } | Expr::While { condition: _, body } => {
                if let Expr::While { condition, .. } = &expr.node {
                    self.walk_for_captures(condition, exclude_def_ids, body_span, captures, seen);
                }
                self.walk_for_captures(body, exclude_def_ids, body_span, captures, seen);
            }
            Expr::For { iterable, body, .. } => {
                self.walk_for_captures(iterable, exclude_def_ids, body_span, captures, seen);
                self.walk_for_captures(body, exclude_def_ids, body_span, captures, seen);
            }
            Expr::Return(v) => { if let Some(v) = v { self.walk_for_captures(v, exclude_def_ids, body_span, captures, seen); } }
            Expr::Break(v) => { if let Some(v) = v { self.walk_for_captures(v, exclude_def_ids, body_span, captures, seen); } }
            Expr::Raise(v) => { self.walk_for_captures(v, exclude_def_ids, body_span, captures, seen); }
            Expr::Cast { expr, .. } => { self.walk_for_captures(expr, exclude_def_ids, body_span, captures, seen); }
            Expr::Index { object, index } => {
                self.walk_for_captures(object, exclude_def_ids, body_span, captures, seen);
                self.walk_for_captures(index, exclude_def_ids, body_span, captures, seen);
            }
            Expr::Try(inner) | Expr::Propagate(inner) | Expr::Await(inner) | Expr::AwaitBlocking(inner) => {
                self.walk_for_captures(inner, exclude_def_ids, body_span, captures, seen);
            }
            Expr::Interpolation(parts) => {
                for part in parts { self.walk_for_captures(part, exclude_def_ids, body_span, captures, seen); }
            }
            Expr::Range { start, end } => {
                self.walk_for_captures(start, exclude_def_ids, body_span, captures, seen);
                self.walk_for_captures(end, exclude_def_ids, body_span, captures, seen);
            }
            Expr::Literal(_) | Expr::Continue | Expr::Error => {}
        }
    }

    fn walk_stmt_for_captures(
        &self,
        stmt: &Spanned<Stmt>,
        exclude_def_ids: &HashSet<DefId>,
        body_span: Span,
        captures: &mut Vec<(String, DefId)>,
        seen: &mut HashSet<DefId>,
    ) {
        match &stmt.node {
            Stmt::Let(b) => {
                self.walk_for_captures(&b.value, exclude_def_ids, body_span, captures, seen);
            }
            Stmt::Var(b) => {
                if let Some(v) = &b.value {
                    self.walk_for_captures(v, exclude_def_ids, body_span, captures, seen);
                }
            }
            Stmt::Assign(a) => {
                self.walk_for_captures(&a.target, exclude_def_ids, body_span, captures, seen);
                self.walk_for_captures(&a.value, exclude_def_ids, body_span, captures, seen);
            }
            Stmt::AssignOp(a) => {
                self.walk_for_captures(&a.target, exclude_def_ids, body_span, captures, seen);
                self.walk_for_captures(&a.value, exclude_def_ids, body_span, captures, seen);
            }
            Stmt::Expr(e) => {
                self.walk_for_captures(e, exclude_def_ids, body_span, captures, seen);
            }
            Stmt::Error => {}
        }
    }

    // ── Helpers ──────────────────────────────────────────────────────────

    fn pattern_binding_name(&self, pat: &Pattern) -> Option<String> {
        match pat {
            Pattern::Binding { name, .. } => Some(name.name.clone()),
            _ => None,
        }
    }

    fn pattern_binding_info(&self, pat: &Spanned<Pattern>) -> (String, DefId) {
        match &pat.node {
            Pattern::Binding { name, .. } => {
                let def_id = self
                    .local_def_id(&name.name, name.span.file_id, name.span.start)
                    .unwrap_or(DefId(u32::MAX));
                (name.name.clone(), def_id)
            }
            _ => ("_".to_string(), DefId(u32::MAX)),
        }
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

    fn find_struct_def_id(&self, name: &str, span: Span) -> Option<DefId> {
        for def in self.resolved.definitions.values() {
            if let Definition::Struct {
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

    fn find_struct_def_id_by_name(&self, name: &str) -> Option<DefId> {
        for def in self.resolved.definitions.values() {
            if let Definition::Struct {
                def_id, name: n, ..
            } = def
            {
                if n == name {
                    return Some(*def_id);
                }
            }
        }
        None
    }

    fn find_enum_def_id(&self, name: &str, span: Span) -> Option<DefId> {
        for def in self.resolved.definitions.values() {
            if let Definition::Enum {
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

    fn resolve_variant_from_path(&self, path: &[crate::common::Ident]) -> Option<DefId> {
        // For a 2-segment path like Shape::Circle, resolve through enum_variants
        if path.len() == 2 {
            let enum_name = &path[0].name;
            let variant_name = &path[1].name;
            for def in self.resolved.definitions.values() {
                if let Definition::Enum {
                    def_id, name: n, ..
                } = def
                {
                    if n == enum_name {
                        return self
                            .resolved
                            .enum_variants
                            .get(def_id)?
                            .get(variant_name)
                            .copied();
                    }
                }
            }
        }
        None
    }

    fn resolve_field_type(&self, _struct_def_id: DefId, _field_name: &str) -> TypeId {
        // For now, field types in struct defs use Unit as placeholder.
        // The interpreter resolves actual field types from values at runtime.
        TypeId::UNIT
    }
}

// ── Tests ───────────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser;
    use crate::resolve;
    use crate::types;

    fn lower_source(src: &str) -> IrModule {
        let parsed = parser::parse(src);
        assert!(
            !parsed.has_errors(),
            "parse errors: {:?}",
            parsed.diagnostics
        );
        let resolved = resolve::resolve(&parsed.module);
        assert!(
            !resolved.has_errors(),
            "resolve errors: {:?}",
            resolved.diagnostics
        );
        let typed = types::check(&parsed.module, &resolved);
        assert!(
            !typed.has_errors(),
            "type errors: {:?}",
            typed.diagnostics
        );
        lower(&parsed.module, &resolved, &typed)
    }

    /// Extract the tail expression from a function body (which is always a Block).
    fn body_tail(ir: &IrModule, fn_idx: usize) -> &IrExpr {
        let body = ir.functions[fn_idx].body.as_ref().unwrap();
        match &body.kind {
            IrExprKind::Block { tail: Some(tail), .. } => tail,
            _ => body,
        }
    }

    #[test]
    fn lower_empty_fn() {
        let ir = lower_source("fn main() {}");
        assert_eq!(ir.functions.len(), 1);
        assert_eq!(ir.functions[0].name, "main");
    }

    #[test]
    fn lower_integer_literal() {
        let ir = lower_source("fn main() { 42 }");
        let tail = body_tail(&ir, 0);
        match &tail.kind {
            IrExprKind::IntLit(42) => {}
            other => panic!("expected IntLit(42), got {:?}", other),
        }
    }

    #[test]
    fn lower_binary_expr() {
        let ir = lower_source("fn add(x: i32, y: i32) -> i32 { x + y }");
        let tail = body_tail(&ir, 0);
        match &tail.kind {
            IrExprKind::Binary { op, .. } => {
                assert_eq!(*op, crate::parser::ast::BinOp::Add);
            }
            other => panic!("expected Binary, got {:?}", other),
        }
    }

    #[test]
    fn lower_struct_literal() {
        let ir = lower_source(
            "struct Point { x: f64, y: f64 }
             fn main() { Point { x: 1.0, y: 2.0 } }",
        );
        assert_eq!(ir.structs.len(), 1);
        // main is the last function lowered
        let main_fn = ir.functions.iter().find(|f| f.name == "main").unwrap();
        let tail = match &main_fn.body.as_ref().unwrap().kind {
            IrExprKind::Block { tail: Some(t), .. } => t.as_ref(),
            other => panic!("expected Block, got {:?}", other),
        };
        match &tail.kind {
            IrExprKind::StructLiteral { fields, .. } => {
                assert_eq!(fields.len(), 2);
                assert_eq!(fields[0].0, "x");
                assert_eq!(fields[1].0, "y");
            }
            other => panic!("expected StructLiteral, got {:?}", other),
        }
    }

    #[test]
    fn lower_enum_variant() {
        let ir = lower_source(
            "enum Color { Red, Green, Blue }
             fn main() { Color::Red }",
        );
        assert_eq!(ir.enums.len(), 1);
        let main_fn = ir.functions.iter().find(|f| f.name == "main").unwrap();
        let tail = match &main_fn.body.as_ref().unwrap().kind {
            IrExprKind::Block { tail: Some(t), .. } => t.as_ref(),
            other => panic!("expected Block, got {:?}", other),
        };
        match &tail.kind {
            IrExprKind::EnumVariant { fields, .. } => {
                assert!(fields.is_empty()); // unit variant
            }
            other => panic!("expected EnumVariant, got {:?}", other),
        }
    }

    #[test]
    fn lower_match() {
        let ir = lower_source(
            "enum Color { Red, Green, Blue }
             fn describe(c: Color) {
                 match c {
                     Color::Red => 1,
                     Color::Green => 2,
                     Color::Blue => 3,
                 }
             }",
        );
        let tail = body_tail(&ir, 0);
        match &tail.kind {
            IrExprKind::Match { arms, .. } => {
                assert_eq!(arms.len(), 3);
            }
            other => panic!("expected Match, got {:?}", other),
        }
    }

    #[test]
    fn lower_if_else() {
        let ir = lower_source(
            "fn pick(b: bool) -> i32 { if b { 1 } else { 0 } }",
        );
        let tail = body_tail(&ir, 0);
        match &tail.kind {
            IrExprKind::If {
                else_branch: Some(_),
                ..
            } => {}
            other => panic!("expected If with else, got {:?}", other),
        }
    }

    #[test]
    fn lower_let_binding() {
        let ir = lower_source("fn main() { let x: i32 = 5; x }");
        let body = ir.functions[0].body.as_ref().unwrap();
        match &body.kind {
            IrExprKind::Block { stmts, tail } => {
                assert_eq!(stmts.len(), 1);
                match &stmts[0] {
                    IrStmt::Let { name, .. } => assert_eq!(name, "x"),
                    other => panic!("expected Let, got {:?}", other),
                }
                assert!(tail.is_some());
            }
            other => panic!("expected Block, got {:?}", other),
        }
    }

    #[test]
    fn lower_method_call() {
        let ir = lower_source(
"struct Counter { val: i32 }
impl Counter {
    fn get(&self) -> i32 { self.val }
}
fn main() {
    let c = Counter { val: 10 };
    c.get()
}",
        );
        let main_fn = ir.functions.iter().find(|f| f.name == "main").unwrap();
        let body = main_fn.body.as_ref().unwrap();
        match &body.kind {
            IrExprKind::Block { tail: Some(tail), .. } => {
                match tail.kind {
                    IrExprKind::MethodCall { .. } => {}
                    ref other => panic!("expected MethodCall, got {:?}", other),
                }
            }
            other => panic!("expected Block with tail, got {:?}", other),
        }
    }

    #[test]
    fn lower_while_loop() {
        let ir = lower_source(
            "fn main() { var x: bool = true; while x { x } }",
        );
        let body = ir.functions[0].body.as_ref().unwrap();
        match &body.kind {
            IrExprKind::Block { stmts, tail } => {
                let has_while = stmts.iter().any(|s| matches!(s, IrStmt::Expr(IrExpr { kind: IrExprKind::While { .. }, .. })));
                let tail_is_while = tail.as_ref().map_or(false, |t| matches!(t.kind, IrExprKind::While { .. }));
                assert!(has_while || tail_is_while, "expected While in block, got stmts={:?} tail={:?}", stmts, tail);
            }
            other => panic!("expected Block, got {:?}", other),
        }
    }

    #[test]
    fn lower_return() {
        let ir = lower_source("fn f() -> i32 { return 42 }");
        let tail = body_tail(&ir, 0);
        match &tail.kind {
            IrExprKind::Return(Some(inner)) => {
                match &inner.kind {
                    IrExprKind::IntLit(42) => {}
                    other => panic!("expected IntLit(42), got {:?}", other),
                }
            }
            other => panic!("expected Return, got {:?}", other),
        }
    }

    #[test]
    fn lower_for_in_loop() {
        let ir = lower_source(
            "fn main() { let v = Vec::new(); for x in v { x } }",
        );
        let body = ir.functions[0].body.as_ref().unwrap();
        match &body.kind {
            IrExprKind::Block { stmts, tail } => {
                let has_for_in = stmts.iter().any(|s| matches!(s, IrStmt::Expr(IrExpr { kind: IrExprKind::ForIn { .. }, .. })));
                let tail_is_for_in = tail.as_ref().map_or(false, |t| matches!(t.kind, IrExprKind::ForIn { .. }));
                assert!(has_for_in || tail_is_for_in, "expected ForIn in block");
            }
            other => panic!("expected Block, got {:?}", other),
        }
    }

    #[test]
    fn lower_index_expr() {
        let ir = lower_source(
            "fn main() { let v = Vec::new(); v[0] }",
        );
        let body = ir.functions[0].body.as_ref().unwrap();
        match &body.kind {
            IrExprKind::Block { tail: Some(tail), .. } => {
                match &tail.kind {
                    IrExprKind::Index { .. } => {}
                    other => panic!("expected Index, got {:?}", other),
                }
            }
            other => panic!("expected Block with tail, got {:?}", other),
        }
    }
}
