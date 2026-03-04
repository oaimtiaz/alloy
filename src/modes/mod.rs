use std::collections::{HashMap, HashSet};

use crate::common::NodeId;
use crate::driver::ModuleId;
use crate::parser::ast::*;
use crate::resolve::{DefId, Definition, ResolveResult};
use crate::types::{Type, TypeCheckResult};

// ── Param mode ──────────────────────────────────────────────────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ParamMode {
    Read,   // &T
    Mutate, // &var T
    Own,    // T
}

// ── Result ──────────────────────────────────────────────────────────────────

pub struct ModeCheckResult {
    pub fn_param_modes: HashMap<DefId, Vec<ParamMode>>,
    /// Inferred self mode for methods (plain `self` → inferred, `&self`/`&var self` → locked).
    pub fn_self_modes: HashMap<DefId, ParamMode>,
}

// ── ModeChecker ─────────────────────────────────────────────────────────────

struct ModeChecker<'a> {
    resolutions: &'a HashMap<NodeId, DefId>,
    definitions: &'a HashMap<DefId, Definition>,
    typed: &'a TypeCheckResult,

    fn_param_modes: HashMap<DefId, Vec<ParamMode>>,
    fn_self_modes: HashMap<DefId, ParamMode>,
    /// Functions in L2 modules — skip inference, use declared types directly.
    l2_def_ids: HashSet<DefId>,

    // Per-function state during walk
    current_fn_def_id: DefId,
    current_param_def_ids: Vec<DefId>,
    current_modes: Vec<ParamMode>,
    locked_params: Vec<bool>,
    /// Self DefId for the current method (None for free functions).
    current_self_def_id: Option<DefId>,
    current_self_mode: ParamMode,
    current_self_locked: bool,
}

impl<'a> ModeChecker<'a> {
    fn new(resolved: &'a ResolveResult, typed: &'a TypeCheckResult, module: &Module) -> Self {
        let mut l2_module_ids: HashSet<ModuleId> = HashSet::new();
        for (&mid, &level) in &resolved.module_levels {
            if level == Level::L2 {
                l2_module_ids.insert(mid);
            }
        }
        let mut l2_def_ids = HashSet::new();
        for (&did, &mid) in &resolved.item_module {
            if l2_module_ids.contains(&mid) {
                l2_def_ids.insert(did);
            }
        }
        // Single-file programs: module.level is set but module_levels is empty
        let is_single_file_l2 = l2_module_ids.is_empty()
            && module.level.as_ref().is_some_and(|l| l.node == Level::L2);
        if is_single_file_l2 {
            for def in resolved.definitions.values() {
                if let Definition::Fn { def_id, .. } = def {
                    l2_def_ids.insert(*def_id);
                }
            }
        }

        Self {
            resolutions: &resolved.resolutions,
            definitions: &resolved.definitions,
            typed,
            fn_param_modes: HashMap::new(),
            fn_self_modes: HashMap::new(),
            l2_def_ids,
            current_fn_def_id: DefId(0),
            current_param_def_ids: Vec::new(),
            current_modes: Vec::new(),
            locked_params: Vec::new(),
            current_self_def_id: None,
            current_self_mode: ParamMode::Read,
            current_self_locked: false,
        }
    }

    // ── Helpers ──────────────────────────────────────────────────────────

    fn find_def_id_for_name(&self, name: &str, span: crate::common::Span) -> Option<DefId> {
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

    fn is_copy_type(&self, ty_id: crate::types::TypeId) -> bool {
        matches!(
            self.typed.get_type(ty_id),
            Type::I32
                | Type::I64
                | Type::F32
                | Type::F64
                | Type::Bool
                | Type::Char
                | Type::Unit
                | Type::Never
                | Type::Error
                | Type::Ref(_)
                | Type::RefMut(_)
        )
    }

    fn param_index(&self, def_id: DefId) -> Option<usize> {
        self.current_param_def_ids.iter().position(|&d| d == def_id)
    }

    fn record_usage(&mut self, idx: usize, mode: ParamMode) {
        if self.locked_params[idx] {
            return;
        }
        if mode > self.current_modes[idx] {
            self.current_modes[idx] = mode;
        }
    }

    fn find_self_def_id(&self, fn_def: &FnDef) -> Option<DefId> {
        let sp = fn_def.self_param.as_ref()?;
        // Try resolutions first, then scan definitions by span
        if let Some(&did) = self.resolutions.get(&sp.id) {
            return Some(did);
        }
        self.definitions.values().find_map(|d| {
            if let Definition::SelfParam { def_id, span } = d {
                if *span == sp.span {
                    Some(*def_id)
                } else {
                    None
                }
            } else {
                None
            }
        })
    }

    fn is_self_param(&self, expr: &Spanned<Expr>) -> bool {
        if let Expr::Path(_) = &expr.node {
            if let Some(&def_id) = self.resolutions.get(&expr.id) {
                if self.current_self_def_id == Some(def_id) {
                    return true;
                }
            }
        }
        false
    }

    fn record_self_usage(&mut self, mode: ParamMode) {
        if self.current_self_locked {
            return;
        }
        if mode > self.current_self_mode {
            self.current_self_mode = mode;
        }
    }

    fn resolve_path_to_param(&self, expr: &Spanned<Expr>) -> Option<usize> {
        if let Expr::Path(_) = &expr.node {
            if let Some(&def_id) = self.resolutions.get(&expr.id) {
                return self.param_index(def_id);
            }
        }
        None
    }

    // ── Phase 1: Collect initial modes & seed stdlib ─────────────────────

    fn collect_initial_modes(&mut self, module: &Module, resolved: &ResolveResult) {
        for (&name, &def_id) in &resolved.stdlib.functions {
            match name {
                "print" | "println" | "panic" | "input" => {
                    self.fn_param_modes.insert(def_id, vec![ParamMode::Read]);
                }
                "i32::parse" | "i64::parse" | "f32::parse" | "f64::parse" | "bool::parse" => {
                    self.fn_param_modes.insert(def_id, vec![ParamMode::Read]);
                }
                _ => {
                    self.fn_param_modes.insert(def_id, vec![]);
                }
            }
        }

        for item in &module.items {
            match &item.node {
                Item::Fn(f) => self.collect_fn_modes(f),
                Item::Impl(i) => {
                    for method in &i.methods {
                        self.collect_fn_modes(&method.node);
                    }
                }
                Item::Trait(t) => {
                    for method in &t.methods {
                        self.collect_fn_modes(&method.node);
                    }
                }
                _ => {}
            }
        }
    }

    fn collect_fn_modes(&mut self, f: &FnDef) {
        let def_id = match self.find_def_id_for_name(&f.name.name, f.name.span) {
            Some(id) => id,
            None => return,
        };

        let sig = match self.typed.fn_sigs.get(&def_id) {
            Some(sig) => sig,
            None => return,
        };

        let is_l2 = self.l2_def_ids.contains(&def_id);

        let mut modes = Vec::with_capacity(sig.param_types.len());
        for &param_ty_id in &sig.param_types {
            let ty = self.typed.get_type(param_ty_id);
            let mode = match ty {
                Type::Ref(_) => ParamMode::Read,
                Type::RefMut(_) => ParamMode::Mutate,
                _ if self.is_copy_type(param_ty_id) => ParamMode::Read,
                Type::Param(_) => ParamMode::Own,
                // L2: declared type is the truth — non-copy params are Own
                _ if is_l2 => ParamMode::Own,
                _ => ParamMode::Read, // bottom of lattice (L0/L1)
            };
            modes.push(mode);
        }

        self.fn_param_modes.insert(def_id, modes);

        if let Some(sp) = self.typed.fn_self_params.get(&def_id) {
            let self_mode = match sp {
                SelfParam::Ref => ParamMode::Read,
                SelfParam::RefMut => ParamMode::Mutate,
                // Plain `self`: infer from body (start at Read) unless L2
                SelfParam::Owned if is_l2 => ParamMode::Own,
                SelfParam::Owned => ParamMode::Read,
            };
            self.fn_self_modes.insert(def_id, self_mode);
        }
    }

    // ── Phase 2: Fixed-point iteration ──────────────────────────────────

    fn infer_modes(&mut self, module: &Module) {
        let fn_bodies = self.collect_fn_bodies(module);

        // Count total params (including self) for safety bound
        let total_params: usize = fn_bodies
            .iter()
            .filter_map(|&(did, _)| self.fn_param_modes.get(&did).map(|m| m.len()))
            .sum::<usize>()
            + self.fn_self_modes.len();
        let max_iters = 2 * total_params + 1;

        for _iter in 0..max_iters {
            let mut changed = false;

            for &(def_id, fn_def) in &fn_bodies {
                if self.l2_def_ids.contains(&def_id) {
                    continue;
                }

                let modes = match self.fn_param_modes.get(&def_id) {
                    Some(m) => m.clone(),
                    None => continue,
                };

                let sig = match self.typed.fn_sigs.get(&def_id) {
                    Some(s) => s,
                    None => continue,
                };

                let param_def_ids: Vec<DefId> = fn_def
                    .params
                    .iter()
                    .filter_map(|p| {
                        if let Pattern::Binding { name, mutable: _, .. } = &p.node.pattern.node {
                            self.definitions.values().find_map(|d| {
                                if let Definition::Local {
                                    def_id,
                                    name: n,
                                    span: s,
                                    ..
                                } = d
                                {
                                    if n == &name.name && *s == name.span {
                                        Some(*def_id)
                                    } else {
                                        None
                                    }
                                } else {
                                    None
                                }
                            })
                        } else {
                            None
                        }
                    })
                    .collect();

                if param_def_ids.len() != modes.len() {
                    continue;
                }

                let locked: Vec<bool> = sig
                    .param_types
                    .iter()
                    .map(|&ty_id| {
                        let ty = self.typed.get_type(ty_id);
                        matches!(ty, Type::Ref(_) | Type::RefMut(_) | Type::Param(_))
                            || self.is_copy_type(ty_id)
                    })
                    .collect();

                let self_def_id = self.find_self_def_id(fn_def);
                let prev_self_mode = self.fn_self_modes.get(&def_id).copied();
                let self_locked = match self.typed.fn_self_params.get(&def_id) {
                    Some(SelfParam::Ref) | Some(SelfParam::RefMut) => true,
                    _ => false,
                };

                self.current_fn_def_id = def_id;
                self.current_param_def_ids = param_def_ids;
                self.current_modes = modes.clone();
                self.locked_params = locked;
                self.current_self_def_id = self_def_id;
                self.current_self_mode = prev_self_mode.unwrap_or(ParamMode::Read);
                self.current_self_locked = self_locked;

                if let Some(body) = &fn_def.body {
                    self.check_expr(body);
                }

                if self.current_modes != modes {
                    self.fn_param_modes
                        .insert(def_id, self.current_modes.clone());
                    changed = true;
                }

                if let Some(prev) = prev_self_mode {
                    if self.current_self_mode != prev {
                        self.fn_self_modes.insert(def_id, self.current_self_mode);
                        changed = true;
                    }
                }
            }

            if !changed {
                break;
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

    // ── Expression checking ─────────────────────────────────────────────

    fn check_expr(&mut self, expr: &Spanned<Expr>) {
        match &expr.node {
            Expr::Call { callee, args } => {
                self.check_expr(callee);

                let callee_def_id = self.resolutions.get(&callee.id).copied();

                for (i, arg) in args.iter().enumerate() {
                    if self.is_self_param(arg) {
                        let callee_mode = callee_def_id
                            .and_then(|did| self.fn_param_modes.get(&did))
                            .and_then(|modes| modes.get(i).copied())
                            .unwrap_or(ParamMode::Own);
                        self.record_self_usage(callee_mode);
                    } else if let Some(idx) = self.resolve_path_to_param(arg) {
                        // Direct param passed to a call — inter-procedural
                        let callee_mode = callee_def_id
                            .and_then(|did| self.fn_param_modes.get(&did))
                            .and_then(|modes| modes.get(i).copied())
                            .unwrap_or(ParamMode::Own); // conservative fallback
                        self.record_usage(idx, callee_mode);
                    } else {
                        self.check_expr(arg);
                    }
                }
            }

            Expr::MethodCall {
                receiver,
                args,
                ..
            } => {
                // Check receiver — use inferred self mode for inter-procedural
                let method_def_id = self.typed.method_resolutions.get(&expr.id).copied();
                if self.is_self_param(receiver) {
                    let receiver_mode = method_def_id
                        .and_then(|did| self.fn_self_modes.get(&did).copied())
                        .unwrap_or_else(|| {
                            // Fallback to declared self param (stdlib methods)
                            method_def_id
                                .and_then(|did| self.typed.fn_self_params.get(&did))
                                .map(|sp| match sp {
                                    SelfParam::Ref => ParamMode::Read,
                                    SelfParam::RefMut => ParamMode::Mutate,
                                    SelfParam::Owned => ParamMode::Own,
                                })
                                .unwrap_or(ParamMode::Read)
                        });
                    self.record_self_usage(receiver_mode);
                } else if let Some(idx) = self.resolve_path_to_param(receiver) {
                    let receiver_mode = method_def_id
                        .and_then(|did| self.fn_self_modes.get(&did).copied())
                        .unwrap_or_else(|| {
                            method_def_id
                                .and_then(|did| self.typed.fn_self_params.get(&did))
                                .map(|sp| match sp {
                                    SelfParam::Ref => ParamMode::Read,
                                    SelfParam::RefMut => ParamMode::Mutate,
                                    SelfParam::Owned => ParamMode::Own,
                                })
                                .unwrap_or(ParamMode::Read)
                        });
                    self.record_usage(idx, receiver_mode);
                } else {
                    self.check_expr(receiver);
                }

                for (i, arg) in args.iter().enumerate() {
                    if self.is_self_param(arg) {
                        let arg_mode = method_def_id
                            .and_then(|did| self.fn_param_modes.get(&did))
                            .and_then(|modes| modes.get(i).copied())
                            .unwrap_or(ParamMode::Own);
                        self.record_self_usage(arg_mode);
                    } else if let Some(idx) = self.resolve_path_to_param(arg) {
                        let arg_mode = method_def_id
                            .and_then(|did| self.fn_param_modes.get(&did))
                            .and_then(|modes| modes.get(i).copied())
                            .unwrap_or(ParamMode::Own);
                        self.record_usage(idx, arg_mode);
                    } else {
                        self.check_expr(arg);
                    }
                }
            }

            Expr::Return(val) => {
                if let Some(v) = val {
                    if self.has_self_root(v) {
                        self.record_self_usage(ParamMode::Own);
                    } else if let Some(idx) = self.resolve_path_to_param(v) {
                        self.record_usage(idx, ParamMode::Own);
                    } else {
                        self.check_expr(v);
                    }
                }
            }

            Expr::StructLiteral { fields, rest, .. } => {
                for field in fields {
                    if self.has_self_root(&field.value) {
                        self.record_self_usage(ParamMode::Own);
                    } else if let Some(idx) = self.resolve_path_to_param(&field.value) {
                        self.record_usage(idx, ParamMode::Own);
                    } else {
                        self.check_expr(&field.value);
                    }
                }
                if let Some(r) = rest {
                    self.check_expr(r);
                }
            }

            Expr::Closure { body, .. } => {
                // Any reference to an enclosing param inside closure → Own (capture)
                self.check_closure_captures(body);
            }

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

            Expr::Break(val) => {
                if let Some(v) = val {
                    self.check_expr(v);
                }
            }

            Expr::Raise(inner) => self.check_expr(inner),
            Expr::Try(inner) => self.check_expr(inner),
            Expr::Propagate(inner) => self.check_expr(inner),
            Expr::Await(inner) | Expr::AwaitBlocking(inner) => self.check_expr(inner),

            Expr::Field { object, .. } => self.check_expr(object),
            Expr::Index { object, index } => {
                self.check_expr(object);
                self.check_expr(index);
            }

            Expr::Tuple(elems) => {
                for elem in elems {
                    if self.has_self_root(elem) {
                        self.record_self_usage(ParamMode::Own);
                    } else if let Some(idx) = self.resolve_path_to_param(elem) {
                        self.record_usage(idx, ParamMode::Own);
                    } else {
                        self.check_expr(elem);
                    }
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

            Expr::Path(_) => {
                // Bare path expression that wasn't handled by a parent context
                // (e.g., tail expr of block). If it's a param, it depends on context:
                // As a tail expr, it's a return → Own
                // We handle this conservatively: if a param appears as a standalone
                // expression, it could be the tail of a block, which means it's returned.
                // But we can't easily tell from here. The explicit Return case handles
                // `return x`. For tail expressions `{ ...; x }`, the Block check below
                // handles it.
            }

            Expr::Literal(_) | Expr::Continue | Expr::Error => {}
        }
    }

    fn check_block(&mut self, block: &Block) {
        for stmt in &block.stmts {
            self.check_stmt(stmt);
        }
        if let Some(tail) = &block.tail_expr {
            // Tail expression is implicitly returned from the block.
            // If the block is the fn body, this is a return.
            if self.has_self_root(tail) {
                self.record_self_usage(ParamMode::Own);
            } else if let Some(idx) = self.resolve_path_to_param(tail) {
                self.record_usage(idx, ParamMode::Own);
            } else {
                self.check_expr(tail);
            }
        }
    }

    fn check_stmt(&mut self, stmt: &Spanned<Stmt>) {
        match &stmt.node {
            Stmt::Let(binding) => {
                if self.has_self_root(&binding.value) {
                    self.record_self_usage(ParamMode::Own);
                } else if let Some(idx) = self.resolve_path_to_param(&binding.value) {
                    self.record_usage(idx, ParamMode::Own);
                } else {
                    self.check_expr(&binding.value);
                }
            }
            Stmt::Var(binding) => {
                if let Some(val) = &binding.value {
                    if self.has_self_root(val) {
                        self.record_self_usage(ParamMode::Own);
                    } else if let Some(idx) = self.resolve_path_to_param(val) {
                        self.record_usage(idx, ParamMode::Own);
                    } else {
                        self.check_expr(val);
                    }
                }
            }
            Stmt::Assign(a) => {
                if self.has_self_root(&a.target) {
                    self.record_self_usage(ParamMode::Mutate);
                } else if let Some(idx) = self.resolve_assign_target_param(&a.target) {
                    self.record_usage(idx, ParamMode::Mutate);
                } else {
                    self.check_expr(&a.target);
                }
                self.check_expr(&a.value);
            }
            Stmt::AssignOp(a) => {
                if self.has_self_root(&a.target) {
                    self.record_self_usage(ParamMode::Mutate);
                } else if let Some(idx) = self.resolve_assign_target_param(&a.target) {
                    self.record_usage(idx, ParamMode::Mutate);
                } else {
                    self.check_expr(&a.target);
                }
                self.check_expr(&a.value);
            }
            Stmt::Expr(e) => self.check_expr(e),
            Stmt::Error => {}
        }
    }

    fn has_self_root(&self, expr: &Spanned<Expr>) -> bool {
        match &expr.node {
            Expr::Path(_) => self.is_self_param(expr),
            Expr::Field { object, .. } => self.has_self_root(object),
            Expr::Index { object, .. } => self.has_self_root(object),
            _ => false,
        }
    }

    fn resolve_assign_target_param(&self, expr: &Spanned<Expr>) -> Option<usize> {
        match &expr.node {
            Expr::Path(_) => {
                if let Some(&def_id) = self.resolutions.get(&expr.id) {
                    return self.param_index(def_id);
                }
                None
            }
            Expr::Field { object, .. } => self.resolve_assign_target_param(object),
            Expr::Index { object, .. } => self.resolve_assign_target_param(object),
            _ => None,
        }
    }

    /// Walk closure body looking for references to enclosing params → Own.
    fn check_closure_captures(&mut self, body: &Spanned<Expr>) {
        match &body.node {
            Expr::Path(_) => {
                if let Some(idx) = self.resolve_path_to_param(body) {
                    self.record_usage(idx, ParamMode::Own);
                }
            }
            Expr::Block(block) => {
                for stmt in &block.stmts {
                    self.check_closure_captures_stmt(stmt);
                }
                if let Some(tail) = &block.tail_expr {
                    self.check_closure_captures(tail);
                }
            }
            Expr::Call { callee, args } => {
                self.check_closure_captures(callee);
                for arg in args {
                    self.check_closure_captures(arg);
                }
            }
            Expr::MethodCall {
                receiver, args, ..
            } => {
                self.check_closure_captures(receiver);
                for arg in args {
                    self.check_closure_captures(arg);
                }
            }
            Expr::Binary { left, right, .. } => {
                self.check_closure_captures(left);
                self.check_closure_captures(right);
            }
            Expr::Unary { operand, .. } => self.check_closure_captures(operand),
            Expr::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.check_closure_captures(condition);
                self.check_closure_captures(then_branch);
                if let Some(el) = else_branch {
                    self.check_closure_captures(el);
                }
            }
            Expr::Return(val) | Expr::Break(val) => {
                if let Some(v) = val {
                    self.check_closure_captures(v);
                }
            }
            Expr::Field { object, .. } => self.check_closure_captures(object),
            Expr::Index { object, index } => {
                self.check_closure_captures(object);
                self.check_closure_captures(index);
            }
            Expr::StructLiteral { fields, rest, .. } => {
                for field in fields {
                    self.check_closure_captures(&field.value);
                }
                if let Some(r) = rest {
                    self.check_closure_captures(r);
                }
            }
            Expr::Tuple(elems) => {
                for elem in elems {
                    self.check_closure_captures(elem);
                }
            }
            Expr::Match { scrutinee, arms } => {
                self.check_closure_captures(scrutinee);
                for arm in arms {
                    if let Some(guard) = &arm.guard {
                        self.check_closure_captures(guard);
                    }
                    self.check_closure_captures(&arm.body);
                }
            }
            Expr::Loop { body } => self.check_closure_captures(body),
            Expr::While { condition, body } => {
                self.check_closure_captures(condition);
                self.check_closure_captures(body);
            }
            Expr::For { iterable, body, .. } => {
                self.check_closure_captures(iterable);
                self.check_closure_captures(body);
            }
            Expr::Closure { body, .. } => {
                // Nested closure — still check for outer param captures
                self.check_closure_captures(body);
            }
            Expr::Raise(inner) | Expr::Try(inner) | Expr::Propagate(inner)
            | Expr::Await(inner) | Expr::AwaitBlocking(inner) => {
                self.check_closure_captures(inner);
            }
            Expr::Cast { expr, .. } => self.check_closure_captures(expr),
            Expr::Interpolation(parts) => {
                for part in parts {
                    self.check_closure_captures(part);
                }
            }
            Expr::Range { start, end } => {
                self.check_closure_captures(start);
                self.check_closure_captures(end);
            }
            Expr::Literal(_) | Expr::Continue | Expr::Error => {}
        }
    }

    fn check_closure_captures_stmt(&mut self, stmt: &Spanned<Stmt>) {
        match &stmt.node {
            Stmt::Let(binding) => self.check_closure_captures(&binding.value),
            Stmt::Var(binding) => {
                if let Some(val) = &binding.value {
                    self.check_closure_captures(val);
                }
            }
            Stmt::Assign(a) => {
                self.check_closure_captures(&a.target);
                self.check_closure_captures(&a.value);
            }
            Stmt::AssignOp(a) => {
                self.check_closure_captures(&a.target);
                self.check_closure_captures(&a.value);
            }
            Stmt::Expr(e) => self.check_closure_captures(e),
            Stmt::Error => {}
        }
    }
}

// ── Public API ──────────────────────────────────────────────────────────────

pub fn check_modes(
    module: &Module,
    resolved: &ResolveResult,
    typed: &TypeCheckResult,
) -> ModeCheckResult {
    let mut checker = ModeChecker::new(resolved, typed, module);
    checker.collect_initial_modes(module, resolved);
    checker.infer_modes(module);

    ModeCheckResult {
        fn_param_modes: checker.fn_param_modes,
        fn_self_modes: checker.fn_self_modes,
    }
}

// ── Tests ───────────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;

    fn check_str(source: &str) -> (ModeCheckResult, crate::resolve::ResolveResult) {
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
        let result = check_modes(&parse_result.module, &resolved, &typed);
        (result, resolved)
    }

    fn find_fn_def_id(resolved: &crate::resolve::ResolveResult, fn_name: &str) -> DefId {
        resolved
            .definitions
            .values()
            .find_map(|d| {
                if let Definition::Fn { def_id, name, .. } = d {
                    if name == fn_name {
                        Some(*def_id)
                    } else {
                        None
                    }
                } else {
                    None
                }
            })
            .unwrap_or_else(|| panic!("function `{}` not found", fn_name))
    }

    fn assert_param_mode(
        result: &ModeCheckResult,
        resolved: &crate::resolve::ResolveResult,
        fn_name: &str,
        param_idx: usize,
        expected: ParamMode,
    ) {
        let def_id = find_fn_def_id(resolved, fn_name);
        let modes = result
            .fn_param_modes
            .get(&def_id)
            .unwrap_or_else(|| panic!("no modes for function `{}`", fn_name));
        assert_eq!(
            modes[param_idx], expected,
            "param {} of `{}`: expected {:?}, got {:?}",
            param_idx, fn_name, expected, modes[param_idx]
        );
    }

    // ── Basic classification ────────────────────────────────────────────

    #[test]
    fn read_only_param_println() {
        let src = "fn greet(name: String) { println(name) }";
        let (result, resolved) = check_str(src);
        assert_param_mode(&result, &resolved, "greet", 0, ParamMode::Read);
    }

    #[test]
    fn own_via_return() {
        let src = "fn identity(s: String) -> String { s }";
        let (result, resolved) = check_str(src);
        assert_param_mode(&result, &resolved, "identity", 0, ParamMode::Own);
    }

    #[test]
    fn copy_type_always_read() {
        let src = "fn double(x: i32) -> i32 { x + x }";
        let (result, resolved) = check_str(src);
        assert_param_mode(&result, &resolved, "double", 0, ParamMode::Read);
    }

    #[test]
    fn own_via_struct_literal() {
        let src = "struct Box { val: String }
                    fn wrap(s: String) -> Box { Box { val: s } }";
        let (result, resolved) = check_str(src);
        assert_param_mode(&result, &resolved, "wrap", 0, ParamMode::Own);
    }

    // ── Mutate ──────────────────────────────────────────────────────────

    #[test]
    fn mutate_via_field_assign() {
        let src = "struct Foo { x: i32 }
                    fn f(var s: Foo) { s.x = 5; }";
        let (result, resolved) = check_str(src);
        assert_param_mode(&result, &resolved, "f", 0, ParamMode::Mutate);
    }

    // ── Transitive ──────────────────────────────────────────────────────

    #[test]
    fn transitive_read() {
        let src = "fn bar(x: String) { println(x) }
                    fn foo(x: String) { bar(x) }";
        let (result, resolved) = check_str(src);
        assert_param_mode(&result, &resolved, "bar", 0, ParamMode::Read);
        assert_param_mode(&result, &resolved, "foo", 0, ParamMode::Read);
    }

    #[test]
    fn transitive_own() {
        let src = "fn bar(x: String) -> String { x }
                    fn foo(x: String) { bar(x) }";
        let (result, resolved) = check_str(src);
        assert_param_mode(&result, &resolved, "bar", 0, ParamMode::Own);
        assert_param_mode(&result, &resolved, "foo", 0, ParamMode::Own);
    }

    // ── Mutual recursion ────────────────────────────────────────────────

    #[test]
    fn mutual_recursion_stays_read() {
        let src = "fn a(x: String) { b(x) }
                    fn b(x: String) { a(x) }";
        let (result, resolved) = check_str(src);
        assert_param_mode(&result, &resolved, "a", 0, ParamMode::Read);
        assert_param_mode(&result, &resolved, "b", 0, ParamMode::Read);
    }

    // ── Max mode wins ───────────────────────────────────────────────────

    #[test]
    fn max_mode_wins() {
        let src = "fn f(x: String) -> String { println(x); x }";
        let (result, resolved) = check_str(src);
        assert_param_mode(&result, &resolved, "f", 0, ParamMode::Own);
    }

    // ── Closure capture ─────────────────────────────────────────────────

    #[test]
    fn closure_capture_is_own() {
        let src = "fn f(x: String) { let c = || println(x); c() }";
        let (result, resolved) = check_str(src);
        assert_param_mode(&result, &resolved, "f", 0, ParamMode::Own);
    }

    // ── Declared modes respected ────────────────────────────────────────

    #[test]
    fn declared_ref_stays_read() {
        let src = "fn f(x: &String) { println(x) }";
        let (result, resolved) = check_str(src);
        assert_param_mode(&result, &resolved, "f", 0, ParamMode::Read);
    }

    #[test]
    fn declared_ref_mut_stays_mutate() {
        let src = "fn f(x: &var String) { println(x) }";
        let (result, resolved) = check_str(src);
        assert_param_mode(&result, &resolved, "f", 0, ParamMode::Mutate);
    }

    // ── Generic params → Own (conservative) ─────────────────────────────

    #[test]
    fn generic_param_always_own() {
        let src = "fn f<T>(x: T) -> T { x }";
        let (result, resolved) = check_str(src);
        assert_param_mode(&result, &resolved, "f", 0, ParamMode::Own);
    }

    // ── End-to-end with move checker ────────────────────────────────────

    #[test]
    fn e2e_read_param_no_move_error() {
        let src = "fn f(x: String) { println(x) }
                    fn main() { let s = \"hi\"; f(s); f(s) }";
        let parse_result = crate::parser::parse(src);
        assert!(!parse_result.has_errors());
        let resolved = crate::resolve::resolve(&parse_result.module);
        assert!(!resolved.has_errors());
        let typed = crate::types::check(&parse_result.module, &resolved);
        assert!(!typed.has_errors());
        let mode_result = check_modes(&parse_result.module, &resolved, &typed);
        let move_result =
            crate::moves::check_moves(&parse_result.module, &resolved, &typed, &mode_result);
        assert!(
            !move_result.has_errors(),
            "unexpected move errors: {:?}",
            move_result
                .diagnostics
                .iter()
                .map(crate::moves::display_diagnostic)
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn e2e_own_param_move_error() {
        let src = "fn f(x: String) -> String { x }
                    fn main() { let s = \"hi\"; f(s); f(s) }";
        let parse_result = crate::parser::parse(src);
        assert!(!parse_result.has_errors());
        let resolved = crate::resolve::resolve(&parse_result.module);
        assert!(!resolved.has_errors());
        let typed = crate::types::check(&parse_result.module, &resolved);
        assert!(!typed.has_errors());
        let mode_result = check_modes(&parse_result.module, &resolved, &typed);
        let move_result =
            crate::moves::check_moves(&parse_result.module, &resolved, &typed, &mode_result);
        assert!(
            move_result.has_errors(),
            "expected use-after-move error"
        );
    }

    // ── L2: mode inference disabled ─────────────────────────────────────

    #[test]
    fn l2_disables_mode_inference() {
        // At L2, fn greet(name: String) means Own — no auto-borrow
        let src = "level L2;
                    fn greet(name: String) { println(name); }";
        let (result, resolved) = check_str(src);
        assert_param_mode(&result, &resolved, "greet", 0, ParamMode::Own);
    }

    #[test]
    fn l2_ref_param_still_read() {
        // Explicitly declared &String stays Read even at L2
        let src = "level L2;
                    fn greet(name: &String) { println(name); }";
        let (result, resolved) = check_str(src);
        assert_param_mode(&result, &resolved, "greet", 0, ParamMode::Read);
    }

    #[test]
    fn l0_still_infers_read() {
        // Sanity: without L2, mode inference works normally
        let src = "fn greet(name: String) { println(name) }";
        let (result, resolved) = check_str(src);
        assert_param_mode(&result, &resolved, "greet", 0, ParamMode::Read);
    }

    // ── Self mode inference ──────────────────────────────────────────────

    fn assert_self_mode(
        result: &ModeCheckResult,
        resolved: &crate::resolve::ResolveResult,
        fn_name: &str,
        expected: ParamMode,
    ) {
        let def_id = find_fn_def_id(resolved, fn_name);
        let mode = result
            .fn_self_modes
            .get(&def_id)
            .unwrap_or_else(|| panic!("no self mode for method `{}`", fn_name));
        assert_eq!(
            *mode, expected,
            "self of `{}`: expected {:?}, got {:?}",
            fn_name, expected, mode
        );
    }

    #[test]
    fn self_inferred_read_field_access() {
        let src = "struct User { name: String }
                    impl User {
                        fn greet(self) { println(self.name) }
                    }";
        let (result, resolved) = check_str(src);
        assert_self_mode(&result, &resolved, "greet", ParamMode::Read);
    }

    #[test]
    fn self_inferred_own_return_field() {
        let src = "struct User { name: String }
                    impl User {
                        fn take_name(self) -> String { self.name }
                    }";
        let (result, resolved) = check_str(src);
        assert_self_mode(&result, &resolved, "take_name", ParamMode::Own);
    }

    #[test]
    fn self_inferred_own_return_self() {
        let src = "struct User { name: String }
                    impl User {
                        fn into_self(self) -> User { self }
                    }";
        let (result, resolved) = check_str(src);
        assert_self_mode(&result, &resolved, "into_self", ParamMode::Own);
    }

    #[test]
    fn self_inferred_mutate_field_assign() {
        let src = "struct Counter { count: i32 }
                    impl Counter {
                        fn increment(self) { self.count = self.count + 1; }
                    }";
        let (result, resolved) = check_str(src);
        assert_self_mode(&result, &resolved, "increment", ParamMode::Mutate);
    }

    #[test]
    fn self_ref_stays_locked_read() {
        let src = "struct User { name: String }
                    impl User {
                        fn greet(&self) { println(self.name) }
                    }";
        let (result, resolved) = check_str(src);
        assert_self_mode(&result, &resolved, "greet", ParamMode::Read);
    }

    #[test]
    fn self_ref_mut_stays_locked_mutate() {
        let src = "struct Counter { count: i32 }
                    impl Counter {
                        fn increment(&var self) { self.count = self.count + 1; }
                    }";
        let (result, resolved) = check_str(src);
        assert_self_mode(&result, &resolved, "increment", ParamMode::Mutate);
    }

    #[test]
    fn self_inferred_read_empty_body() {
        // Empty body — self not used, stays at Read
        let src = "struct Foo { x: i32 }
                    impl Foo {
                        fn noop(self) {}
                    }";
        let (result, resolved) = check_str(src);
        assert_self_mode(&result, &resolved, "noop", ParamMode::Read);
    }

    #[test]
    fn self_inferred_own_passed_to_own_fn() {
        // Passing self to a function that takes ownership
        let src = "struct User { name: String }
                    fn consume(u: User) -> User { u }
                    impl User {
                        fn transfer(self) { consume(self); }
                    }";
        let (result, resolved) = check_str(src);
        assert_self_mode(&result, &resolved, "transfer", ParamMode::Own);
    }

    #[test]
    fn e2e_self_read_no_move() {
        // Method with self inferred as Read — caller can reuse
        let src = "struct User { name: String }
                    impl User {
                        fn greet(self) { println(self.name) }
                    }
                    fn main() {
                        let u = User { name: \"Alice\" };
                        u.greet();
                        u.greet();
                    }";
        let parse_result = crate::parser::parse(src);
        assert!(!parse_result.has_errors());
        let resolved = crate::resolve::resolve(&parse_result.module);
        assert!(!resolved.has_errors());
        let typed = crate::types::check(&parse_result.module, &resolved);
        assert!(!typed.has_errors());
        let mode_result = check_modes(&parse_result.module, &resolved, &typed);
        let move_result =
            crate::moves::check_moves(&parse_result.module, &resolved, &typed, &mode_result);
        assert!(
            !move_result.has_errors(),
            "unexpected move errors: {:?}",
            move_result
                .diagnostics
                .iter()
                .map(crate::moves::display_diagnostic)
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn e2e_self_own_move_error() {
        // Method with self inferred as Own — caller cannot reuse
        let src = "struct User { name: String }
                    impl User {
                        fn take_name(self) -> String { self.name }
                    }
                    fn main() {
                        let u = User { name: \"Alice\" };
                        u.take_name();
                        u.take_name();
                    }";
        let parse_result = crate::parser::parse(src);
        assert!(!parse_result.has_errors());
        let resolved = crate::resolve::resolve(&parse_result.module);
        assert!(!resolved.has_errors());
        let typed = crate::types::check(&parse_result.module, &resolved);
        assert!(!typed.has_errors());
        let mode_result = check_modes(&parse_result.module, &resolved, &typed);
        let move_result =
            crate::moves::check_moves(&parse_result.module, &resolved, &typed, &mode_result);
        assert!(
            move_result.has_errors(),
            "expected use-after-move error"
        );
    }
}
