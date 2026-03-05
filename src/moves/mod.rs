use std::collections::{HashMap, HashSet};

use crate::common::{NodeId, Span};
use crate::modes::{ModeCheckResult, ParamMode};
use crate::parser::ast::*;
use crate::resolve::{DefId, Definition, ResolveResult};
use crate::types::TypeCheckResult;

// ── Variable state model ────────────────────────────────────────────────────

#[derive(Debug, Clone, PartialEq, Eq)]
enum VarState {
    Live,
    Moved { span: Span, node_id: NodeId },
    Uninitialized,
    /// Some fields moved, others still live. Sparse: absent field = Live.
    PartiallyMoved { fields: HashMap<String, VarState> },
}

type MoveEnv = HashMap<DefId, VarState>;

// ── Flow control ────────────────────────────────────────────────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Flow {
    Normal,
    Diverged,
}

// ── Diagnostics ─────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub struct MoveDiagnostic {
    pub span: Span,
    pub kind: MoveDiagnosticKind,
}

#[derive(Debug, Clone)]
pub enum MoveDiagnosticKind {
    UseAfterMove {
        name: String,
        moved_at: Span,
        moved_into: Option<String>,
        help: Option<String>,
    },
    UseBeforeInit { name: String },
    MoveInLoop { name: String, help: Option<String> },
    UseAfterPartialMove {
        name: String,
        moved_fields: Vec<(String, Span)>,
    },
}

pub struct MoveCheckResult {
    pub diagnostics: Vec<MoveDiagnostic>,
}

impl MoveCheckResult {
    pub fn has_errors(&self) -> bool {
        !self.diagnostics.is_empty()
    }
}

// ── Use-site context for reorder detection ──────────────────────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum UseContext {
    FieldRead,
}

// ── MoveChecker ─────────────────────────────────────────────────────────────

struct MoveChecker<'a> {
    resolutions: &'a HashMap<NodeId, DefId>,
    definitions: &'a HashMap<DefId, Definition>,
    non_copy_nodes: &'a HashSet<NodeId>,
    method_resolutions: &'a HashMap<NodeId, DefId>,
    fn_self_params: &'a HashMap<DefId, SelfParam>,
    typed: &'a TypeCheckResult,
    mode_result: &'a ModeCheckResult,
    env: MoveEnv,
    diagnostics: Vec<MoveDiagnostic>,

    /// Callee name, set before recursing into call args so check_move can record it.
    pending_move_target: Option<String>,
    /// Callee DefId + arg index, set alongside pending_move_target.
    pending_callee_info: Option<(DefId, usize)>,
    /// Use-site context, set before recursing into sub-expressions (e.g. field reads).
    pending_use_context: Option<UseContext>,
    /// Records which function consumed each variable (set on Live→Moved).
    move_targets: HashMap<DefId, String>,
    /// Records (callee_def_id, arg_index) per moved variable for body analysis.
    move_callee_info: HashMap<DefId, (DefId, usize)>,
    /// Map from function DefId to its AST, for callee body analysis.
    fn_body_map: HashMap<DefId, &'a FnDef>,
    /// Stdlib function DefIds for builtin detection (print, println, etc.).
    stdlib_functions: &'a HashMap<&'static str, DefId>,
    /// Non-copy nodes whose type implements Clone.
    cloneable_nodes: &'a HashSet<NodeId>,
    /// For non-copy non-clone nodes, a note like "`Session` does not implement `Clone`".
    non_clone_notes: &'a HashMap<NodeId, String>,
}

impl<'a> MoveChecker<'a> {
    fn new(
        resolved: &'a ResolveResult,
        typed: &'a TypeCheckResult,
        mode_result: &'a ModeCheckResult,
    ) -> Self {
        Self {
            resolutions: &resolved.resolutions,
            definitions: &resolved.definitions,
            non_copy_nodes: &typed.non_copy_nodes,
            method_resolutions: &typed.method_resolutions,
            fn_self_params: &typed.fn_self_params,
            typed,
            mode_result,
            env: MoveEnv::new(),
            diagnostics: Vec::new(),
            pending_move_target: None,
            pending_callee_info: None,
            pending_use_context: None,
            move_targets: HashMap::new(),
            move_callee_info: HashMap::new(),
            fn_body_map: HashMap::new(),
            stdlib_functions: &resolved.stdlib.functions,
            cloneable_nodes: &typed.cloneable_nodes,
            non_clone_notes: &typed.non_clone_notes,
        }
    }

    fn emit(&mut self, span: Span, kind: MoveDiagnosticKind) {
        self.diagnostics.push(MoveDiagnostic { span, kind });
    }

    // ── Core operations ─────────────────────────────────────────────────

    /// Consume a value: Live → Moved. Reports use-after-move/use-before-init.
    fn check_move(&mut self, node_id: NodeId, span: Span) {
        let def_id = match self.resolutions.get(&node_id) {
            Some(&id) => id,
            None => return,
        };

        // Only track locals and self params
        let name = match self.definitions.get(&def_id) {
            Some(Definition::Local { name, .. }) => name.clone(),
            Some(Definition::SelfParam { .. }) => "self".to_string(),
            _ => return,
        };

        if !self.non_copy_nodes.contains(&node_id) {
            return;
        }

        match self.env.get(&def_id) {
            Some(VarState::Live) => {
                self.env.insert(def_id, VarState::Moved { span, node_id });
                if let Some(name) = self.pending_move_target.clone() {
                    self.move_targets.insert(def_id, name);
                }
                if let Some(info) = self.pending_callee_info {
                    self.move_callee_info.insert(def_id, info);
                }
            }
            Some(VarState::Moved { span: moved_at, node_id: moved_node_id }) => {
                let moved_at = *moved_at;
                let moved_node_id = *moved_node_id;
                let moved_into = self.move_targets.get(&def_id).cloned();
                let is_read_only = self.pending_use_context.take().is_some();
                let help = self.compute_help(&name, def_id, moved_node_id, is_read_only);
                self.emit(span, MoveDiagnosticKind::UseAfterMove { name, moved_at, moved_into, help });
            }
            Some(VarState::PartiallyMoved { fields }) => {
                // Whole-struct use after partial move
                let moved_fields: Vec<(String, Span)> = fields.iter()
                    .filter_map(|(fname, fstate)| {
                        if let VarState::Moved { span, .. } = fstate {
                            Some((fname.clone(), *span))
                        } else {
                            None
                        }
                    })
                    .collect();
                self.emit(span, MoveDiagnosticKind::UseAfterPartialMove {
                    name, moved_fields,
                });
            }
            Some(VarState::Uninitialized) => {
                self.emit(span, MoveDiagnosticKind::UseBeforeInit { name });
            }
            None => {} // not tracked (e.g. module-level item)
        }
    }

    /// Read without consuming: checks state is Live but doesn't transition.
    fn check_use(&mut self, node_id: NodeId, span: Span) {
        let def_id = match self.resolutions.get(&node_id) {
            Some(&id) => id,
            None => return,
        };

        let name = match self.definitions.get(&def_id) {
            Some(Definition::Local { name, .. }) => name.clone(),
            Some(Definition::SelfParam { .. }) => "self".to_string(),
            _ => return,
        };

        match self.env.get(&def_id) {
            Some(VarState::Live) | None => {}
            Some(VarState::Moved { span: moved_at, node_id: moved_node_id }) => {
                let moved_at = *moved_at;
                let moved_node_id = *moved_node_id;
                let moved_into = self.move_targets.get(&def_id).cloned();
                let help = self.compute_help(&name, def_id, moved_node_id, true);
                self.emit(span, MoveDiagnosticKind::UseAfterMove { name, moved_at, moved_into, help });
            }
            Some(VarState::PartiallyMoved { fields }) => {
                // &self method call or other read on partially-moved struct — error
                let moved_fields: Vec<(String, Span)> = fields.iter()
                    .filter_map(|(fname, fstate)| {
                        if let VarState::Moved { span, .. } = fstate {
                            Some((fname.clone(), *span))
                        } else {
                            None
                        }
                    })
                    .collect();
                self.emit(span, MoveDiagnosticKind::UseAfterPartialMove {
                    name, moved_fields,
                });
            }
            Some(VarState::Uninitialized) => {
                self.emit(span, MoveDiagnosticKind::UseBeforeInit { name });
            }
        }
    }

    /// Check if the callee's param at `index` is a reference type (&T or &var T),
    /// or has an inferred mode of Read or Mutate (auto-borrow).
    fn is_borrow_param(&self, callee_def_id: DefId, index: usize) -> bool {
        // Check declared type first
        if let Some(sig) = self.typed.fn_sigs.get(&callee_def_id) {
            if let Some(&param_ty_id) = sig.param_types.get(index) {
                if matches!(
                    self.typed.get_type(param_ty_id),
                    crate::types::Type::Ref(_) | crate::types::Type::RefMut(_)
                ) {
                    return true;
                }
            }
        }
        // Check inferred mode
        if let Some(modes) = self.mode_result.fn_param_modes.get(&callee_def_id) {
            if let Some(&mode) = modes.get(index) {
                return matches!(mode, ParamMode::Read | ParamMode::Mutate);
            }
        }
        false
    }

    /// Check an expression in borrow context: verify it's accessible without recording a move.
    /// Used for method receivers with &self/&var self and arguments with &T/&var T types.
    fn check_borrow_expr(&mut self, expr: &Spanned<Expr>) {
        match &expr.node {
            Expr::Path(_) => {
                self.check_use(expr.id, expr.span);
            }
            Expr::Unary { op, operand } if matches!(op.node, UnaryOp::Ref | UnaryOp::RefMut) => {
                self.check_use(operand.id, operand.span);
            }
            Expr::Field { object, field } => {
                // For `self.items` in borrow context: check parent is accessible
                // and specific field isn't already moved, WITHOUT recording a move.
                if let Expr::Path(path) = &object.node {
                    if path.len() == 1 {
                        if let Some(&def_id) = self.resolutions.get(&object.id) {
                            if matches!(
                                self.definitions.get(&def_id),
                                Some(Definition::Local { .. }) | Some(Definition::SelfParam { .. })
                            ) {
                                self.check_field_use(def_id, &field.name, expr.span);
                                return;
                            }
                        }
                    }
                }
                // Chained field access: recurse on parent in borrow context
                self.check_borrow_expr(object);
            }
            Expr::Index { object, index } => {
                // Indexing borrows the container
                self.check_borrow_expr(object);
                self.check_expr(index);
            }
            _ => {
                // Complex expressions (calls, etc.) — fall through to normal check
                self.check_expr(expr);
            }
        }
    }

    // ── Partial move: field-level state transitions ─────────────────────

    /// Move a single field out of a struct variable.
    /// Transitions: Live → PartiallyMoved, PartiallyMoved → (update field).
    fn check_field_move(&mut self, def_id: DefId, field_name: &str, node_id: NodeId, span: Span) {
        let var_name = self.def_id_name(def_id);

        match self.env.get(&def_id).cloned() {
            Some(VarState::Live) => {
                let mut fields = HashMap::new();
                fields.insert(field_name.to_string(), VarState::Moved { span, node_id });
                self.env.insert(def_id, VarState::PartiallyMoved { fields });
            }
            Some(VarState::PartiallyMoved { mut fields }) => {
                match fields.get(field_name) {
                    Some(VarState::Moved { span: moved_at, .. }) => {
                        let moved_at = *moved_at;
                        self.emit(span, MoveDiagnosticKind::UseAfterMove {
                            name: format!("{}.{}", var_name, field_name),
                            moved_at,
                            moved_into: None,
                            help: None,
                        });
                    }
                    _ => {
                        fields.insert(field_name.to_string(), VarState::Moved { span, node_id });
                        self.env.insert(def_id, VarState::PartiallyMoved { fields });
                    }
                }
            }
            Some(VarState::Moved { span: moved_at, node_id: moved_node_id }) => {
                let moved_into = self.move_targets.get(&def_id).cloned();
                // Field read is always a read-only context
                let help = self.compute_help(&var_name, def_id, moved_node_id, true);
                self.emit(span, MoveDiagnosticKind::UseAfterMove {
                    name: var_name, moved_at, moved_into, help,
                });
            }
            Some(VarState::Uninitialized) => {
                self.emit(span, MoveDiagnosticKind::UseBeforeInit { name: var_name });
            }
            None => {}
        }
    }

    /// Read-only check: verify a field is accessible without recording a move.
    /// Used in borrow contexts (e.g., `self.items.len()` where len takes &self).
    fn check_field_use(&mut self, def_id: DefId, field_name: &str, span: Span) {
        match self.env.get(&def_id) {
            Some(VarState::Live) | None => {} // OK
            Some(VarState::Moved { span: moved_at, node_id: _ }) => {
                let moved_at = *moved_at;
                let name = self.def_id_name(def_id);
                let moved_into = self.move_targets.get(&def_id).cloned();
                self.emit(span, MoveDiagnosticKind::UseAfterMove {
                    name, moved_at, moved_into, help: None,
                });
            }
            Some(VarState::PartiallyMoved { fields }) => {
                if let Some(VarState::Moved { span: moved_at, .. }) = fields.get(field_name) {
                    let moved_at = *moved_at;
                    let name = format!("{}.{}", self.def_id_name(def_id), field_name);
                    self.emit(span, MoveDiagnosticKind::UseAfterMove {
                        name, moved_at, moved_into: None, help: None,
                    });
                }
                // Field absent from map = still Live → OK
            }
            Some(VarState::Uninitialized) => {
                let name = self.def_id_name(def_id);
                self.emit(span, MoveDiagnosticKind::UseBeforeInit { name });
            }
        }
    }

    /// Re-initialize a single field (via assignment like `user.name = "new"`).
    /// If all tracked fields become Live, promote back to VarState::Live.
    fn reinit_field(&mut self, def_id: DefId, field_name: &str) {
        match self.env.get(&def_id).cloned() {
            Some(VarState::PartiallyMoved { mut fields }) => {
                fields.insert(field_name.to_string(), VarState::Live);
                // If all tracked fields are Live, promote to Live
                let all_live = fields.values().all(|s| matches!(s, VarState::Live));
                if all_live {
                    self.env.insert(def_id, VarState::Live);
                } else {
                    self.env.insert(def_id, VarState::PartiallyMoved { fields });
                }
            }
            _ => {
                // Live, Moved, Uninitialized — field assignment doesn't change
                // whole-struct state (type checker handles validity)
            }
        }
    }

    // ── Function body entry point ───────────────────────────────────────

    fn check_fn_body(&mut self, f: &FnDef) {
        self.env.clear();
        self.move_targets.clear();
        self.move_callee_info.clear();

        if let Some(sp) = &f.self_param {
            if let Some(&def_id) = self.resolutions.get(&sp.id).or_else(|| {
                // self param might not be in resolutions; look up by definition
                self.definitions.values().find_map(|d| {
                    if let Definition::SelfParam { def_id, span } = d {
                        if *span == sp.span {
                            Some(def_id)
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                })
            }) {
                self.env.insert(def_id, VarState::Live);
            }
        }

        for param in &f.params {
            self.introduce_pattern_bindings(&param.node.pattern, true);
        }

        if let Some(body) = &f.body {
            self.check_expr(body);
        }
    }

    /// Introduce bindings from a pattern into env.
    fn introduce_pattern_bindings(&mut self, pattern: &Spanned<Pattern>, has_value: bool) {
        match &pattern.node {
            Pattern::Binding { name, .. } => {
                if let Some(def_id) = self.find_local_def_id(&name.name, name.span) {
                    let state = if has_value {
                        VarState::Live
                    } else {
                        VarState::Uninitialized
                    };
                    self.env.insert(def_id, state);
                }
            }
            Pattern::Tuple(pats) => {
                for pat in pats {
                    self.introduce_pattern_bindings(pat, has_value);
                }
            }
            Pattern::Struct { fields, .. } => {
                for field in fields {
                    if let Some(inner) = &field.pattern {
                        self.introduce_pattern_bindings(inner, has_value);
                    } else {
                        // Shorthand: `Point { x }` — x is a binding
                        if let Some(def_id) =
                            self.find_local_def_id(&field.name.name, field.name.span)
                        {
                            let state = if has_value {
                                VarState::Live
                            } else {
                                VarState::Uninitialized
                            };
                            self.env.insert(def_id, state);
                        }
                    }
                }
            }
            Pattern::Variant { fields, .. } => {
                match fields {
                    VariantPatternFields::Named(fps) => {
                        for fp in fps {
                            if let Some(inner) = &fp.pattern {
                                self.introduce_pattern_bindings(inner, has_value);
                            } else {
                                if let Some(def_id) =
                                    self.find_local_def_id(&fp.name.name, fp.name.span)
                                {
                                    let state = if has_value {
                                        VarState::Live
                                    } else {
                                        VarState::Uninitialized
                                    };
                                    self.env.insert(def_id, state);
                                }
                            }
                        }
                    }
                    VariantPatternFields::Positional(pats) => {
                        for pat in pats {
                            self.introduce_pattern_bindings(pat, has_value);
                        }
                    }
                    VariantPatternFields::Unit => {}
                }
            }
            Pattern::Or(alts) => {
                for alt in alts {
                    self.introduce_pattern_bindings(alt, has_value);
                }
            }
            Pattern::Literal(_) | Pattern::Wildcard | Pattern::Error => {}
        }
    }

    fn find_local_def_id(&self, name: &str, span: Span) -> Option<DefId> {
        for def in self.definitions.values() {
            if let Definition::Local {
                def_id,
                name: n,
                span: s,
                ..
            } = def
            {
                if n == name && *s == span {
                    return Some(*def_id);
                }
            }
        }
        None
    }

    // ── Expression checking ─────────────────────────────────────────────

    fn check_expr(&mut self, expr: &Spanned<Expr>) -> Flow {
        match &expr.node {
            Expr::Literal(_) => Flow::Normal,

            Expr::Path(_) => {
                self.check_move(expr.id, expr.span);
                Flow::Normal
            }

            Expr::Call { callee, args } => {
                self.check_expr(callee);
                let callee_def_id = self.resolutions.get(&callee.id).copied();
                let callee_name = callee_def_id.and_then(|did| self.fn_def_name(did));
                for (i, arg) in args.iter().enumerate() {
                    // If callee's param is &T or &var T, treat as borrow (no move)
                    if let Some(did) = callee_def_id {
                        if self.is_borrow_param(did, i) {
                            self.check_borrow_expr(arg);
                            continue;
                        }
                    }
                    self.pending_move_target = callee_name.clone();
                    self.pending_callee_info = callee_def_id.map(|did| (did, i));
                    self.check_expr(arg);
                    self.pending_move_target = None;
                    self.pending_callee_info = None;
                }
                Flow::Normal
            }

            Expr::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                // Check receiver: use inferred self mode when available
                let method_def_id = self.method_resolutions.get(&expr.id);

                // Prefer inferred self mode, fall back to declared fn_self_params
                let is_borrow_receiver = method_def_id
                    .and_then(|&did| {
                        self.mode_result
                            .fn_self_modes
                            .get(&did)
                            .map(|mode| matches!(mode, ParamMode::Read | ParamMode::Mutate))
                    })
                    .unwrap_or_else(|| {
                        // Fallback to declared self param (stdlib methods)
                        method_def_id
                            .and_then(|&did| self.fn_self_params.get(&did))
                            .is_some_and(|sp| matches!(sp, SelfParam::Ref | SelfParam::RefMut))
                    });

                if is_borrow_receiver {
                    self.check_borrow_expr(receiver);
                } else {
                    self.pending_move_target = Some(method.name.clone());
                    self.pending_callee_info = method_def_id.map(|&did| (did, 0));
                    self.check_expr(receiver);
                    self.pending_move_target = None;
                    self.pending_callee_info = None;
                }

                let method_name = method_def_id.and_then(|&did| self.fn_def_name(did));
                for (i, arg) in args.iter().enumerate() {
                    // If method's param is &T or &var T, treat as borrow (no move)
                    // fn_sigs.param_types excludes self, so index i maps directly
                    if let Some(&did) = method_def_id {
                        if self.is_borrow_param(did, i) {
                            self.check_borrow_expr(arg);
                            continue;
                        }
                    }
                    self.pending_move_target = method_name.clone();
                    self.pending_callee_info = method_def_id.map(|&did| (did, i + 1)); // +1: arg 0 is self
                    self.check_expr(arg);
                    self.pending_move_target = None;
                    self.pending_callee_info = None;
                }
                Flow::Normal
            }

            Expr::Field { object, field } => {
                // Try to resolve to local.field for partial move tracking
                if let Expr::Path(path) = &object.node {
                    if path.len() == 1 {
                        if let Some(&def_id) = self.resolutions.get(&object.id) {
                            if matches!(
                                self.definitions.get(&def_id),
                                Some(Definition::Local { .. }) | Some(Definition::SelfParam { .. })
                            ) {
                                // Copy fields: just verify struct is accessible
                                if !self.non_copy_nodes.contains(&expr.id) {
                                    match self.env.get(&def_id) {
                                        Some(VarState::Moved { span, .. }) => {
                                            let span = *span;
                                            let name = self.def_id_name(def_id);
                                            let moved_into = self.move_targets.get(&def_id).cloned();
                                            self.emit(expr.span, MoveDiagnosticKind::UseAfterMove {
                                                name, moved_at: span, moved_into, help: None,
                                            });
                                        }
                                        Some(VarState::Uninitialized) => {
                                            let name = self.def_id_name(def_id);
                                            self.emit(expr.span, MoveDiagnosticKind::UseBeforeInit { name });
                                        }
                                        _ => {} // Live or PartiallyMoved — OK for copy fields
                                    }
                                    return Flow::Normal;
                                }
                                // Non-copy field: partial move
                                self.check_field_move(def_id, &field.name, expr.id, expr.span);
                                return Flow::Normal;
                            }
                        }
                    }
                }
                // Fallback: chained access or non-local — whole-object behavior
                self.pending_use_context = Some(UseContext::FieldRead);
                self.check_expr(object);
                self.pending_use_context = None;
                Flow::Normal
            }

            Expr::Index { object, index } => {
                self.check_borrow_expr(object); // borrow the container
                self.check_expr(index);
                Flow::Normal
            }

            Expr::StructLiteral { fields, rest, .. } => {
                for field in fields {
                    self.check_expr(&field.value);
                }
                if let Some(rest_expr) = rest {
                    self.check_expr(rest_expr);
                }
                Flow::Normal
            }

            Expr::Tuple(elems) => {
                for elem in elems {
                    self.check_expr(elem);
                }
                Flow::Normal
            }

            Expr::Binary { left, right, .. } => {
                // Binary operators borrow their operands:
                // - Arithmetic ops work on copy types (borrow vs move irrelevant)
                // - Comparison ops (==, !=, <, etc.) only read both sides
                self.check_borrow_expr(left);
                self.check_borrow_expr(right);
                Flow::Normal
            }

            Expr::Unary { op, operand } => {
                match op.node {
                    UnaryOp::Ref | UnaryOp::RefMut => {}
                    UnaryOp::Neg | UnaryOp::Not => {
                        self.check_expr(operand);
                    }
                }
                Flow::Normal
            }

            Expr::Return(val) => {
                if let Some(v) = val {
                    self.check_expr(v);
                }
                Flow::Diverged
            }

            Expr::Break(val) => {
                if let Some(v) = val {
                    self.check_expr(v);
                }
                Flow::Diverged
            }

            Expr::Continue => Flow::Diverged,

            Expr::Raise(inner) => {
                self.check_expr(inner);
                Flow::Diverged
            }

            Expr::Block(block) => self.check_block(block),

            Expr::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.check_expr(condition);
                self.check_if(then_branch, else_branch.as_deref())
            }

            Expr::Match { scrutinee, arms } => {
                self.check_expr(scrutinee);
                self.check_match(arms)
            }

            Expr::Loop { body } => {
                self.check_loop_body(None, body);
                Flow::Normal
            }

            Expr::While { condition, body } => {
                self.check_loop_body(Some(condition), body);
                Flow::Normal
            }

            Expr::For {
                pattern,
                iterable,
                body,
            } => {
                self.check_expr(iterable);
                self.check_for_loop(pattern, body);
                Flow::Normal
            }

            Expr::Closure { body, .. } => {
                // Outer locals referenced in body are captured by move.
                // The standard check_expr/check_move logic handles this:
                // when we walk the closure body and encounter a Path resolving
                // to an outer local, check_move will transition it to Moved.
                self.check_expr(body);
                Flow::Normal
            }

            Expr::Interpolation(parts) => {
                for part in parts {
                    self.check_expr(part);
                }
                Flow::Normal
            }

            Expr::Range { start, end } => {
                self.check_expr(start);
                self.check_expr(end);
                Flow::Normal
            }

            Expr::Cast { expr, .. }
            | Expr::Try(expr)
            | Expr::Propagate(expr) => self.check_expr(expr),

            Expr::Await(expr) | Expr::AwaitBlocking(expr) => {
                self.check_expr(expr);
                Flow::Normal
            }

            Expr::Error => Flow::Normal,
        }
    }

    // ── Statement checking ──────────────────────────────────────────────

    fn check_stmt(&mut self, stmt: &Spanned<Stmt>) -> Flow {
        match &stmt.node {
            Stmt::Let(binding) => {
                self.check_expr(&binding.value);
                self.introduce_pattern_bindings(&binding.pattern, true);
                Flow::Normal
            }

            Stmt::Var(binding) => {
                let has_value = if let Some(val) = &binding.value {
                    self.check_expr(val);
                    true
                } else {
                    false
                };
                self.introduce_pattern_bindings(&binding.pattern, has_value);
                Flow::Normal
            }

            Stmt::Assign(a) => {
                self.check_expr(&a.value);
                // If target is a local path, re-init it (the type checker already
                // ensures only var bindings can be reassigned)
                if let Expr::Path(path) = &a.target.node {
                    if path.len() == 1 {
                        if let Some(&def_id) = self.resolutions.get(&a.target.id) {
                            if matches!(
                                self.definitions.get(&def_id),
                                Some(Definition::Local { .. })
                            ) {
                                self.env.insert(def_id, VarState::Live);
                            }
                        }
                    }
                } else if let Expr::Field { object, field } = &a.target.node {
                    // Field assignment: set field to Live in PartiallyMoved map
                    if let Expr::Path(path) = &object.node {
                        if path.len() == 1 {
                            if let Some(&def_id) = self.resolutions.get(&object.id) {
                                if matches!(
                                    self.definitions.get(&def_id),
                                    Some(Definition::Local { .. })
                                ) {
                                    self.reinit_field(def_id, &field.name);
                                }
                            }
                        }
                    }
                }
                Flow::Normal
            }

            Stmt::AssignOp(a) => {
                // target is read (not consumed), value is moved
                if let Expr::Path(_) = &a.target.node {
                    self.check_use(a.target.id, a.target.span);
                }
                self.check_expr(&a.value);
                Flow::Normal
            }

            Stmt::Expr(e) => self.check_expr(e),

            Stmt::Error => Flow::Normal,
        }
    }

    // ── Block checking ──────────────────────────────────────────────────

    fn check_block(&mut self, block: &Block) -> Flow {
        for stmt in &block.stmts {
            let flow = self.check_stmt(stmt);
            if flow == Flow::Diverged {
                return Flow::Diverged;
            }
        }
        if let Some(tail) = &block.tail_expr {
            return self.check_expr(tail);
        }
        Flow::Normal
    }

    // ── Branch/merge (Phase 2 stubs → filled in next task) ──────────────

    fn check_if(
        &mut self,
        then_branch: &Spanned<Expr>,
        else_branch: Option<&Spanned<Expr>>,
    ) -> Flow {
        let pre_env = self.env.clone();

        let then_flow = self.check_expr(then_branch);
        let then_env = self.env.clone();

        self.env = pre_env.clone();

        let (else_env, else_flow) = if let Some(el) = else_branch {
            let flow = self.check_expr(el);
            (self.env.clone(), flow)
        } else {
            (pre_env, Flow::Normal)
        };

        // Merge
        match (then_flow, else_flow) {
            (Flow::Diverged, Flow::Diverged) => {
                // Both diverge — env doesn't matter, but keep something reasonable
                Flow::Diverged
            }
            (Flow::Diverged, Flow::Normal) => {
                self.env = else_env;
                Flow::Normal
            }
            (Flow::Normal, Flow::Diverged) => {
                self.env = then_env;
                Flow::Normal
            }
            (Flow::Normal, Flow::Normal) => {
                self.env = Self::merge_envs(&then_env, &else_env);
                Flow::Normal
            }
        }
    }

    fn check_match(&mut self, arms: &[MatchArm]) -> Flow {
        let pre_env = self.env.clone();
        let mut arm_results: Vec<(MoveEnv, Flow)> = Vec::new();

        for arm in arms {
            self.env = pre_env.clone();
            self.introduce_pattern_bindings(&arm.pattern, true);
            if let Some(guard) = &arm.guard {
                self.check_expr(guard);
            }
            let flow = self.check_expr(&arm.body);
            arm_results.push((self.env.clone(), flow));
        }

        let non_diverged: Vec<&MoveEnv> = arm_results
            .iter()
            .filter(|(_, f)| *f == Flow::Normal)
            .map(|(env, _)| env)
            .collect();

        if non_diverged.is_empty() {
            // All arms diverge
            Flow::Diverged
        } else {
            self.env = non_diverged
                .iter()
                .skip(1)
                .fold(non_diverged[0].clone(), |acc, env| {
                    Self::merge_envs(&acc, env)
                });
            Flow::Normal
        }
    }

    fn merge_envs(a: &MoveEnv, b: &MoveEnv) -> MoveEnv {
        let mut result = a.clone();
        for (def_id, b_state) in b {
            let merged = match (result.get(def_id), b_state) {
                // ANY branch Moved → Moved (take first moved span+node_id)
                (Some(VarState::Moved { span, node_id }), _) => VarState::Moved { span: *span, node_id: *node_id },
                (_, VarState::Moved { span, node_id }) => VarState::Moved { span: *span, node_id: *node_id },
                // ANY branch Uninitialized → Uninitialized
                (Some(VarState::Uninitialized), _) | (_, VarState::Uninitialized) => {
                    VarState::Uninitialized
                }
                // PartiallyMoved + PartiallyMoved → union field maps
                (Some(VarState::PartiallyMoved { fields: a_fields }), VarState::PartiallyMoved { fields: b_fields }) => {
                    let mut merged_fields = a_fields.clone();
                    for (fname, b_fstate) in b_fields {
                        match (merged_fields.get(fname), b_fstate) {
                            // Moved in either → Moved
                            (Some(VarState::Moved { span, node_id }), _) => {
                                merged_fields.insert(fname.clone(), VarState::Moved { span: *span, node_id: *node_id });
                            }
                            (_, VarState::Moved { span, node_id }) => {
                                merged_fields.insert(fname.clone(), VarState::Moved { span: *span, node_id: *node_id });
                            }
                            // Both Live or absent → Live (no entry needed since absent = Live)
                            _ => {}
                        }
                    }
                    VarState::PartiallyMoved { fields: merged_fields }
                }
                // Live + PartiallyMoved → PartiallyMoved (conservative)
                (Some(VarState::Live), VarState::PartiallyMoved { fields }) => {
                    VarState::PartiallyMoved { fields: fields.clone() }
                }
                (Some(VarState::PartiallyMoved { fields }), VarState::Live) => {
                    VarState::PartiallyMoved { fields: fields.clone() }
                }
                // ALL branches Live → Live
                (Some(VarState::Live), VarState::Live) => VarState::Live,
                // Not in a → use b's state
                (None, state) => state.clone(),
            };
            result.insert(*def_id, merged);
        }
        result
    }

    // ── Loop handling ───────────────────────────────────────────────────

    fn check_loop_body(
        &mut self,
        condition: Option<&Spanned<Expr>>,
        body: &Spanned<Expr>,
    ) {
        let pre_loop = self.env.clone();

        if let Some(cond) = condition {
            self.check_expr(cond);
        }

        self.check_expr(body);

        // Check for moves in loop: Live pre-loop but Moved/PartiallyMoved post-body
        for (def_id, pre_state) in &pre_loop {
            if *pre_state == VarState::Live {
                match self.env.get(def_id) {
                    Some(VarState::Moved { span, node_id }) => {
                        let span = *span;
                        let node_id = *node_id;
                        let name = self.def_id_name(*def_id);
                        let help = self.loop_help(&name, node_id);
                        self.emit(span, MoveDiagnosticKind::MoveInLoop { name, help });
                    }
                    Some(VarState::PartiallyMoved { fields }) => {
                        // Find first moved field for the diagnostic
                        for (fname, fstate) in fields {
                            if let VarState::Moved { span, node_id } = fstate {
                                let name = format!("{}.{}", self.def_id_name(*def_id), fname);
                                let help = self.loop_help(&name, *node_id);
                                self.emit(*span, MoveDiagnosticKind::MoveInLoop { name, help });
                                break;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        // Merge: post-body with pre-loop (loop may not execute)
        self.env = Self::merge_envs(&self.env, &pre_loop);
    }

    fn check_for_loop(
        &mut self,
        pattern: &Spanned<Pattern>,
        body: &Spanned<Expr>,
    ) {
        let pre_loop = self.env.clone();

        self.introduce_pattern_bindings(pattern, true);
        self.check_expr(body);

        // Check for moves in loop
        for (def_id, pre_state) in &pre_loop {
            if *pre_state == VarState::Live {
                match self.env.get(def_id) {
                    Some(VarState::Moved { span, node_id }) => {
                        let span = *span;
                        let node_id = *node_id;
                        let name = self.def_id_name(*def_id);
                        let help = self.loop_help(&name, node_id);
                        self.emit(span, MoveDiagnosticKind::MoveInLoop { name, help });
                    }
                    Some(VarState::PartiallyMoved { fields }) => {
                        for (fname, fstate) in fields {
                            if let VarState::Moved { span, node_id } = fstate {
                                let name = format!("{}.{}", self.def_id_name(*def_id), fname);
                                let help = self.loop_help(&name, *node_id);
                                self.emit(*span, MoveDiagnosticKind::MoveInLoop { name, help });
                                break;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        self.env = Self::merge_envs(&self.env, &pre_loop);
    }

    // ── Helpers ──────────────────────────────────────────────────────────

    fn def_id_name(&self, def_id: DefId) -> String {
        match self.definitions.get(&def_id) {
            Some(Definition::Local { name, .. }) => name.clone(),
            Some(Definition::SelfParam { .. }) => "self".to_string(),
            _ => "<unknown>".to_string(),
        }
    }

    /// Returns the name if this DefId refers to a function definition.
    fn fn_def_name(&self, def_id: DefId) -> Option<String> {
        match self.definitions.get(&def_id) {
            Some(Definition::Fn { name, .. }) => Some(name.clone()),
            _ => None,
        }
    }

    /// Find a function's DefId by matching name+span against definitions.
    fn find_fn_def_id(&self, name: &str, span: Span) -> Option<DefId> {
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

    /// Build the fn_body_map from the module's items.
    fn build_fn_body_map(&mut self, module: &'a Module) {
        for item in &module.items {
            match &item.node {
                Item::Fn(f) => {
                    if let Some(did) = self.find_fn_def_id(&f.name.name, f.name.span) {
                        self.fn_body_map.insert(did, f);
                    }
                }
                Item::Impl(i) => {
                    for method in &i.methods {
                        if let Some(did) =
                            self.find_fn_def_id(&method.node.name.name, method.node.name.span)
                        {
                            self.fn_body_map.insert(did, &method.node);
                        }
                    }
                }
                Item::Trait(t) => {
                    for method in &t.methods {
                        if method.node.body.is_some() {
                            if let Some(did) =
                                self.find_fn_def_id(&method.node.name.name, method.node.name.span)
                            {
                                self.fn_body_map.insert(did, &method.node);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    /// Check if a function parameter is moved (consumed) in the callee's body.
    /// Reuses the move checker itself: run check_fn_body on the callee,
    /// then check if the param ends up in Moved state.
    fn is_param_moved_in_body(&self, fn_def: &FnDef, param_index: usize) -> bool {
        if param_index >= fn_def.params.len() {
            return true; // out of bounds → assume moved (conservative)
        }

        let param = &fn_def.params[param_index];
        let param_name = match &param.node.pattern.node {
            Pattern::Binding { name, .. } => (name.name.clone(), name.span),
            _ => return true, // complex pattern → assume moved
        };

        // Find the param's DefId
        let param_def_id = match self.find_local_def_id(&param_name.0, param_name.1) {
            Some(did) => did,
            None => return true,
        };

        // Check if this param's type is copy — if so, it's never moved
        if !self.non_copy_nodes.contains(&param.node.pattern.id) {
            return false;
        }

        // Run a mini move-check on the callee body
        let mut mini = MoveChecker {
            resolutions: self.resolutions,
            definitions: self.definitions,
            non_copy_nodes: self.non_copy_nodes,
            method_resolutions: self.method_resolutions,
            fn_self_params: self.fn_self_params,
            typed: self.typed,
            mode_result: self.mode_result,
            env: MoveEnv::new(),
            diagnostics: Vec::new(),
            pending_move_target: None,
            pending_callee_info: None,
            pending_use_context: None,
            move_targets: HashMap::new(),
            move_callee_info: HashMap::new(),
            fn_body_map: HashMap::new(),
            stdlib_functions: self.stdlib_functions,
            cloneable_nodes: self.cloneable_nodes,
            non_clone_notes: self.non_clone_notes,
        };
        mini.check_fn_body(fn_def);

        // If the param ended up Moved or PartiallyMoved, the callee genuinely moves it
        matches!(
            mini.env.get(&param_def_id),
            Some(VarState::Moved { .. } | VarState::PartiallyMoved { .. })
        )
    }

    fn is_builtin_read_only(&self, def_id: DefId) -> bool {
        self.stdlib_functions.get("print") == Some(&def_id)
            || self.stdlib_functions.get("println") == Some(&def_id)
    }

    /// Priority 1: Check if the callee only reads the param → suggest borrow.
    fn try_borrow_suggestion(&self, var_def_id: DefId) -> Option<String> {
        let &(callee_did, arg_index) = self.move_callee_info.get(&var_def_id)?;

        // Builtins are always read-only (but they shouldn't cause moves)
        if self.is_builtin_read_only(callee_did) {
            return None;
        }

        let fn_def = self.fn_body_map.get(&callee_did)?;
        let callee_name = self.fn_def_name(callee_did)?;

        if !self.is_param_moved_in_body(fn_def, arg_index) {
            let param_name = fn_def
                .params
                .get(arg_index)
                .and_then(|p| match &p.node.pattern.node {
                    Pattern::Binding { name, .. } => Some(name.name.clone()),
                    _ => None,
                })
                .unwrap_or_else(|| "value".to_string());
            Some(format!(
                "`{}` only reads `{}` — consider changing it to accept a reference",
                callee_name, param_name
            ))
        } else {
            None
        }
    }

    /// Compute a help suggestion for a use-after-move error.
    /// 4-priority decision tree: borrow → reorder → clone → restructure.
    fn compute_help(
        &self,
        var_name: &str,
        var_def_id: DefId,
        moved_node_id: NodeId,
        is_read_only_use: bool,
    ) -> Option<String> {
        // Priority 1: callee only reads → borrow
        if let Some(help) = self.try_borrow_suggestion(var_def_id) {
            return Some(help);
        }

        // Priority 2: use site is read-only → reorder
        if is_read_only_use {
            let moved_into = self.move_targets.get(&var_def_id);
            return Some(match moved_into {
                Some(callee) => format!(
                    "`{}` is only read here — consider moving this before `{}`",
                    var_name, callee
                ),
                None => format!(
                    "`{}` is only read here — consider reordering before the move",
                    var_name
                ),
            });
        }

        // Priority 3: type is Clone → clone
        if self.cloneable_nodes.contains(&moved_node_id) {
            return Some(format!("consider using `{}.clone()`", var_name));
        }

        // Priority 4: not Clone → explain why + restructure advice
        if let Some(note) = self.non_clone_notes.get(&moved_node_id) {
            return Some(format!(
                "{} — consider restructuring to avoid needing `{}` after the move",
                note, var_name
            ));
        }

        None
    }

    /// Compute a help suggestion for a move-in-loop error.
    fn loop_help(&self, var_name: &str, moved_node_id: NodeId) -> Option<String> {
        if self.cloneable_nodes.contains(&moved_node_id) {
            Some(format!(
                "consider using `{}.clone()` inside the loop",
                var_name
            ))
        } else if let Some(note) = self.non_clone_notes.get(&moved_node_id) {
            Some(format!(
                "{} — consider restructuring to avoid moving `{}` in the loop",
                note, var_name
            ))
        } else {
            None
        }
    }
}

// ── Public API ──────────────────────────────────────────────────────────────

pub fn check_moves(
    module: &Module,
    resolved: &ResolveResult,
    typed: &TypeCheckResult,
    mode_result: &ModeCheckResult,
) -> MoveCheckResult {
    let mut checker = MoveChecker::new(resolved, typed, mode_result);
    checker.build_fn_body_map(module);

    // Check top-level functions
    for item in &module.items {
        match &item.node {
            Item::Fn(f) => checker.check_fn_body(f),
            Item::Impl(i) => {
                for method in &i.methods {
                    checker.check_fn_body(&method.node);
                }
            }
            Item::Trait(t) => {
                for method in &t.methods {
                    if method.node.body.is_some() {
                        checker.check_fn_body(&method.node);
                    }
                }
            }
            _ => {}
        }
    }

    MoveCheckResult {
        diagnostics: checker.diagnostics,
    }
}

pub fn display_diagnostic(diag: &MoveDiagnostic) -> String {
    match &diag.kind {
        MoveDiagnosticKind::UseAfterMove {
            name, moved_into, ..
        } => match moved_into {
            Some(target) => format!("use of moved value `{}` (moved into `{}`)", name, target),
            None => format!("use of moved value `{}`", name),
        },
        MoveDiagnosticKind::UseBeforeInit { name } => {
            format!("use of possibly uninitialized variable `{}`", name)
        }
        MoveDiagnosticKind::MoveInLoop { name, .. } => {
            format!("value `{}` moved in previous iteration of loop", name)
        }
        MoveDiagnosticKind::UseAfterPartialMove { name, moved_fields } => {
            let field_list: Vec<String> = moved_fields.iter()
                .map(|(f, _)| format!("`{}`", f))
                .collect();
            format!(
                "use of partially moved value `{}` (field {} already moved)",
                name,
                field_list.join(", ")
            )
        }
    }
}

// ── Tests ───────────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;

    fn check_str(source: &str) -> MoveCheckResult {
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
        assert!(
            !typed.has_errors(),
            "type errors: {:?}",
            typed.diagnostics
        );
        let mode_result = crate::modes::check_modes(&parse_result.module, &resolved, &typed);
        check_moves(&parse_result.module, &resolved, &typed, &mode_result)
    }

    fn assert_no_errors(result: &MoveCheckResult) {
        assert!(
            result.diagnostics.is_empty(),
            "unexpected move errors: {:?}",
            result.diagnostics
        );
    }

    fn assert_has_error(result: &MoveCheckResult, expected: &str) {
        let found = result.diagnostics.iter().any(|d| {
            let msg = display_diagnostic(d);
            msg.contains(expected)
        });
        assert!(
            found,
            "expected error containing '{}', got: {:?}",
            expected,
            result.diagnostics.iter().map(display_diagnostic).collect::<Vec<_>>()
        );
    }

    // ── Phase 1: Core moves ─────────────────────────────────────────────

    #[test]
    fn copy_types_reusable() {
        let r = check_str(
            "fn f(x: i32, y: bool) {
                let a = x;
                let b = x;
                let c = y;
                let d = y;
            }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn use_after_move_struct() {
        let r = check_str(
            "struct Foo { x: i32 }
             fn f() {
                let a = Foo { x: 1 };
                let b = a;
                let c = a;
             }",
        );
        assert_has_error(&r, "use of moved value `a`");
    }

    #[test]
    fn use_after_move_string() {
        let r = check_str(
            "fn f(s: String) {
                let a = s;
                let b = s;
             }",
        );
        assert_has_error(&r, "use of moved value `s`");
    }

    #[test]
    fn use_after_move_fn_call() {
        let r = check_str(
            "fn consume(s: String) -> String { s }
             fn f(s: String) {
                consume(s);
                consume(s);
             }",
        );
        assert_has_error(&r, "use of moved value `s`");
    }

    #[test]
    fn use_before_init() {
        let r = check_str(
            "fn consume(s: String) {}
             fn f() {
                var x: String;
                consume(x);
             }",
        );
        assert_has_error(&r, "use of possibly uninitialized variable `x`");
    }

    #[test]
    fn reinit_via_var_assignment() {
        let r = check_str(
            "struct Owner { data: i32 }
             fn make() -> Owner { Owner { data: 1 } }
             fn consume(s: Owner) {}
             fn f() {
                var s = make();
                consume(s);
                s = make();
                consume(s);
             }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn closure_captures_move() {
        let r = check_str(
            "struct Owner { data: i32 }
             fn f() {
                let s = Owner { data: 1 };
                let c = |x: i32| s;
                let d = s;
             }",
        );
        // `s` is captured by the closure body (moved), then used again
        assert_has_error(&r, "use of moved value `s`");
    }

    #[test]
    fn assign_op_reads_without_consuming() {
        let r = check_str(
            "fn f() {
                var x: i32 = 1;
                x += 2;
                let y = x;
             }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn ref_does_not_move() {
        let r = check_str(
            "struct Foo { x: i32 }
             fn f() {
                let a = Foo { x: 1 };
                let b = &a;
                let c = a;
             }",
        );
        assert_no_errors(&r);
    }

    // ── Phase 2: Branch/merge + loops ───────────────────────────────────

    #[test]
    fn if_else_both_move() {
        let r = check_str(
            "fn consume(s: String) -> String { s }
             fn f(s: String, cond: bool) {
                if cond {
                    consume(s);
                } else {
                    consume(s);
                }
                consume(s);
             }",
        );
        assert_has_error(&r, "use of moved value `s`");
    }

    #[test]
    fn if_else_one_returns() {
        let r = check_str(
            "fn consume(s: String) {}
             fn f(s: String, cond: bool) {
                if cond {
                    consume(s);
                    return;
                }
                consume(s);
             }",
        );
        // Then-branch diverges, so only else-branch env used. s is still Live.
        assert_no_errors(&r);
    }

    #[test]
    fn if_no_else_conservative() {
        let r = check_str(
            "fn consume(s: String) -> String { s }
             fn f(s: String, cond: bool) {
                if cond {
                    consume(s);
                }
                consume(s);
             }",
        );
        // Conservative: s might be moved in then-branch
        assert_has_error(&r, "use of moved value `s`");
    }

    #[test]
    fn match_all_arms_move() {
        let r = check_str(
            "fn consume(s: String) -> String { s }
             enum Choice { A, B }
             fn f(s: String, c: Choice) {
                match c {
                    Choice::A => { consume(s); }
                    Choice::B => { consume(s); }
                }
                consume(s);
             }",
        );
        assert_has_error(&r, "use of moved value `s`");
    }

    #[test]
    fn match_one_arm_returns() {
        let r = check_str(
            "fn consume(s: String) {}
             enum Choice { A, B }
             fn f(s: String, c: Choice) {
                match c {
                    Choice::A => {
                        consume(s);
                        return;
                    }
                    Choice::B => {}
                }
                consume(s);
             }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn move_in_loop() {
        let r = check_str(
            "fn consume(s: String) -> String { s }
             fn f(s: String) {
                loop {
                    consume(s);
                }
             }",
        );
        assert_has_error(&r, "moved in previous iteration of loop");
    }

    #[test]
    fn copy_type_in_loop() {
        let r = check_str(
            "fn use_int(x: i32) {}
             fn f(x: i32) {
                loop {
                    use_int(x);
                }
             }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn reinit_in_loop() {
        let r = check_str(
            "struct Owner { data: i32 }
             fn make() -> Owner { Owner { data: 1 } }
             fn consume(s: Owner) {}
             fn f() {
                var s = make();
                loop {
                    consume(s);
                    s = make();
                }
             }",
        );
        // s is consumed then re-initialized each iteration
        assert_no_errors(&r);
    }

    // ── Smart diagnostics tests ────────────────────────────────────────

    fn find_use_after_move(result: &MoveCheckResult) -> Option<&MoveDiagnosticKind> {
        result.diagnostics.iter().find_map(|d| match &d.kind {
            MoveDiagnosticKind::UseAfterMove { .. } => Some(&d.kind),
            _ => None,
        })
    }

    #[test]
    fn moved_into_tracks_callee_name() {
        let r = check_str(
            "fn consume(s: String) -> String { s }
             fn f(s: String) {
                consume(s);
                consume(s);
             }",
        );
        match find_use_after_move(&r) {
            Some(MoveDiagnosticKind::UseAfterMove { moved_into, .. }) => {
                assert_eq!(moved_into.as_deref(), Some("consume"));
            }
            other => panic!("expected UseAfterMove, got: {:?}", other),
        }
    }

    #[test]
    fn moved_into_none_for_let_binding() {
        let r = check_str(
            "struct Foo { x: i32 }
             fn f() {
                let a = Foo { x: 1 };
                let b = a;
                let c = a;
             }",
        );
        match find_use_after_move(&r) {
            Some(MoveDiagnosticKind::UseAfterMove { moved_into, .. }) => {
                assert_eq!(*moved_into, None);
            }
            other => panic!("expected UseAfterMove, got: {:?}", other),
        }
    }

    #[test]
    fn help_suggests_borrow_when_callee_doesnt_use_param() {
        // Mode inference: noop doesn't use param → auto-borrow → no move error
        let r = check_str(
            "struct User { name: String }
             fn noop(user: User) {}
             fn f() {
                let u = User { name: \"Alice\" };
                noop(u);
                noop(u);
             }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn clone_when_callee_moves_param() {
        // At L0, User auto-derives Clone, so we suggest clone when both sites consume.
        let r = check_str(
            "struct User { name: String }
             fn forward(user: User) -> User { user }
             fn f() {
                let u = User { name: \"Alice\" };
                forward(u);
                forward(u);
             }",
        );
        match find_use_after_move(&r) {
            Some(MoveDiagnosticKind::UseAfterMove { help, .. }) => {
                let h = help.as_ref().expect("expected help text");
                assert!(h.contains("clone"), "help should suggest clone: {}", h);
            }
            other => panic!("expected UseAfterMove, got: {:?}", other),
        }
    }

    #[test]
    fn moved_into_tracks_method_name() {
        let r = check_str(
            "struct User { name: String }
             impl User {
                fn consume(self) -> String { self.name }
             }
             fn f() {
                let u = User { name: \"Alice\" };
                u.consume();
                u.consume();
             }",
        );
        match find_use_after_move(&r) {
            Some(MoveDiagnosticKind::UseAfterMove { moved_into, .. }) => {
                assert_eq!(moved_into.as_deref(), Some("consume"));
            }
            other => panic!("expected UseAfterMove, got: {:?}", other),
        }
    }

    // ── Smart suggestion tests ──────────────────────────────────────────

    #[test]
    fn suggest_reorder_field_access() {
        // Field access after move → reorder suggestion
        let r = check_str(
            "struct User { name: String }
             fn consume(user: User) -> User { user }
             fn f() {
                let u = User { name: \"Alice\" };
                consume(u);
                let n = u.name;
             }",
        );
        match find_use_after_move(&r) {
            Some(MoveDiagnosticKind::UseAfterMove { help, .. }) => {
                let h = help.as_ref().expect("expected help text");
                assert!(h.contains("only read"), "help should mention read-only: {}", h);
                assert!(h.contains("consume"), "help should mention callee: {}", h);
            }
            other => panic!("expected UseAfterMove, got: {:?}", other),
        }
    }

    #[test]
    fn suggest_reorder_ref_method() {
        // &self method call after move → reorder suggestion
        let r = check_str(
            "struct User { name: String }
             impl User {
                fn greet(&self) -> String { self.name }
             }
             fn consume(user: User) -> User { user }
             fn f() {
                let u = User { name: \"Alice\" };
                consume(u);
                u.greet();
             }",
        );
        match find_use_after_move(&r) {
            Some(MoveDiagnosticKind::UseAfterMove { help, .. }) => {
                let h = help.as_ref().expect("expected help text");
                assert!(h.contains("only read"), "help should mention read-only: {}", h);
            }
            other => panic!("expected UseAfterMove, got: {:?}", other),
        }
    }

    #[test]
    fn suggest_clone_both_consume() {
        // Both callers consume the value, type is Clone at L0
        // The callee must actually move the param (return it) to avoid borrow suggestion.
        let r = check_str(
            "struct Data { value: String }
             fn eat(d: Data) -> Data { d }
             fn f() {
                let d = Data { value: \"hello\" };
                eat(d);
                eat(d);
             }",
        );
        match find_use_after_move(&r) {
            Some(MoveDiagnosticKind::UseAfterMove { help, .. }) => {
                let h = help.as_ref().expect("expected help text");
                assert!(h.contains("clone"), "help should suggest clone: {}", h);
            }
            other => panic!("expected UseAfterMove, got: {:?}", other),
        }
    }

    #[test]
    fn suggest_restructure_non_clone() {
        // Both consume, type not Clone. At L0, auto-derive kicks in for
        // simple structs, so we use a closure field which is never Clone.
        let r = check_str(
            "fn f() {
                let cb = || { 42 };
                let a = cb;
                let b = cb;
             }",
        );
        match find_use_after_move(&r) {
            Some(MoveDiagnosticKind::UseAfterMove { help, .. }) => {
                let h = help.as_ref().expect("expected help text");
                assert!(h.contains("does not implement"), "help should explain non-Clone: {}", h);
                assert!(h.contains("Clone"), "help should mention Clone: {}", h);
            }
            other => panic!("expected UseAfterMove, got: {:?}", other),
        }
    }

    #[test]
    fn clone_in_loop() {
        // String moved in loop body (Clone at L0) → clone suggestion
        let r = check_str(
            "fn consume(s: String) -> String { s }
             fn f() {
                let s = \"hello\";
                loop {
                    consume(s);
                }
             }",
        );
        let diag = r.diagnostics.iter().find(|d| {
            matches!(&d.kind, MoveDiagnosticKind::MoveInLoop { .. })
        });
        match diag.map(|d| &d.kind) {
            Some(MoveDiagnosticKind::MoveInLoop { help, .. }) => {
                let h = help.as_ref().expect("expected help text");
                assert!(h.contains("clone"), "help should suggest clone: {}", h);
                assert!(h.contains("loop"), "help should mention loop: {}", h);
            }
            other => panic!("expected MoveInLoop, got: {:?}", other),
        }
    }

    #[test]
    fn non_clone_in_loop() {
        // Non-Clone type (closure) moved in loop → restructure suggestion
        let r = check_str(
            "fn f() {
                let cb = || { 42 };
                loop {
                    let x = cb;
                }
             }",
        );
        let diag = r.diagnostics.iter().find(|d| {
            matches!(&d.kind, MoveDiagnosticKind::MoveInLoop { .. })
        });
        match diag.map(|d| &d.kind) {
            Some(MoveDiagnosticKind::MoveInLoop { help, .. }) => {
                let h = help.as_ref().expect("expected help text");
                assert!(h.contains("does not implement"), "help should explain non-Clone: {}", h);
                assert!(h.contains("Clone"), "help should mention Clone: {}", h);
            }
            other => panic!("expected MoveInLoop, got: {:?}", other),
        }
    }

    #[test]
    fn borrow_beats_reorder() {
        // Mode inference: callee only reads → auto-borrow → no move error
        let r = check_str(
            "struct User { name: String }
             fn display(user: User) {}
             fn f() {
                let u = User { name: \"Alice\" };
                display(u);
                let n = u.name;
             }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn reorder_beats_clone() {
        // Use is field read + type is Clone → reorder wins (priority 2 > 3)
        let r = check_str(
            "struct User { name: String }
             fn consume(user: User) -> User { user }
             fn f() {
                let u = User { name: \"Alice\" };
                consume(u);
                let n = u.name;
             }",
        );
        match find_use_after_move(&r) {
            Some(MoveDiagnosticKind::UseAfterMove { help, .. }) => {
                let h = help.as_ref().expect("expected help text");
                assert!(h.contains("only read"), "reorder should win over clone: {}", h);
                assert!(!h.contains("clone"), "should not suggest clone: {}", h);
            }
            other => panic!("expected UseAfterMove, got: {:?}", other),
        }
    }

    #[test]
    fn clone_suggestion_self_param() {
        // Self moved via method, type Clone → clone suggestion mentions self
        let r = check_str(
            "struct User { name: String }
             impl User {
                fn consume(self) -> String { self.name }
             }
             fn f() {
                let u = User { name: \"Alice\" };
                u.consume();
                u.consume();
             }",
        );
        match find_use_after_move(&r) {
            Some(MoveDiagnosticKind::UseAfterMove { help, .. }) => {
                let h = help.as_ref().expect("expected help text");
                assert!(h.contains("clone"), "help should suggest clone: {}", h);
            }
            other => panic!("expected UseAfterMove, got: {:?}", other),
        }
    }

    // ── Partial move tests ───────────────────────────────────────────────

    #[test]
    fn partial_move_allows_other_fields() {
        // Moving one non-copy field should allow accessing other (copy) fields
        let r = check_str(
            "struct User { name: String, age: i32 }
             fn f() {
                let u = User { name: \"Alice\", age: 30 };
                let n = u.name;
                let a = u.age;
             }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn partial_move_reuse_same_field_errors() {
        // Accessing the same non-copy field twice should error
        let r = check_str(
            "struct User { name: String, age: i32 }
             fn f() {
                let u = User { name: \"Alice\", age: 30 };
                let a = u.name;
                let b = u.name;
             }",
        );
        assert_has_error(&r, "use of moved value `u.name`");
    }

    #[test]
    fn whole_use_after_partial_move_errors() {
        // Using the whole struct after a partial move should error
        let r = check_str(
            "struct User { name: String, age: i32 }
             fn consume(u: User) {}
             fn f() {
                let u = User { name: \"Alice\", age: 30 };
                let n = u.name;
                consume(u);
             }",
        );
        assert_has_error(&r, "partially moved");
    }

    #[test]
    fn copy_field_after_partial_move() {
        // Reading a copy field after a non-copy field was moved should be fine
        let r = check_str(
            "struct User { name: String, age: i32 }
             fn f() {
                let u = User { name: \"Alice\", age: 30 };
                let n = u.name;
                println(u.age);
             }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn field_reinit_restores_field() {
        // Reassigning a moved field should restore it
        let r = check_str(
            "struct User { name: String, age: i32 }
             fn f() {
                var u = User { name: \"Alice\", age: 30 };
                let n = u.name;
                u.name = \"Bob\";
                let m = u.name;
             }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn full_reinit_restores_whole() {
        // Reassigning the whole struct after partial move should be fine
        let r = check_str(
            "struct User { name: String, age: i32 }
             fn consume(u: User) {}
             fn f() {
                var u = User { name: \"Alice\", age: 30 };
                let n = u.name;
                u = User { name: \"Bob\", age: 25 };
                consume(u);
             }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn branch_merge_partial_move() {
        // Partial move in one branch, then used after — conservative error
        let r = check_str(
            "struct User { name: String, age: i32 }
             fn f(cond: bool) {
                let u = User { name: \"Alice\", age: 30 };
                if cond {
                    let n = u.name;
                }
                let m = u.name;
             }",
        );
        assert_has_error(&r, "use of moved value `u.name`");
    }

    #[test]
    fn partial_move_in_loop() {
        // Partial move inside a loop should error on second iteration
        let r = check_str(
            "struct User { name: String, age: i32 }
             fn f() {
                let u = User { name: \"Alice\", age: 30 };
                loop {
                    let n = u.name;
                }
             }",
        );
        assert_has_error(&r, "moved in previous iteration of loop");
    }

    #[test]
    fn ref_method_on_partial_moved_errors() {
        // Calling &self method after partial move should error (method needs whole struct)
        let r = check_str(
            "struct User { name: String, age: i32 }
             impl User {
                fn greet(&self) -> String { self.name }
             }
             fn f() {
                let u = User { name: \"Alice\", age: 30 };
                let n = u.name;
                u.greet();
             }",
        );
        assert_has_error(&r, "partially moved");
    }

    #[test]
    fn nested_field_moves_whole_inner() {
        // Accessing nested field falls back to moving the whole inner struct (depth-1)
        let r = check_str(
            "struct Address { street: String, city: String }
             struct User { name: String, addr: Address }
             fn f() {
                let u = User { name: \"Alice\", addr: Address { street: \"Main\", city: \"NYC\" } };
                let s = u.addr.street;
                let c = u.addr.city;
             }",
        );
        // u.addr.street falls back to moving u.addr (whole inner), then u.addr.city errors
        assert_has_error(&r, "use of moved value");
    }

    // ── Borrow-aware param checking ────────────────────────────────────

    #[test]
    fn borrow_param_no_move() {
        let r = check_str(
            "fn f(x: &String) { println(x) }
             fn main() {
                let s = \"hello\";
                f(s);
                f(s);
             }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn owned_param_moves() {
        let r = check_str(
            "fn f(x: String) -> String { x }
             fn main() {
                let s = \"hello\";
                f(s);
                f(s);
             }",
        );
        assert_has_error(&r, "use of moved value `s`");
    }

    #[test]
    fn ref_var_param_no_move() {
        let r = check_str(
            "fn f(x: &var String) { println(x) }
             fn main() {
                let s = \"hello\";
                f(s);
                f(s);
             }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn explicit_ref_arg_no_move() {
        let r = check_str(
            "fn f(x: &String) { println(x) }
             fn main() {
                let s = \"hello\";
                f(&s);
                f(&s);
             }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn transitive_borrow() {
        let r = check_str(
            "fn a(x: &String) { b(x) }
             fn b(y: &String) { println(y) }
             fn main() {
                let s = \"hello\";
                a(s);
                a(s);
             }",
        );
        assert_no_errors(&r);
    }

    // ── Borrow propagation through field/index ───────────────────────────

    #[test]
    fn borrow_method_on_field_no_move() {
        // self.items.len() should not move self.items
        let r = check_str(
            "struct Bag { items: Vec<String> }
             impl Bag {
                 fn count(&self) -> i32 { self.items.len() }
             }
             fn main() {
                 let b = Bag { items: Vec::new() };
                 let n = b.count();
             }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn field_len_in_loop_condition() {
        // self.items.len() in a while condition should not move
        let r = check_str(
            "struct Bag { items: Vec<String> }
             impl Bag {
                 fn walk(&self) {
                     var i = 0;
                     while i < self.items.len() {
                         i += 1;
                     }
                 }
             }
             fn main() { let b = Bag { items: Vec::new() }; b.walk(); }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn index_borrows_container() {
        // vec[i] should borrow the vec, not move it — second access OK
        let r = check_str(
            "fn main() {
                 var v = Vec::new();
                 v.push(1);
                 v.push(2);
                 let a = v[0];
                 let b = v[1];
             }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn borrow_arg_field_no_move() {
        // Passing self.field to a &T param should not move it
        let r = check_str(
            "fn show(x: &String) { println(x) }
             struct Named { name: String }
             impl Named {
                 fn greet(&self) {
                     show(self.name);
                     show(self.name);
                 }
             }
             fn main() { let n = Named { name: \"hi\" }; n.greet(); }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn moved_field_still_caught() {
        // Moving a non-copy field then using it should still error
        let r = check_str(
            "fn consume(x: String) -> String { x }
             struct Named { name: String }
             impl Named {
                 fn do_it(&self) {
                     consume(self.name);
                     consume(self.name);
                 }
             }
             fn main() { let n = Named { name: \"hi\" }; n.do_it(); }",
        );
        assert_has_error(&r, "use of moved value");
    }

    #[test]
    fn index_in_loop_no_move() {
        // Indexing inside a loop should not move the container
        let r = check_str(
            "fn main() {
                 var v = Vec::new();
                 v.push(1);
                 v.push(2);
                 var i = 0;
                 while i < v.len() {
                     let x = v[i];
                     i += 1;
                 }
             }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn moved_container_then_index_errors() {
        // Moving the container then indexing should still error
        let r = check_str(
            "fn consume(v: Vec<i32>) -> Vec<i32> { v }
             fn main() {
                 var v = Vec::new();
                 v.push(1);
                 consume(v);
                 let x = v[0];
             }",
        );
        assert_has_error(&r, "use of moved value");
    }

    #[test]
    fn partial_move_then_borrow_other_field() {
        // Moving field A then borrowing field B should be OK
        let r = check_str(
            "fn consume(x: String) { println(x) }
             fn show(x: &String) { println(x) }
             struct Pair { a: String, b: String }
             fn main() {
                 let p = Pair { a: \"hello\", b: \"world\" };
                 consume(p.a);
                 show(p.b);
             }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn chained_field_borrow_no_move() {
        // self.inner.items.len() — chained field access in borrow context
        let r = check_str(
            "struct Inner { items: Vec<String> }
             struct Outer { inner: Inner }
             impl Outer {
                 fn count(&self) -> i32 { self.inner.items.len() }
             }
             fn main() {
                 let o = Outer { inner: Inner { items: Vec::new() } };
                 let n = o.count();
             }",
        );
        assert_no_errors(&r);
    }

    // ── Copy derive tests ─────────────────────────────────────────────

    #[test]
    fn derive_copy_struct_no_move() {
        // A struct with #[derive(Copy)] and all-copy fields should not move
        let r = check_str(
            "#[derive(Copy)]
             struct Point { x: i32, y: i32 }
             fn f() {
                 let a = Point { x: 1, y: 2 };
                 let b = a;
                 let c = a;
             }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn struct_without_derive_copy_still_moves() {
        // Without #[derive(Copy)], a struct moves even if all fields are copy
        let r = check_str(
            "struct Point { x: i32, y: i32 }
             fn f() {
                 let a = Point { x: 1, y: 2 };
                 let b = a;
                 let c = a;
             }",
        );
        assert_has_error(&r, "use of moved value `a`");
    }

    #[test]
    fn derive_copy_struct_with_non_copy_field_rejected() {
        // A struct with a String field cannot derive Copy
        let r = check_str(
            "#[derive(Copy)]
             struct Named { name: String }
             fn f() {
                 let a = Named { name: \"hi\" };
                 let b = a;
                 let c = a;
             }",
        );
        assert_has_error(&r, "use of moved value `a`");
    }

    #[test]
    fn derive_copy_passed_to_fn_no_move() {
        // Passing a Copy struct to a consuming fn should not move it
        let r = check_str(
            "#[derive(Copy)]
             struct Pair { a: i32, b: i32 }
             fn consume(p: Pair) -> Pair { p }
             fn f() {
                 let p = Pair { a: 1, b: 2 };
                 consume(p);
                 consume(p);
             }",
        );
        assert_no_errors(&r);
    }

    #[test]
    fn derive_copy_in_loop() {
        // A Copy struct used in a loop should not trigger moved-in-loop
        let r = check_str(
            "#[derive(Copy)]
             struct Flags { debug: bool, verbose: bool }
             fn check(f: Flags) -> bool { f.debug }
             fn f() {
                 let flags = Flags { debug: true, verbose: false };
                 var i = 0;
                 while i < 3 {
                     check(flags);
                     i += 1;
                 }
             }",
        );
        assert_no_errors(&r);
    }
}
