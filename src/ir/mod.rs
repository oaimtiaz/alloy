pub mod interp;
pub mod lower;

use std::collections::HashMap;

use crate::common::Span;
use crate::parser::ast::{BinOp, SelfParam, UnaryOp};
use crate::resolve::DefId;
use crate::types::TypeId;

// ── Module ──────────────────────────────────────────────────────────────────

#[derive(Debug)]
pub struct IrModule {
    pub functions: Vec<IrFunction>,
    pub structs: HashMap<DefId, IrStructDef>,
    pub enums: HashMap<DefId, IrEnumDef>,
    /// Closure bodies stored here so interpreter can borrow them with module lifetime.
    pub closures: Vec<IrExpr>,
}

#[derive(Debug)]
pub struct IrStructDef {
    pub name: String,
    pub fields: Vec<(String, TypeId)>,
}

#[derive(Debug)]
pub struct IrEnumDef {
    pub name: String,
    pub variants: Vec<IrVariantDef>,
}

#[derive(Debug)]
pub struct IrVariantDef {
    pub name: String,
    pub def_id: DefId,
    /// For positional fields, keys are "0", "1", ...
    pub fields: Vec<(String, TypeId)>,
}

// ── Functions ───────────────────────────────────────────────────────────────

#[derive(Debug)]
pub struct IrFunction {
    pub name: String,
    pub def_id: DefId,
    pub span: Span,
    /// (param_name, type) pairs.
    pub params: Vec<(String, TypeId)>,
    pub return_ty: TypeId,
    pub body: Option<IrExpr>,
    /// `Some(_)` means this is a method (self_param tells owned/ref/refmut).
    pub self_param: Option<SelfParam>,
    /// DefId of the `self` parameter, if this is a method.
    pub self_def_id: Option<DefId>,
}

// ── Expressions ─────────────────────────────────────────────────────────────

/// Every IR expression carries its resolved `TypeId` inline.
#[derive(Debug, Clone)]
pub struct IrExpr {
    pub kind: IrExprKind,
    pub ty: TypeId,
}

#[derive(Debug, Clone)]
pub enum IrExprKind {
    // Literals
    IntLit(i64),
    FloatLit(f64),
    StringLit(String),
    BoolLit(bool),
    CharLit(char),

    // Variables
    LocalVar {
        name: String,
        def_id: DefId,
    },

    // Operators
    Unary {
        op: UnaryOp,
        operand: Box<IrExpr>,
    },
    Binary {
        left: Box<IrExpr>,
        op: BinOp,
        right: Box<IrExpr>,
    },

    // Calls
    Call {
        callee: DefId,
        args: Vec<IrExpr>,
    },
    MethodCall {
        receiver: Box<IrExpr>,
        method_def_id: DefId,
        args: Vec<IrExpr>,
    },

    // Field access
    Field {
        object: Box<IrExpr>,
        field: String,
    },

    // Constructors
    StructLiteral {
        def_id: DefId,
        fields: Vec<(String, IrExpr)>,
    },
    EnumVariant {
        variant_def_id: DefId,
        variant_name: String,
        enum_name: String,
        fields: Vec<(String, IrExpr)>,
    },
    Tuple(Vec<IrExpr>),

    // Control flow
    Block {
        stmts: Vec<IrStmt>,
        tail: Option<Box<IrExpr>>,
    },
    If {
        condition: Box<IrExpr>,
        then_branch: Box<IrExpr>,
        else_branch: Option<Box<IrExpr>>,
    },
    Match {
        scrutinee: Box<IrExpr>,
        arms: Vec<IrMatchArm>,
    },

    // Loops
    Loop {
        body: Box<IrExpr>,
    },
    While {
        condition: Box<IrExpr>,
        body: Box<IrExpr>,
    },

    // Effects
    Return(Option<Box<IrExpr>>),
    Break(Option<Box<IrExpr>>),
    Continue,
    Raise(Box<IrExpr>),

    /// `expr?` — unwrap Ok or propagate Err as Raise
    Propagate {
        operand: Box<IrExpr>,
    },
    /// `try { body }` — catch Raise → wrap as Result
    TryBlock {
        body: Box<IrExpr>,
    },

    // Cast
    Cast {
        expr: Box<IrExpr>,
        target: TypeId,
    },

    // Indexing: vec[i], str[i]
    Index {
        object: Box<IrExpr>,
        index: Box<IrExpr>,
    },

    // For-in loop: for x in iter { body }
    ForIn {
        binding: DefId,
        binding_name: String,
        iter: Box<IrExpr>,
        body: Box<IrExpr>,
    },

    // Closures
    Closure {
        params: Vec<(String, DefId, TypeId)>,
        captures: Vec<(String, DefId)>,
        body_index: usize,
    },
    CallClosure {
        callee: Box<IrExpr>,
        args: Vec<IrExpr>,
    },

    // Range
    Range {
        start: Box<IrExpr>,
        end: Box<IrExpr>,
    },

    // String interpolation
    Interpolation {
        parts: Vec<IrExpr>,
    },

    // Unit value (empty blocks, statements that return nothing)
    Unit,
}

// ── Statements ──────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub enum IrStmt {
    Let {
        name: String,
        def_id: DefId,
        ty: TypeId,
        value: IrExpr,
    },
    Var {
        name: String,
        def_id: DefId,
        ty: TypeId,
        value: Option<IrExpr>,
    },
    Assign {
        target: IrExpr,
        value: IrExpr,
    },
    AssignOp {
        target: IrExpr,
        op: BinOp,
        value: IrExpr,
    },
    Expr(IrExpr),
}

// ── Patterns ────────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub struct IrMatchArm {
    pub pattern: IrPattern,
    pub guard: Option<IrExpr>,
    pub body: IrExpr,
}

#[derive(Debug, Clone)]
pub enum IrPattern {
    Wildcard,
    Binding {
        name: String,
        def_id: DefId,
    },
    LitInt(i64),
    LitBool(bool),
    LitChar(char),
    LitString(String),
    Tuple(Vec<IrPattern>),
    Struct {
        def_id: DefId,
        fields: Vec<(String, IrPattern)>,
    },
    Variant {
        variant_def_id: DefId,
        fields: Vec<(String, IrPattern)>,
    },
}
