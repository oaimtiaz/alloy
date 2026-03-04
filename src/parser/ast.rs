pub use crate::common::{FileId, FileIdGen, Ident, NodeId, NodeIdGen, Span, Spanned};

// ── Module (top-level) ──────────────────────────────────────────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Level {
    L0,
    L1,
    L2,
}

#[derive(Debug, Clone)]
pub struct Module {
    pub level: Option<Spanned<Level>>,
    pub items: Vec<Spanned<Item>>,
    pub span: Span,
}

// ── Attributes ─────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub struct Attribute {
    pub name: String,
    pub args: Vec<String>,
}

// ── Items ───────────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub enum Item {
    Fn(FnDef),
    Struct(StructDef),
    Enum(EnumDef),
    Trait(TraitDef),
    Impl(ImplBlock),
    Use(UseDef),
    Error,
}

// ── FnDef ───────────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub struct FnDef {
    pub name: Ident,
    pub is_public: bool,
    pub attributes: Vec<Spanned<Attribute>>,
    pub generic_params: Vec<Spanned<GenericParam>>,
    pub self_param: Option<Spanned<SelfParam>>,
    pub params: Vec<Spanned<Param>>,
    pub return_ty: Option<Spanned<TypeExpr>>,
    pub effects: Effects,
    pub body: Option<Spanned<Expr>>,
}

type NamedThrows = Option<Box<Spanned<TypeExpr>>>;

/// Three-state effect declarations — None means "not declared" (valid in L0).
#[derive(Debug, Clone, Default)]
pub struct Effects {
    /// None = not declared; Some(None) = `throws`; Some(Some(ty)) = `throws ErrorType`
    pub throws: Option<NamedThrows>,
    /// Some(span) = `blocking` declared at this span
    pub blocking: Option<Span>,
    /// Some(span) = `async` declared at this span
    pub is_async: Option<Span>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelfParam {
    Owned,  // self
    Ref,    // &self
    RefMut, // &mut self
}

#[derive(Debug, Clone)]
pub struct Param {
    pub pattern: Spanned<Pattern>,
    pub ty: Option<Spanned<TypeExpr>>,
}

// ── StructDef ───────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub struct StructDef {
    pub name: Ident,
    pub is_public: bool,
    pub attributes: Vec<Spanned<Attribute>>,
    pub generic_params: Vec<Spanned<GenericParam>>,
    pub fields: StructFields,
}

#[derive(Debug, Clone)]
pub enum StructFields {
    Named(Vec<FieldDef>),
    Positional(Vec<(bool, Spanned<TypeExpr>)>),
    Unit,
}

#[derive(Debug, Clone)]
pub struct FieldDef {
    pub name: Ident,
    pub ty: Spanned<TypeExpr>,
    pub is_public: bool,
}

// ── EnumDef ─────────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub struct EnumDef {
    pub name: Ident,
    pub is_public: bool,
    pub attributes: Vec<Spanned<Attribute>>,
    pub generic_params: Vec<Spanned<GenericParam>>,
    pub variants: Vec<Spanned<Variant>>,
}

#[derive(Debug, Clone)]
pub struct Variant {
    pub name: Ident,
    pub fields: StructFields,
}

// ── TraitDef / ImplBlock ────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub struct TraitDef {
    pub name: Ident,
    pub is_public: bool,
    pub attributes: Vec<Spanned<Attribute>>,
    pub generic_params: Vec<Spanned<GenericParam>>,
    pub methods: Vec<Spanned<FnDef>>,
}

#[derive(Debug, Clone)]
pub struct ImplBlock {
    pub attributes: Vec<Spanned<Attribute>>,
    pub generic_params: Vec<Spanned<GenericParam>>,
    pub trait_ty: Option<Spanned<TypeExpr>>,
    pub self_ty: Spanned<TypeExpr>,
    pub methods: Vec<Spanned<FnDef>>,
}

// ── UseDef ──────────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub struct UseDef {
    pub attributes: Vec<Spanned<Attribute>>,
    pub path: Vec<Ident>,
    pub alias: Option<Ident>,
}

// ── Generics ────────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub struct GenericParam {
    pub name: Ident,
    pub bounds: Vec<Spanned<TypeExpr>>,
}

// ── Statements ──────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub enum Stmt {
    Let(LetBinding),
    Var(VarBinding),
    Assign(AssignStmt),
    AssignOp(AssignOpStmt),
    Expr(Spanned<Expr>),
    Error,
}

/// `let pattern [: Type] = expr` — always requires an initializer.
#[derive(Debug, Clone)]
pub struct LetBinding {
    pub pattern: Spanned<Pattern>,
    pub ty: Option<Spanned<TypeExpr>>,
    pub value: Spanned<Expr>,
}

/// `var pattern [: Type] [= expr]` — initializer is optional (deferred init).
#[derive(Debug, Clone)]
pub struct VarBinding {
    pub pattern: Spanned<Pattern>,
    pub ty: Option<Spanned<TypeExpr>>,
    pub value: Option<Spanned<Expr>>,
}

#[derive(Debug, Clone)]
pub struct AssignStmt {
    pub target: Spanned<Expr>,
    pub value: Spanned<Expr>,
}

#[derive(Debug, Clone)]
pub struct AssignOpStmt {
    pub target: Spanned<Expr>,
    pub op: Spanned<BinOp>,
    pub value: Spanned<Expr>,
}

// ── Expressions ─────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub enum Expr {
    Literal(Literal),
    Path(Vec<Ident>),
    Unary {
        op: Spanned<UnaryOp>,
        operand: Box<Spanned<Expr>>,
    },
    Binary {
        left: Box<Spanned<Expr>>,
        op: Spanned<BinOp>,
        right: Box<Spanned<Expr>>,
    },
    Call {
        callee: Box<Spanned<Expr>>,
        args: Vec<Spanned<Expr>>,
    },
    MethodCall {
        receiver: Box<Spanned<Expr>>,
        method: Ident,
        type_args: Vec<Spanned<TypeExpr>>,
        args: Vec<Spanned<Expr>>,
    },
    Field {
        object: Box<Spanned<Expr>>,
        field: Ident,
    },
    Index {
        object: Box<Spanned<Expr>>,
        index: Box<Spanned<Expr>>,
    },
    StructLiteral {
        path: Vec<Ident>,
        fields: Vec<FieldInit>,
        rest: Option<Box<Spanned<Expr>>>,
    },
    Tuple(Vec<Spanned<Expr>>),
    Block(Block),
    If {
        condition: Box<Spanned<Expr>>,
        then_branch: Box<Spanned<Expr>>,
        else_branch: Option<Box<Spanned<Expr>>>,
    },
    Match {
        scrutinee: Box<Spanned<Expr>>,
        arms: Vec<MatchArm>,
    },
    Loop {
        body: Box<Spanned<Expr>>,
    },
    While {
        condition: Box<Spanned<Expr>>,
        body: Box<Spanned<Expr>>,
    },
    For {
        pattern: Spanned<Pattern>,
        iterable: Box<Spanned<Expr>>,
        body: Box<Spanned<Expr>>,
    },
    Return(Option<Box<Spanned<Expr>>>),
    Break(Option<Box<Spanned<Expr>>>),
    Continue,
    Raise(Box<Spanned<Expr>>),
    Try(Box<Spanned<Expr>>),
    Propagate(Box<Spanned<Expr>>),
    Await(Box<Spanned<Expr>>),
    AwaitBlocking(Box<Spanned<Expr>>),
    Closure {
        params: Vec<Spanned<Param>>,
        return_ty: Option<Box<Spanned<TypeExpr>>>,
        body: Box<Spanned<Expr>>,
    },
    Interpolation(Vec<Spanned<Expr>>),
    Range {
        start: Box<Spanned<Expr>>,
        end: Box<Spanned<Expr>>,
    },
    Cast {
        expr: Box<Spanned<Expr>>,
        ty: Spanned<TypeExpr>,
    },

    Error,
}

#[derive(Debug, Clone)]
pub struct Block {
    pub stmts: Vec<Spanned<Stmt>>,
    pub tail_expr: Option<Box<Spanned<Expr>>>,
}

#[derive(Debug, Clone)]
pub struct FieldInit {
    pub name: Ident,
    pub value: Spanned<Expr>,
}

#[derive(Debug, Clone)]
pub struct MatchArm {
    pub pattern: Spanned<Pattern>,
    pub guard: Option<Spanned<Expr>>,
    pub body: Spanned<Expr>,
}

// ── Operators ───────────────────────────────────────────────────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,    // -
    Not,    // !
    Ref,    // &
    RefMut, // &mut
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    // Arithmetic
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    // Comparison
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    // Logical
    And,
    Or,
    // Bitwise
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
}

// ── Literals ────────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub enum Literal {
    Int(i64),
    Float(f64),
    String(String),
    Bool(bool),
    Char(char),
}

// ── Type Expressions ────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub enum TypeExpr {
    Named {
        path: Vec<Ident>,
        type_args: Vec<Spanned<TypeExpr>>,
    },
    Tuple(Vec<Spanned<TypeExpr>>),
    Function {
        params: Vec<Spanned<TypeExpr>>,
        return_ty: Box<Spanned<TypeExpr>>,
        effects: Effects,
    },
    Ref(Box<Spanned<TypeExpr>>),
    RefMut(Box<Spanned<TypeExpr>>),
    Infer,
    Unit,
    Error,
}

// ── Patterns ────────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub enum Pattern {
    Wildcard,
    Binding {
        mutable: bool,
        name: Ident,
    },
    Literal(Literal),
    Tuple(Vec<Spanned<Pattern>>),
    Struct {
        path: Vec<Ident>,
        fields: Vec<FieldPattern>,
        rest: bool,
    },
    Variant {
        path: Vec<Ident>,
        fields: VariantPatternFields,
    },
    Or(Vec<Spanned<Pattern>>),
    Error,
}

#[derive(Debug, Clone)]
pub struct FieldPattern {
    pub name: Ident,
    pub pattern: Option<Spanned<Pattern>>,
}

#[derive(Debug, Clone)]
pub enum VariantPatternFields {
    Named(Vec<FieldPattern>),
    Positional(Vec<Spanned<Pattern>>),
    Unit,
}

// ── Tests ───────────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;

    fn dummy_span() -> Span {
        Span::synthetic()
    }

    fn dummy_ident(name: &str) -> Ident {
        Ident {
            name: name.to_string(),
            span: dummy_span(),
        }
    }

    fn spanned<T>(node: T, id: NodeId) -> Spanned<T> {
        Spanned {
            node,
            span: dummy_span(),
            id,
        }
    }

    #[test]
    fn node_id_gen_is_monotonic() {
        let mut ids = NodeIdGen::new();
        assert_eq!(ids.next(), NodeId(0));
        assert_eq!(ids.next(), NodeId(1));
        assert_eq!(ids.next(), NodeId(2));
    }

    /// Builds a minimal `fn add(x, y) { x + y }` to verify the types compose.
    #[test]
    fn construct_simple_fn() {
        let mut ids = NodeIdGen::new();

        let x = spanned(
            Pattern::Binding {
                mutable: false,
                name: dummy_ident("x"),
            },
            ids.next(),
        );
        let y = spanned(
            Pattern::Binding {
                mutable: false,
                name: dummy_ident("y"),
            },
            ids.next(),
        );

        let body = spanned(
            Expr::Binary {
                left: Box::new(spanned(Expr::Path(vec![dummy_ident("x")]), ids.next())),
                op: spanned(BinOp::Add, ids.next()),
                right: Box::new(spanned(Expr::Path(vec![dummy_ident("y")]), ids.next())),
            },
            ids.next(),
        );

        let fn_def = FnDef {
            name: dummy_ident("add"),
            is_public: false,
            attributes: vec![],
            generic_params: vec![],
            self_param: None,
            params: vec![
                spanned(
                    Param {
                        pattern: x,
                        ty: None,
                    },
                    ids.next(),
                ),
                spanned(
                    Param {
                        pattern: y,
                        ty: None,
                    },
                    ids.next(),
                ),
            ],
            return_ty: None,
            effects: Effects::default(),
            body: Some(body),
        };

        let module = Module {
            level: None,
            items: vec![spanned(Item::Fn(fn_def), ids.next())],
            span: dummy_span(),
        };

        assert_eq!(module.items.len(), 1);
        assert!(matches!(module.items[0].node, Item::Fn(_)));
    }

    /// Builds `let Point { x, .. } = point;` to verify pattern ergonomics.
    #[test]
    fn construct_struct_destructure() {
        let mut ids = NodeIdGen::new();

        let pattern = spanned(
            Pattern::Struct {
                path: vec![dummy_ident("Point")],
                fields: vec![FieldPattern {
                    name: dummy_ident("x"),
                    pattern: None, // shorthand: `x` binds to field `x`
                }],
                rest: true, // `..`
            },
            ids.next(),
        );

        let binding = LetBinding {
            pattern,
            ty: None,
            value: spanned(Expr::Path(vec![dummy_ident("point")]), ids.next()),
        };

        let stmt = Stmt::Let(binding);
        assert!(matches!(stmt, Stmt::Let(_)));
    }
}
