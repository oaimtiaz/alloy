use crate::common::Span;

/// A lexed token — carries no data. The actual text (for identifiers, literals)
/// is recovered via `&source[span.start as usize..span.end as usize]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Token {
    // ── Literals (parse values later from span) ─────────────────────────
    Int,
    Float,
    String,
    StringStart, // "text{
    StringPart,  // }text{
    StringEnd,   // }text"
    Char,

    Ident,

    // ── Keywords ────────────────────────────────────────────────────────
    Fn,
    Struct,
    Enum,
    Trait,
    Impl,
    Use,
    As,
    Let,
    Var,
    Mut,
    If,
    Else,
    Match,
    Loop,
    While,
    For,
    In,
    Return,
    Break,
    Continue,
    Raise,
    Try,
    Throws,
    Blocking,
    Async,
    Await,
    Pub,
    SelfKw,
    True,
    False,

    // ── Operators ───────────────────────────────────────────────────────
    Plus,    // +
    Minus,   // -
    Star,    // *
    Slash,   // /
    Percent, // %

    Eq, // ==
    Ne, // !=
    Lt, // <
    Le, // <=
    Gt, // >
    Ge, // >=

    And, // &&
    Or,  // ||
    Not, // !

    Amp,   // &
    Pipe,  // |
    Caret, // ^
    Shl,   // <<
    Shr,   // >>

    Assign,    // =
    PlusEq,    // +=
    MinusEq,   // -=
    StarEq,    // *=
    SlashEq,   // /=
    PercentEq, // %=

    Question, // ?

    // ── Delimiters ──────────────────────────────────────────────────────
    LParen,   // (
    RParen,   // )
    LBrace,   // {
    RBrace,   // }
    LBracket, // [
    RBracket, // ]

    // ── Punctuation ─────────────────────────────────────────────────────
    Comma,      // ,
    Colon,      // :
    Semicolon,  // ;
    ColonColon, // ::
    Arrow,      // ->
    FatArrow,   // =>
    DotDot,     // ..
    Dot,        // .
    Hash,       // #

    // ── Special ─────────────────────────────────────────────────────────
    Eof,
    Error,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Lexeme {
    pub token: Token,
    pub span: Span,
}
