pub mod ast;

use crate::{
    common::{FileId, Ident, Span, Spanned},
    lexer::token::{Lexeme, Token},
};
use ast::*;

pub fn parse(source: &str) -> ParseResult {
    let tokens = crate::lexer::lex(source);
    let parser = Parser::new(source, tokens);
    parser.into_module().0
}

/// Parse with a shared NodeIdGen, ensuring globally unique NodeIds across files.
pub fn parse_with_ids(source: &str, ids: &mut NodeIdGen) -> ParseResult {
    parse_with_file_id(source, ids, FileId(0))
}

/// Parse with a shared NodeIdGen and a specific FileId for span tagging.
pub fn parse_with_file_id(source: &str, ids: &mut NodeIdGen, file_id: FileId) -> ParseResult {
    let tokens = crate::lexer::lex_with_file_id(source, file_id);
    let id_gen = std::mem::replace(ids, NodeIdGen::new());
    let parser = Parser::new_with_ids(source, tokens, id_gen, file_id);
    let (result, returned_ids) = parser.into_module();
    *ids = returned_ids;
    result
}

struct Parser<'src> {
    source: &'src str,
    tokens: Vec<Lexeme>,
    cursor: usize,
    diagnostics: Vec<Diagnostic>,
    id_gen: NodeIdGen,
    file_id: FileId,
    /// When false, `Ident {` is NOT parsed as a struct literal.
    /// Set to false in if/while/for/match conditions.
    allow_struct_literal: bool,
    /// Depth of `<` brackets in generic type contexts.
    /// When > 0, `Token::Shr` (>>) is split into two `Token::Gt`.
    gt_depth: u32,
}

// ── Core helpers ─────────────────────────────────────────────────────────────

impl<'src> Parser<'src> {
    fn new(source: &'src str, tokens: Vec<Lexeme>) -> Self {
        Self::new_with_ids(source, tokens, NodeIdGen::new(), FileId(0))
    }

    fn new_with_ids(source: &'src str, tokens: Vec<Lexeme>, id_gen: NodeIdGen, file_id: FileId) -> Self {
        Self {
            source,
            tokens,
            cursor: 0,
            diagnostics: vec![],
            id_gen,
            file_id,
            allow_struct_literal: true,
            gt_depth: 0,
        }
    }

    #[inline]
    fn at(&self, target: Token) -> bool {
        self.peek() == target
    }

    #[inline]
    fn peek(&self) -> Token {
        self.tokens[self.cursor].token
    }

    #[inline]
    fn advance(&mut self) -> Lexeme {
        let out = self.tokens[self.cursor];
        self.cursor += 1;
        out
    }

    fn expect(&mut self, target: Token) -> Option<Lexeme> {
        if self.at(target) {
            Some(self.advance())
        } else {
            self.error(Expected::Token(target));
            None
        }
    }

    fn error(&mut self, expected: Expected) -> Diagnostic {
        let lexeme = self.tokens[self.cursor];
        let diag = Diagnostic {
            span: lexeme.span,
            kind: DiagnosticKind::Unexpected {
                expected,
                found: lexeme.token,
            },
        };
        self.diagnostics.push(diag.clone());
        diag
    }

    #[inline]
    fn eat(&mut self, target: Token) -> bool {
        if self.at(target) {
            self.advance();
            true
        } else {
            false
        }
    }

    #[inline]
    fn peek_next(&self) -> Token {
        self.tokens.get(self.cursor + 1).map(|l| l.token).unwrap_or(Token::Eof)
    }

    /// Check if the current token is `>`, including a `>>` that can be split.
    fn at_gt(&self) -> bool {
        self.at(Token::Gt) || (self.gt_depth > 0 && self.at(Token::Shr))
    }

    /// Consume a `>` token, splitting `>>` if in generic context.
    /// When splitting, we mutate `tokens[cursor]` in-place to become a single
    /// `Gt` spanning only the second `>` character, without advancing.
    fn eat_gt(&mut self) -> bool {
        if self.at(Token::Gt) {
            self.advance();
            true
        } else if self.gt_depth > 0 && self.at(Token::Shr) {
            let shr = self.tokens[self.cursor];
            self.tokens[self.cursor] = Lexeme {
                token: Token::Gt,
                span: Span::new(self.file_id, shr.span.start + 1, shr.span.end),
            };
            true
        } else {
            false
        }
    }

    /// Expect a `>` token, splitting `>>` if in generic context.
    fn expect_gt(&mut self) -> Option<Span> {
        if self.at_gt() {
            let start = self.tokens[self.cursor].span.start;
            self.eat_gt();
            Some(Span::new(self.file_id, start, start + 1))
        } else {
            self.error(Expected::Token(Token::Gt));
            None
        }
    }

    fn pos(&self) -> u32 {
        self.tokens[self.cursor].span.start
    }

    fn prev_end(&self) -> u32 {
        self.tokens[self.cursor.saturating_sub(1)].span.end
    }

    fn span_from(&self, start: u32) -> Span {
        Span::new(self.file_id, start, self.prev_end())
    }

    fn spanned<T>(&mut self, node: T, start: u32) -> Spanned<T> {
        let span = self.span_from(start);
        let id = self.id_gen.next();
        Spanned { span, id, node }
    }

    fn text(&self, lexeme: Lexeme) -> &'src str {
        &self.source[lexeme.span.start as usize..lexeme.span.end as usize]
    }

    fn comma_separated<T>(
        &mut self,
        closer: Token,
        mut parse_one: impl FnMut(&mut Self) -> T,
    ) -> Vec<T> {
        let mut items = Vec::new();
        while !self.at(closer) && !self.at(Token::Eof) {
            items.push(parse_one(self));
            if !self.eat(Token::Comma) {
                break;
            }
        }
        self.expect(closer);
        items
    }

    fn synchronize(&mut self) {
        loop {
            match self.peek() {
                Token::Fn
                | Token::Struct
                | Token::Enum
                | Token::Trait
                | Token::Impl
                | Token::Use
                | Token::Pub => break,
                Token::Eof => break,
                Token::RBrace | Token::Semicolon => {
                    self.advance(); // consume so callers don't loop on the same token
                    break;
                }
                _ => {
                    self.advance();
                }
            }
        }
    }

    fn error_ident(&self) -> Ident {
        Ident {
            name: "<error>".to_string(),
            span: Span::new(self.file_id, self.pos(), self.pos()),
        }
    }

    // ── Identifiers & paths ──────────────────────────────────────────────

    fn parse_ident(&mut self) -> Option<Ident> {
        if self.at(Token::Ident) {
            let lexeme = self.advance();
            Some(Ident {
                name: self.text(lexeme).to_string(),
                span: lexeme.span,
            })
        } else {
            self.error(Expected::Identifier);
            None
        }
    }

    /// Ident (:: Ident)*
    fn parse_path(&mut self) -> Vec<Ident> {
        let mut segments = Vec::new();
        if let Some(first) = self.parse_ident() {
            segments.push(first);
            while self.eat(Token::ColonColon) {
                if let Some(next) = self.parse_ident() {
                    segments.push(next);
                } else {
                    break;
                }
            }
        }
        segments
    }

    // ── Literals ─────────────────────────────────────────────────────────

    fn unescape_string(&self, lexeme: Lexeme) -> String {
        let raw = &self.source[lexeme.span.start as usize + 1..lexeme.span.end as usize - 1];
        let mut result = String::new();
        let bytes = raw.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                i += 1;
                match bytes[i] {
                    b'n' => result.push('\n'),
                    b't' => result.push('\t'),
                    b'r' => result.push('\r'),
                    b'\\' => result.push('\\'),
                    b'"' => result.push('"'),
                    b'\'' => result.push('\''),
                    b'0' => result.push('\0'),
                    b'{' => result.push('{'),
                    other => {
                        result.push('\\');
                        result.push(other as char);
                    }
                }
            } else {
                result.push(bytes[i] as char);
            }
            i += 1;
        }
        result
    }

    fn unescape_char(&self, lexeme: Lexeme) -> char {
        let s = self.unescape_string(lexeme);
        s.chars().next().unwrap_or('\0')
    }

    fn parse_literal(&mut self) -> Expr {
        let lexeme = self.advance();
        match lexeme.token {
            Token::Int => {
                let text = self.text(lexeme).replace('_', "");
                let val = text.parse::<i64>().unwrap_or(0);
                Expr::Literal(Literal::Int(val))
            }
            Token::Float => {
                let text = self.text(lexeme).replace('_', "");
                let val = text.parse::<f64>().unwrap_or(0.0);
                Expr::Literal(Literal::Float(val))
            }
            Token::String => {
                let val = self.unescape_string(lexeme);
                Expr::Literal(Literal::String(val))
            }
            Token::Char => {
                let val = self.unescape_char(lexeme);
                Expr::Literal(Literal::Char(val))
            }
            Token::True => Expr::Literal(Literal::Bool(true)),
            Token::False => Expr::Literal(Literal::Bool(false)),
            _ => Expr::Error,
        }
    }

    fn parse_interpolation(&mut self, start: u32) -> Spanned<Expr> {
        let mut parts: Vec<Spanned<Expr>> = Vec::new();
        let lexeme = self.advance(); // consume StringStart
        let text = self.unescape_string(lexeme);
        if !text.is_empty() {
            let lit = Expr::Literal(Literal::String(text));
            parts.push(self.spanned(lit, lexeme.span.start));
        }
        loop {
            // Guard against empty holes: if next token is StringPart or StringEnd,
            // the hole is empty — skip the expression parse
            if !matches!(self.peek(), Token::StringPart | Token::StringEnd) {
                parts.push(self.parse_expr());
            }
            let lexeme = self.advance();
            match lexeme.token {
                Token::StringPart => {
                    let text = self.unescape_string(lexeme);
                    if !text.is_empty() {
                        let lit = Expr::Literal(Literal::String(text));
                        parts.push(self.spanned(lit, lexeme.span.start));
                    }
                }
                Token::StringEnd => {
                    let text = self.unescape_string(lexeme);
                    if !text.is_empty() {
                        let lit = Expr::Literal(Literal::String(text));
                        parts.push(self.spanned(lit, lexeme.span.start));
                    }
                    break;
                }
                _ => {
                    self.error(Expected::Expression);
                    break;
                }
            }
        }
        self.spanned(Expr::Interpolation(parts), start)
    }

    // ── Precedence table ─────────────────────────────────────────────────

    fn token_to_binop(token: Token) -> Option<(BinOp, u8)> {
        match token {
            Token::Or => Some((BinOp::Or, 1)),
            Token::And => Some((BinOp::And, 2)),
            Token::Eq => Some((BinOp::Eq, 3)),
            Token::Ne => Some((BinOp::Ne, 3)),
            Token::Lt => Some((BinOp::Lt, 4)),
            Token::Le => Some((BinOp::Le, 4)),
            Token::Gt => Some((BinOp::Gt, 4)),
            Token::Ge => Some((BinOp::Ge, 4)),
            Token::Pipe => Some((BinOp::BitOr, 5)),
            Token::Caret => Some((BinOp::BitXor, 6)),
            Token::Amp => Some((BinOp::BitAnd, 7)),
            Token::Shl => Some((BinOp::Shl, 8)),
            Token::Shr => Some((BinOp::Shr, 8)),
            Token::Plus => Some((BinOp::Add, 9)),
            Token::Minus => Some((BinOp::Sub, 9)),
            Token::Star => Some((BinOp::Mul, 10)),
            Token::Slash => Some((BinOp::Div, 10)),
            Token::Percent => Some((BinOp::Rem, 10)),
            _ => None,
        }
    }

    fn can_start_expr(token: Token) -> bool {
        matches!(
            token,
            Token::Int
                | Token::Float
                | Token::String
                | Token::StringStart
                | Token::Char
                | Token::True
                | Token::False
                | Token::Ident
                | Token::Minus
                | Token::Not
                | Token::Amp
                | Token::LParen
                | Token::LBrace
                | Token::If
                | Token::Match
                | Token::Loop
                | Token::While
                | Token::For
                | Token::Return
                | Token::Break
                | Token::Continue
                | Token::Raise
                | Token::Try
                | Token::Pipe
                | Token::SelfKw
        )
    }

    fn assign_op_to_binop(token: Token) -> Option<BinOp> {
        match token {
            Token::PlusEq => Some(BinOp::Add),
            Token::MinusEq => Some(BinOp::Sub),
            Token::StarEq => Some(BinOp::Mul),
            Token::SlashEq => Some(BinOp::Div),
            Token::PercentEq => Some(BinOp::Rem),
            _ => None,
        }
    }
}

// ── Type parsing ─────────────────────────────────────────────────────────────

impl<'src> Parser<'src> {
    fn parse_type(&mut self) -> Spanned<TypeExpr> {
        let start = self.pos();
        let node = match self.peek() {
            Token::Ident => {
                let path = self.parse_path();
                if path.is_empty() {
                    TypeExpr::Error
                } else if path.len() == 1 && path[0].name == "_" {
                    TypeExpr::Infer
                } else {
                    let type_args = if self.at(Token::Lt) {
                        self.parse_type_args()
                    } else {
                        vec![]
                    };
                    TypeExpr::Named { path, type_args }
                }
            }
            Token::LParen => {
                self.advance();
                if self.eat(Token::RParen) {
                    if self.at(Token::Arrow) {
                        self.advance();
                        let return_ty = Box::new(self.parse_type());
                        let effects = self.parse_effects();
                        TypeExpr::Function {
                            params: vec![],
                            return_ty,
                            effects,
                        }
                    } else {
                        TypeExpr::Unit
                    }
                } else {
                    let mut types = vec![self.parse_type()];
                    let mut has_comma = false;
                    while self.eat(Token::Comma) {
                        has_comma = true;
                        if self.at(Token::RParen) {
                            break;
                        }
                        types.push(self.parse_type());
                    }
                    self.expect(Token::RParen);

                    if self.at(Token::Arrow) {
                        self.advance();
                        let return_ty = Box::new(self.parse_type());
                        let effects = self.parse_effects();
                        TypeExpr::Function {
                            params: types,
                            return_ty,
                            effects,
                        }
                    } else if has_comma || types.len() > 1 {
                        TypeExpr::Tuple(types)
                    } else {
                        // Single type in parens — unwrap
                        types.into_iter().next().unwrap().node
                    }
                }
            }
            Token::Amp => {
                self.advance();
                if self.eat(Token::Mut) || self.eat(Token::Var) {
                    TypeExpr::RefMut(Box::new(self.parse_type()))
                } else {
                    TypeExpr::Ref(Box::new(self.parse_type()))
                }
            }
            _ => {
                self.error(Expected::Type);
                TypeExpr::Error
            }
        };
        self.spanned(node, start)
    }

    fn parse_type_args(&mut self) -> Vec<Spanned<TypeExpr>> {
        self.expect(Token::Lt);
        self.gt_depth += 1;
        let mut args = Vec::new();
        while !self.at_gt() && !self.at(Token::Eof) {
            args.push(self.parse_type());
            if !self.eat(Token::Comma) {
                break;
            }
        }
        self.expect_gt();
        self.gt_depth -= 1;
        args
    }

    fn parse_effects(&mut self) -> Effects {
        let mut effects = Effects::default();
        loop {
            match self.peek() {
                Token::Throws => {
                    self.advance();
                    if self.at(Token::Ident) || self.at(Token::LParen) {
                        let ty = self.parse_type();
                        effects.throws = Some(Some(Box::new(ty)));
                    } else {
                        effects.throws = Some(None);
                    }
                }
                Token::Blocking => {
                    let lexeme = self.advance();
                    effects.blocking = Some(lexeme.span);
                }
                Token::Async => {
                    let lexeme = self.advance();
                    effects.is_async = Some(lexeme.span);
                }
                _ => break,
            }
        }
        effects
    }
}

// ── Pattern parsing ──────────────────────────────────────────────────────────

impl<'src> Parser<'src> {
    fn parse_pattern(&mut self) -> Spanned<Pattern> {
        let start = self.pos();
        let mut pat = self.parse_single_pattern(start);

        // Check for Or patterns: pat1 | pat2 | ...
        if self.at(Token::Pipe) {
            let mut alternatives = vec![pat];
            while self.eat(Token::Pipe) {
                let alt_start = self.pos();
                alternatives.push(self.parse_single_pattern(alt_start));
            }
            let node = Pattern::Or(alternatives);
            pat = self.spanned(node, start);
        }

        pat
    }

    fn parse_single_pattern(&mut self, start: u32) -> Spanned<Pattern> {
        let node = match self.peek() {
            Token::Mut | Token::Var => {
                self.advance();
                if let Some(name) = self.parse_ident() {
                    Pattern::Binding {
                        mutable: true,
                        name,
                    }
                } else {
                    Pattern::Error
                }
            }
            Token::Int | Token::Float | Token::String | Token::Char => match self.parse_literal() {
                Expr::Literal(lit) => Pattern::Literal(lit),
                _ => Pattern::Error,
            },
            Token::True => {
                self.advance();
                Pattern::Literal(Literal::Bool(true))
            }
            Token::False => {
                self.advance();
                Pattern::Literal(Literal::Bool(false))
            }
            Token::Minus => {
                self.advance();
                match self.peek() {
                    Token::Int => {
                        let lexeme = self.advance();
                        let text = self.text(lexeme).replace('_', "");
                        let val = text.parse::<i64>().unwrap_or(0);
                        Pattern::Literal(Literal::Int(-val))
                    }
                    Token::Float => {
                        let lexeme = self.advance();
                        let text = self.text(lexeme).replace('_', "");
                        let val = text.parse::<f64>().unwrap_or(0.0);
                        Pattern::Literal(Literal::Float(-val))
                    }
                    _ => {
                        self.error(Expected::Pattern);
                        Pattern::Error
                    }
                }
            }
            Token::LParen => {
                self.advance();
                if self.eat(Token::RParen) {
                    Pattern::Tuple(vec![])
                } else {
                    let pats = self.comma_separated(Token::RParen, |p| p.parse_pattern());
                    if pats.len() == 1 {
                        return pats.into_iter().next().unwrap();
                    }
                    Pattern::Tuple(pats)
                }
            }
            Token::Ident => {
                let path = self.parse_path();
                if path.is_empty() {
                    Pattern::Error
                } else if path.len() == 1 && path[0].name == "_" {
                    Pattern::Wildcard
                } else if self.at(Token::LBrace) {
                    self.advance();
                    let (fields, rest) = self.parse_struct_pattern_fields();
                    self.expect(Token::RBrace);
                    Pattern::Struct { path, fields, rest }
                } else if self.at(Token::LParen) {
                    self.advance();
                    let pats = self.comma_separated(Token::RParen, |p| p.parse_pattern());
                    Pattern::Variant {
                        path,
                        fields: VariantPatternFields::Positional(pats),
                    }
                } else if path.len() == 1 {
                    let name = path.into_iter().next().unwrap();
                    Pattern::Binding {
                        mutable: false,
                        name,
                    }
                } else {
                    Pattern::Variant {
                        path,
                        fields: VariantPatternFields::Unit,
                    }
                }
            }
            _ => {
                self.error(Expected::Pattern);
                Pattern::Error
            }
        };
        self.spanned(node, start)
    }

    fn parse_struct_pattern_fields(&mut self) -> (Vec<FieldPattern>, bool) {
        let mut fields = Vec::new();
        let mut rest = false;
        while !self.at(Token::RBrace) && !self.at(Token::Eof) {
            if self.eat(Token::DotDot) {
                rest = true;
                self.eat(Token::Comma);
                break;
            }
            if let Some(name) = self.parse_ident() {
                let pattern = if self.eat(Token::Colon) {
                    Some(self.parse_pattern())
                } else {
                    None
                };
                fields.push(FieldPattern { name, pattern });
            } else {
                break;
            }
            if !self.eat(Token::Comma) {
                break;
            }
        }
        (fields, rest)
    }
}

// ── Expression parsing (Pratt) ───────────────────────────────────────────────

impl<'src> Parser<'src> {
    fn parse_expr(&mut self) -> Spanned<Expr> {
        let start = self.pos();
        let lhs = self.parse_expr_bp(0);
        if self.at(Token::DotDot) {
            self.advance();
            let rhs = self.parse_expr_bp(0);
            return self.spanned(
                Expr::Range {
                    start: Box::new(lhs),
                    end: Box::new(rhs),
                },
                start,
            );
        }
        lhs
    }

    fn parse_expr_no_struct(&mut self) -> Spanned<Expr> {
        let start = self.pos();
        let prev = self.allow_struct_literal;
        self.allow_struct_literal = false;
        let lhs = self.parse_expr_bp(0);
        if self.at(Token::DotDot) {
            self.advance();
            let rhs = self.parse_expr_bp(0);
            self.allow_struct_literal = prev;
            return self.spanned(
                Expr::Range {
                    start: Box::new(lhs),
                    end: Box::new(rhs),
                },
                start,
            );
        }
        self.allow_struct_literal = prev;
        lhs
    }

    fn parse_expr_bp(&mut self, min_bp: u8) -> Spanned<Expr> {
        let start = self.pos();
        let mut left = self.parse_prefix(start);

        loop {
            match self.peek() {
                Token::Dot => {
                    self.advance();
                    if self.at(Token::Await) {
                        self.advance();
                        // Check for .await.blocking
                        let node = if self.at(Token::Dot) {
                            let saved = self.cursor;
                            self.advance();
                            if self.eat(Token::Blocking) {
                                Expr::AwaitBlocking(Box::new(left))
                            } else {
                                self.cursor = saved;
                                Expr::Await(Box::new(left))
                            }
                        } else {
                            Expr::Await(Box::new(left))
                        };
                        left = self.spanned(node, start);
                        continue;
                    }
                    if self.at(Token::Int) {
                        // Positional field access: expr.0, expr.1, etc.
                        let lexeme = self.advance();
                        let name = Ident {
                            name: self.text(lexeme).to_string(),
                            span: lexeme.span,
                        };
                        let node = Expr::Field {
                            object: Box::new(left),
                            field: name,
                        };
                        left = self.spanned(node, start);
                    } else if let Some(name) = self.parse_ident() {
                        if self.at(Token::LParen) {
                            self.advance();
                            let args = self.comma_separated(Token::RParen, |p| p.parse_expr());
                            let node = Expr::MethodCall {
                                receiver: Box::new(left),
                                method: name,
                                type_args: vec![],
                                args,
                            };
                            left = self.spanned(node, start);
                        } else {
                            let node = Expr::Field {
                                object: Box::new(left),
                                field: name,
                            };
                            left = self.spanned(node, start);
                        }
                    } else {
                        let node = Expr::Error;
                        left = self.spanned(node, start);
                    }
                    continue;
                }
                Token::LParen => {
                    self.advance();
                    let args = self.comma_separated(Token::RParen, |p| p.parse_expr());
                    let node = Expr::Call {
                        callee: Box::new(left),
                        args,
                    };
                    left = self.spanned(node, start);
                    continue;
                }
                Token::LBracket => {
                    self.advance();
                    let index = self.parse_expr();
                    self.expect(Token::RBracket);
                    let node = Expr::Index {
                        object: Box::new(left),
                        index: Box::new(index),
                    };
                    left = self.spanned(node, start);
                    continue;
                }
                Token::Question => {
                    self.advance();
                    let node = Expr::Propagate(Box::new(left));
                    left = self.spanned(node, start);
                    continue;
                }
                Token::As => {
                    self.advance();
                    let ty = self.parse_type();
                    let node = Expr::Cast {
                        expr: Box::new(left),
                        ty,
                    };
                    left = self.spanned(node, start);
                    continue;
                }
                _ => {}
            }

            if let Some((op, bp)) = Self::token_to_binop(self.peek()) {
                if bp < min_bp {
                    break;
                }
                let op_lexeme = self.advance();
                let op_start = op_lexeme.span.start;
                let op_spanned = self.spanned(op, op_start);
                let right = self.parse_expr_bp(bp + 1);
                let node = Expr::Binary {
                    left: Box::new(left),
                    op: op_spanned,
                    right: Box::new(right),
                };
                left = self.spanned(node, start);
                continue;
            }

            break;
        }

        left
    }

    fn parse_prefix(&mut self, start: u32) -> Spanned<Expr> {
        let node = match self.peek() {
            Token::Int
            | Token::Float
            | Token::String
            | Token::Char
            | Token::True
            | Token::False => {
                let node = self.parse_literal();
                return self.spanned(node, start);
            }

            Token::StringStart => {
                return self.parse_interpolation(start);
            }

            Token::Ident => {
                let path = self.parse_path();
                if path.is_empty() {
                    Expr::Error
                } else if self.allow_struct_literal && self.at(Token::LBrace) {
                    return self.parse_struct_literal(path, start);
                } else {
                    Expr::Path(path)
                }
            }

            Token::Minus => {
                self.advance();
                let op = self.spanned(UnaryOp::Neg, start);
                let operand = Box::new(self.parse_expr_bp(11));
                Expr::Unary { op, operand }
            }
            Token::Not => {
                self.advance();
                let op = self.spanned(UnaryOp::Not, start);
                let operand = Box::new(self.parse_expr_bp(11));
                Expr::Unary { op, operand }
            }
            Token::Amp => {
                self.advance();
                if self.eat(Token::Mut) || self.eat(Token::Var) {
                    let op = self.spanned(UnaryOp::RefMut, start);
                    let operand = Box::new(self.parse_expr_bp(11));
                    Expr::Unary { op, operand }
                } else {
                    let op = self.spanned(UnaryOp::Ref, start);
                    let operand = Box::new(self.parse_expr_bp(11));
                    Expr::Unary { op, operand }
                }
            }

            Token::LParen => {
                self.advance();
                if self.eat(Token::RParen) {
                    Expr::Tuple(vec![])
                } else {
                    let first = self.parse_expr();
                    if self.eat(Token::Comma) {
                        let mut elems = vec![first];
                        if !self.at(Token::RParen) {
                            loop {
                                elems.push(self.parse_expr());
                                if !self.eat(Token::Comma) {
                                    break;
                                }
                                if self.at(Token::RParen) {
                                    break;
                                }
                            }
                        }
                        self.expect(Token::RParen);
                        Expr::Tuple(elems)
                    } else {
                        self.expect(Token::RParen);
                        return first;
                    }
                }
            }

            Token::LBrace => {
                let block = self.parse_block();
                Expr::Block(block)
            }

            Token::If => return self.parse_if(start),
            Token::Match => return self.parse_match_expr(start),
            Token::Loop => return self.parse_loop(start),
            Token::While => return self.parse_while(start),
            Token::For => return self.parse_for(start),

            Token::Return => {
                self.advance();
                let val = if Self::can_start_expr(self.peek()) {
                    Some(Box::new(self.parse_expr()))
                } else {
                    None
                };
                Expr::Return(val)
            }
            Token::Break => {
                self.advance();
                let val = if Self::can_start_expr(self.peek()) {
                    Some(Box::new(self.parse_expr()))
                } else {
                    None
                };
                Expr::Break(val)
            }
            Token::Continue => {
                self.advance();
                Expr::Continue
            }
            Token::Raise => {
                self.advance();
                let val = self.parse_expr();
                Expr::Raise(Box::new(val))
            }
            Token::Try => {
                self.advance();
                let expr = self.parse_expr();
                Expr::Try(Box::new(expr))
            }

            Token::SelfKw => {
                let ident = Ident {
                    name: "self".to_string(),
                    span: Span::new(self.file_id, self.pos(), self.tokens[self.cursor].span.end),
                };
                self.advance();
                Expr::Path(vec![ident])
            }

            Token::Pipe => {
                return self.parse_closure(start);
            }

            // || — zero-param closure (lexer emits Or for ||)
            Token::Or => {
                self.advance();
                let return_ty = if self.eat(Token::Arrow) {
                    Some(Box::new(self.parse_type()))
                } else {
                    None
                };
                let body = Box::new(self.parse_expr());
                let node = Expr::Closure {
                    params: vec![],
                    return_ty,
                    body,
                };
                return self.spanned(node, start);
            }

            _ => {
                self.error(Expected::Expression);
                self.advance(); // skip the bad token to prevent infinite loops
                Expr::Error
            }
        };
        self.spanned(node, start)
    }

    fn parse_struct_literal(&mut self, path: Vec<Ident>, start: u32) -> Spanned<Expr> {
        self.advance();
        let mut fields = Vec::new();
        let mut rest = None;
        while !self.at(Token::RBrace) && !self.at(Token::Eof) {
            if self.eat(Token::DotDot) {
                rest = Some(Box::new(self.parse_expr()));
                self.eat(Token::Comma);
                break;
            }
            if let Some(name) = self.parse_ident() {
                let value = if self.eat(Token::Colon) {
                    self.parse_expr()
                } else {
                    let ident_expr = Expr::Path(vec![name.clone()]);
                    self.spanned(ident_expr, name.span.start)
                };
                fields.push(FieldInit { name, value });
            } else {
                break;
            }
            if !self.eat(Token::Comma) {
                break;
            }
        }
        self.expect(Token::RBrace);
        let node = Expr::StructLiteral { path, fields, rest };
        self.spanned(node, start)
    }

    // ── Control flow expressions ─────────────────────────────────────────

    fn parse_if(&mut self, start: u32) -> Spanned<Expr> {
        self.advance();
        let condition = Box::new(self.parse_expr_no_struct());
        let then_start = self.pos();
        let then_block = self.parse_block();
        let then_branch = Box::new(self.spanned(Expr::Block(then_block), then_start));

        let else_branch = if self.eat(Token::Else) {
            if self.at(Token::If) {
                let else_start = self.pos();
                Some(Box::new(self.parse_if(else_start)))
            } else {
                let else_start = self.pos();
                let block = self.parse_block();
                Some(Box::new(self.spanned(Expr::Block(block), else_start)))
            }
        } else {
            None
        };

        let node = Expr::If {
            condition,
            then_branch,
            else_branch,
        };
        self.spanned(node, start)
    }

    fn parse_match_expr(&mut self, start: u32) -> Spanned<Expr> {
        self.advance();
        let scrutinee = Box::new(self.parse_expr_no_struct());
        self.expect(Token::LBrace);

        let mut arms = Vec::new();
        while !self.at(Token::RBrace) && !self.at(Token::Eof) {
            let pattern = self.parse_pattern();
            let guard = if self.eat(Token::If) {
                Some(self.parse_expr())
            } else {
                None
            };
            self.expect(Token::FatArrow);
            let body = self.parse_expr();
            let is_block = matches!(body.node, Expr::Block(_) | Expr::If { .. } | Expr::Match { .. });
            arms.push(MatchArm {
                pattern,
                guard,
                body,
            });
            // Comma is optional after block-like expressions
            if !self.eat(Token::Comma) && !is_block {
                break;
            }
        }
        self.expect(Token::RBrace);
        let node = Expr::Match { scrutinee, arms };
        self.spanned(node, start)
    }

    fn parse_loop(&mut self, start: u32) -> Spanned<Expr> {
        self.advance();
        let body_start = self.pos();
        let block = self.parse_block();
        let body = Box::new(self.spanned(Expr::Block(block), body_start));
        let node = Expr::Loop { body };
        self.spanned(node, start)
    }

    fn parse_while(&mut self, start: u32) -> Spanned<Expr> {
        self.advance();
        let condition = Box::new(self.parse_expr_no_struct());
        let body_start = self.pos();
        let block = self.parse_block();
        let body = Box::new(self.spanned(Expr::Block(block), body_start));
        let node = Expr::While { condition, body };
        self.spanned(node, start)
    }

    fn parse_for(&mut self, start: u32) -> Spanned<Expr> {
        self.advance();
        let pattern = self.parse_pattern();
        self.expect(Token::In);
        let iterable = Box::new(self.parse_expr_no_struct());
        let body_start = self.pos();
        let block = self.parse_block();
        let body = Box::new(self.spanned(Expr::Block(block), body_start));
        let node = Expr::For {
            pattern,
            iterable,
            body,
        };
        self.spanned(node, start)
    }

    fn parse_closure(&mut self, start: u32) -> Spanned<Expr> {
        self.advance();
        let params = self.comma_separated(Token::Pipe, |p| {
            let param_start = p.pos();
            // Use parse_single_pattern to avoid |y| being misread as Or pattern
            let pattern = p.parse_single_pattern(param_start);
            let ty = if p.eat(Token::Colon) {
                Some(p.parse_type())
            } else {
                None
            };
            p.spanned(Param { pattern, ty }, param_start)
        });
        let return_ty = if self.eat(Token::Arrow) {
            Some(Box::new(self.parse_type()))
        } else {
            None
        };
        let body = Box::new(self.parse_expr());
        let node = Expr::Closure {
            params,
            return_ty,
            body,
        };
        self.spanned(node, start)
    }
}

// ── Statement & block parsing ────────────────────────────────────────────────

impl<'src> Parser<'src> {
    fn parse_block(&mut self) -> Block {
        self.expect(Token::LBrace);
        let mut stmts = Vec::new();
        let mut tail_expr = None;

        while !self.at(Token::RBrace) && !self.at(Token::Eof) {
            let prev_cursor = self.cursor;
            let stmt_start = self.pos();

            if self.at(Token::Let) {
                stmts.push(self.parse_let(stmt_start));
                if self.cursor == prev_cursor { self.advance(); }
                continue;
            }
            if self.at(Token::Var) {
                stmts.push(self.parse_var(stmt_start));
                if self.cursor == prev_cursor { self.advance(); }
                continue;
            }

            let expr = self.parse_expr();

            if self.at(Token::Assign) {
                self.advance();
                let value = self.parse_expr();
                self.expect(Token::Semicolon);
                let node = Stmt::Assign(AssignStmt {
                    target: expr,
                    value,
                });
                stmts.push(self.spanned(node, stmt_start));
                continue;
            }

            if let Some(op) = Self::assign_op_to_binop(self.peek()) {
                let op_lexeme = self.advance();
                let op_spanned = self.spanned(op, op_lexeme.span.start);
                let value = self.parse_expr();
                self.expect(Token::Semicolon);
                let node = Stmt::AssignOp(AssignOpStmt {
                    target: expr,
                    op: op_spanned,
                    value,
                });
                stmts.push(self.spanned(node, stmt_start));
                continue;
            }

            if self.eat(Token::Semicolon) {
                let node = Stmt::Expr(expr);
                stmts.push(self.spanned(node, stmt_start));
                continue;
            }

            if self.at(Token::RBrace) {
                tail_expr = Some(Box::new(expr));
                break;
            }

            // Missing semicolon — treat as expr statement anyway
            let node = Stmt::Expr(expr);
            stmts.push(self.spanned(node, stmt_start));
            if self.cursor == prev_cursor { self.advance(); }
        }

        self.expect(Token::RBrace);
        Block { stmts, tail_expr }
    }

    fn parse_let(&mut self, start: u32) -> Spanned<Stmt> {
        self.advance();
        let pattern = self.parse_pattern();
        let ty = if self.eat(Token::Colon) {
            Some(self.parse_type())
        } else {
            None
        };
        self.expect(Token::Assign);
        let value = self.parse_expr();
        self.expect(Token::Semicolon);
        let node = Stmt::Let(LetBinding { pattern, ty, value });
        self.spanned(node, start)
    }

    fn parse_var(&mut self, start: u32) -> Spanned<Stmt> {
        self.advance();
        let pattern = self.parse_pattern();
        let ty = if self.eat(Token::Colon) {
            Some(self.parse_type())
        } else {
            None
        };
        let value = if self.eat(Token::Assign) {
            Some(self.parse_expr())
        } else {
            None
        };
        self.expect(Token::Semicolon);
        let node = Stmt::Var(VarBinding { pattern, ty, value });
        self.spanned(node, start)
    }
}

// ── Item parsing ─────────────────────────────────────────────────────────────

impl<'src> Parser<'src> {
    fn parse_attributes(&mut self) -> Vec<Spanned<Attribute>> {
        let mut attrs = Vec::new();
        while self.at(Token::Hash) {
            let attr_start = self.pos();
            self.advance();
            self.expect(Token::LBracket);
            let name = self
                .parse_ident()
                .map(|id| id.name)
                .unwrap_or_else(|| {
                    self.error(Expected::Token(Token::Ident));
                    String::new()
                });
            let args = if self.eat(Token::LParen) {
                let mut args = Vec::new();
                while !self.at(Token::RParen) && !self.at(Token::Eof) {
                    if let Some(id) = self.parse_ident() {
                        args.push(id.name);
                    } else {
                        self.error(Expected::Token(Token::Ident));
                        break;
                    }
                    if !self.eat(Token::Comma) {
                        break;
                    }
                }
                self.expect(Token::RParen);
                args
            } else {
                vec![]
            };
            self.expect(Token::RBracket);
            attrs.push(self.spanned(Attribute { name, args }, attr_start));
        }
        attrs
    }

    fn parse_items(&mut self) -> Vec<Spanned<Item>> {
        let start = self.pos();
        let attributes = self.parse_attributes();
        let is_public = self.eat(Token::Pub);
        let node = match self.peek() {
            Token::Fn => Item::Fn(self.parse_fn_def(is_public, attributes)),
            Token::Struct => Item::Struct(self.parse_struct_def(is_public, attributes)),
            Token::Enum => Item::Enum(self.parse_enum_def(is_public, attributes)),
            Token::Trait => Item::Trait(self.parse_trait_def(is_public, attributes)),
            Token::Impl => Item::Impl(self.parse_impl_block(attributes)),
            Token::Use => {
                return self.parse_use_defs(attributes).into_iter()
                    .map(|u| self.spanned(Item::Use(u), start))
                    .collect();
            }
            _ => {
                self.error(Expected::Item);
                self.synchronize();
                Item::Error
            }
        };
        vec![self.spanned(node, start)]
    }

    fn parse_fn_def(&mut self, is_public: bool, attributes: Vec<Spanned<Attribute>>) -> FnDef {
        self.advance();
        let name = self.parse_ident().unwrap_or_else(|| self.error_ident());
        let generic_params = self.parse_generic_params();
        self.expect(Token::LParen);
        let (self_param, params) = self.parse_fn_params();

        let return_ty = if self.eat(Token::Arrow) {
            Some(self.parse_type())
        } else {
            None
        };

        let effects = self.parse_effects();

        let body = if self.at(Token::LBrace) {
            let body_start = self.pos();
            let block = self.parse_block();
            Some(self.spanned(Expr::Block(block), body_start))
        } else {
            self.eat(Token::Semicolon);
            None
        };

        FnDef {
            name,
            is_public,
            attributes,
            generic_params,
            self_param,
            params,
            return_ty,
            effects,
            body,
        }
    }

    fn parse_fn_params(&mut self) -> (Option<Spanned<SelfParam>>, Vec<Spanned<Param>>) {
        let mut self_param = None;

        if self.at(Token::RParen) {
            self.advance();
            return (None, vec![]);
        }

        let start = self.pos();

        // Check for self parameter variants
        if self.at(Token::SelfKw) {
            self.advance();
            self_param = Some(self.spanned(SelfParam::Owned, start));
            if !self.eat(Token::Comma) {
                self.expect(Token::RParen);
                return (self_param, vec![]);
            }
        } else if self.at(Token::Amp) {
            let saved = self.cursor;
            self.advance(); // consume &
            if self.at(Token::Mut) || self.at(Token::Var) {
                let _saved2 = self.cursor;
                self.advance(); // consume mut/var
                if self.at(Token::SelfKw) {
                    self.advance();
                    self_param = Some(self.spanned(SelfParam::RefMut, start));
                    if !self.eat(Token::Comma) {
                        self.expect(Token::RParen);
                        return (self_param, vec![]);
                    }
                } else {
                    self.cursor = saved;
                }
            } else if self.at(Token::SelfKw) {
                self.advance();
                self_param = Some(self.spanned(SelfParam::Ref, start));
                if !self.eat(Token::Comma) {
                    self.expect(Token::RParen);
                    return (self_param, vec![]);
                }
            } else {
                self.cursor = saved;
            }
        }

        let params = self.comma_separated(Token::RParen, |p| {
            let param_start = p.pos();
            let pattern = p.parse_pattern();
            let ty = if p.eat(Token::Colon) {
                Some(p.parse_type())
            } else {
                None
            };
            p.spanned(Param { pattern, ty }, param_start)
        });

        (self_param, params)
    }

    fn parse_generic_params(&mut self) -> Vec<Spanned<GenericParam>> {
        if !self.at(Token::Lt) {
            return vec![];
        }
        self.advance();
        self.comma_separated(Token::Gt, |p| {
            let start = p.pos();
            let name = p.parse_ident().unwrap_or_else(|| p.error_ident());
            let mut bounds = Vec::new();
            if p.eat(Token::Colon) {
                bounds.push(p.parse_type());
                while p.eat(Token::Plus) {
                    bounds.push(p.parse_type());
                }
            }
            p.spanned(GenericParam { name, bounds }, start)
        })
    }

    fn parse_struct_def(&mut self, is_public: bool, attributes: Vec<Spanned<Attribute>>) -> StructDef {
        self.advance();
        let name = self.parse_ident().unwrap_or_else(|| self.error_ident());
        let generic_params = self.parse_generic_params();
        let fields = self.parse_struct_fields();
        StructDef {
            name,
            is_public,
            attributes,
            generic_params,
            fields,
        }
    }

    fn parse_struct_fields(&mut self) -> StructFields {
        if self.at(Token::LBrace) {
            self.advance();
            let fields = self.comma_separated(Token::RBrace, |p| {
                let is_public = p.eat(Token::Pub);
                let name = p.parse_ident().unwrap_or_else(|| p.error_ident());
                p.expect(Token::Colon);
                let ty = p.parse_type();
                FieldDef { name, ty, is_public }
            });
            StructFields::Named(fields)
        } else if self.at(Token::LParen) {
            self.advance();
            let fields = self.comma_separated(Token::RParen, |p| {
                let is_public = p.eat(Token::Pub);
                let ty = p.parse_type();
                (is_public, ty)
            });
            self.eat(Token::Semicolon);
            StructFields::Positional(fields)
        } else {
            self.eat(Token::Semicolon);
            StructFields::Unit
        }
    }

    fn parse_enum_def(&mut self, is_public: bool, attributes: Vec<Spanned<Attribute>>) -> EnumDef {
        self.advance();
        let name = self.parse_ident().unwrap_or_else(|| self.error_ident());
        let generic_params = self.parse_generic_params();
        self.expect(Token::LBrace);
        let variants = self.comma_separated(Token::RBrace, |p| {
            let var_start = p.pos();
            let var_name = p.parse_ident().unwrap_or_else(|| p.error_ident());
            let fields = p.parse_struct_fields();
            p.spanned(
                Variant {
                    name: var_name,
                    fields,
                },
                var_start,
            )
        });
        EnumDef {
            name,
            is_public,
            attributes,
            generic_params,
            variants,
        }
    }

    fn parse_trait_def(&mut self, is_public: bool, attributes: Vec<Spanned<Attribute>>) -> TraitDef {
        self.advance();
        let name = self.parse_ident().unwrap_or_else(|| self.error_ident());
        let generic_params = self.parse_generic_params();
        self.expect(Token::LBrace);
        let mut methods = Vec::new();
        while !self.at(Token::RBrace) && !self.at(Token::Eof) {
            let method_start = self.pos();
            let method_attrs = self.parse_attributes();
            let is_pub = self.eat(Token::Pub);
            if self.at(Token::Fn) {
                let fn_def = self.parse_fn_def(is_pub, method_attrs);
                methods.push(self.spanned(fn_def, method_start));
            } else {
                self.error(Expected::Token(Token::Fn));
                self.synchronize();
            }
        }
        self.expect(Token::RBrace);
        TraitDef {
            name,
            is_public,
            attributes,
            generic_params,
            methods,
        }
    }

    fn parse_impl_block(&mut self, attributes: Vec<Spanned<Attribute>>) -> ImplBlock {
        self.advance();
        let generic_params = self.parse_generic_params();
        let first_ty = self.parse_type();

        let (trait_ty, self_ty) = if self.eat(Token::For) {
            let self_ty = self.parse_type();
            (Some(first_ty), self_ty)
        } else {
            (None, first_ty)
        };

        self.expect(Token::LBrace);
        let mut methods = Vec::new();
        while !self.at(Token::RBrace) && !self.at(Token::Eof) {
            let method_start = self.pos();
            let method_attrs = self.parse_attributes();
            let is_pub = self.eat(Token::Pub);
            if self.at(Token::Fn) {
                let fn_def = self.parse_fn_def(is_pub, method_attrs);
                methods.push(self.spanned(fn_def, method_start));
            } else {
                self.error(Expected::Token(Token::Fn));
                self.synchronize();
            }
        }
        self.expect(Token::RBrace);

        ImplBlock {
            attributes,
            generic_params,
            trait_ty,
            self_ty,
            methods,
        }
    }

    fn parse_use_defs(&mut self, attributes: Vec<Spanned<Attribute>>) -> Vec<UseDef> {
        self.advance();

        // Parse path segments with lookahead for grouped imports.
        // Unlike parse_path, we peek after :: to detect { before consuming.
        let mut prefix = Vec::new();
        if let Some(first) = self.parse_ident() {
            prefix.push(first);
            while self.at(Token::ColonColon) {
                if self.peek_next() == Token::LBrace {
                    self.advance(); // consume ::
                    break;
                }
                self.advance(); // consume ::
                if let Some(next) = self.parse_ident() {
                    prefix.push(next);
                } else {
                    break;
                }
            }
        }

        if self.eat(Token::LBrace) {
            let mut results = Vec::new();
            loop {
                if self.at(Token::RBrace) {
                    break;
                }
                if let Some(name) = self.parse_ident() {
                    let mut full_path = prefix.clone();
                    full_path.push(name);
                    results.push(UseDef { attributes: attributes.clone(), path: full_path, alias: None });
                }
                if !self.eat(Token::Comma) {
                    break;
                }
            }
            self.expect(Token::RBrace);
            self.expect(Token::Semicolon);
            results
        } else {
            let alias = if self.eat(Token::As) { self.parse_ident() } else { None };
            self.expect(Token::Semicolon);
            vec![UseDef { attributes, path: prefix, alias }]
        }
    }

    // ── Module ───────────────────────────────────────────────────────────

    /// Try to parse `level L0|L1|L2;` at the start of a file.
    /// Returns `None` if the first token is not `level`.
    fn try_parse_level(&mut self) -> Option<Spanned<Level>> {
        if self.peek() != Token::Ident {
            return None;
        }
        let lexeme = self.tokens[self.cursor];
        if self.text(lexeme) != "level" {
            return None;
        }
        let start = self.pos();
        self.advance();

        if self.peek() != Token::Ident {
            self.error(Expected::Identifier);
            return None;
        }
        let level_lexeme = self.advance();
        let level_val = match self.text(level_lexeme) {
            "L0" => Level::L0,
            "L1" => Level::L1,
            "L2" => Level::L2,
            _ => {
                self.diagnostics.push(Diagnostic {
                    span: level_lexeme.span,
                    kind: DiagnosticKind::Unexpected {
                        expected: Expected::Identifier,
                        found: Token::Ident,
                    },
                });
                return None;
            }
        };

        self.expect(Token::Semicolon);
        let span = self.span_from(start);
        let id = self.id_gen.next();
        Some(Spanned { span, id, node: level_val })
    }

    fn into_module(mut self) -> (ParseResult, NodeIdGen) {
        let level = self.try_parse_level();
        let mut items = Vec::new();
        while !self.at(Token::Eof) {
            let prev_cursor = self.cursor;
            items.extend(self.parse_items());
            if self.cursor == prev_cursor {
                self.advance();
            }
        }
        let diagnostics = self.diagnostics;
        let result = ParseResult {
            module: Module {
                level,
                items,
                span: Span::new(self.file_id, 0, self.source.len() as u32),
            },
            diagnostics,
        };
        (result, self.id_gen)
    }
}

// ── Diagnostics ──────────────────────────────────────────────────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Expected {
    Token(Token),
    Item,
    Expression,
    Statement,
    Type,
    Pattern,
    Identifier,
    Param,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub span: Span,
    pub kind: DiagnosticKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiagnosticKind {
    Unexpected { expected: Expected, found: Token },
    Unterminated { open: Token, open_span: Span },
    Duplicate { what: Token },
}

pub struct ParseResult {
    pub module: Module,
    pub diagnostics: Vec<Diagnostic>,
}

impl ParseResult {
    pub fn has_errors(&self) -> bool {
        !self.diagnostics.is_empty()
    }
}

// ── Tests ────────────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;

    fn parse_ok(source: &str) -> Module {
        let result = parse(source);
        assert!(
            !result.has_errors(),
            "unexpected errors: {:?}",
            result.diagnostics
        );
        result.module
    }

    fn parse_single_item(source: &str) -> Item {
        let module = parse_ok(source);
        assert_eq!(module.items.len(), 1);
        module.items.into_iter().next().unwrap().node
    }

    fn parse_expr_str(source: &str) -> Expr {
        let wrapped = format!("fn _test() {{ {} }}", source);
        let item = parse_single_item(&wrapped);
        match item {
            Item::Fn(f) => match f.body.unwrap().node {
                Expr::Block(block) => {
                    if let Some(tail) = block.tail_expr {
                        tail.node
                    } else if let Some(last) = block.stmts.into_iter().last() {
                        match last.node {
                            Stmt::Expr(e) => e.node,
                            other => panic!("expected expr stmt, got {:?}", other),
                        }
                    } else {
                        panic!("empty block");
                    }
                }
                other => other,
            },
            _ => panic!("expected fn"),
        }
    }

    // ── Types ────────────────────────────────────────────────────────────

    #[test]
    fn type_simple_named() {
        let item = parse_single_item("fn f(x: i32) {}");
        match item {
            Item::Fn(f) => {
                let ty = f.params[0].node.ty.as_ref().unwrap();
                match &ty.node {
                    TypeExpr::Named { path, type_args } => {
                        assert_eq!(path[0].name, "i32");
                        assert!(type_args.is_empty());
                    }
                    other => panic!("expected Named, got {:?}", other),
                }
            }
            _ => panic!("expected fn"),
        }
    }

    #[test]
    fn type_generic() {
        let item = parse_single_item("fn f(x: Vec<i32>) {}");
        match item {
            Item::Fn(f) => {
                let ty = f.params[0].node.ty.as_ref().unwrap();
                match &ty.node {
                    TypeExpr::Named { path, type_args } => {
                        assert_eq!(path[0].name, "Vec");
                        assert_eq!(type_args.len(), 1);
                    }
                    other => panic!("expected Named, got {:?}", other),
                }
            }
            _ => panic!("expected fn"),
        }
    }

    #[test]
    fn type_reference() {
        let item = parse_single_item("fn f(x: &var i32) {}");
        match item {
            Item::Fn(f) => {
                let ty = f.params[0].node.ty.as_ref().unwrap();
                assert!(matches!(ty.node, TypeExpr::RefMut(_)));
            }
            _ => panic!("expected fn"),
        }
    }

    // ── Expressions ──────────────────────────────────────────────────────

    #[test]
    fn expr_int_literal() {
        match parse_expr_str("42") {
            Expr::Literal(Literal::Int(42)) => {}
            other => panic!("expected Int(42), got {:?}", other),
        }
    }

    #[test]
    fn expr_binary_precedence() {
        match parse_expr_str("1 + 2 * 3") {
            Expr::Binary { left, op, right } => {
                assert_eq!(op.node, BinOp::Add);
                assert!(matches!(left.node, Expr::Literal(Literal::Int(1))));
                match right.node {
                    Expr::Binary { left, op, right } => {
                        assert_eq!(op.node, BinOp::Mul);
                        assert!(matches!(left.node, Expr::Literal(Literal::Int(2))));
                        assert!(matches!(right.node, Expr::Literal(Literal::Int(3))));
                    }
                    other => panic!("expected binary, got {:?}", other),
                }
            }
            other => panic!("expected binary, got {:?}", other),
        }
    }

    #[test]
    fn expr_unary() {
        match parse_expr_str("-x") {
            Expr::Unary { op, operand } => {
                assert_eq!(op.node, UnaryOp::Neg);
                assert!(matches!(operand.node, Expr::Path(_)));
            }
            other => panic!("expected unary, got {:?}", other),
        }
    }

    #[test]
    fn expr_call() {
        match parse_expr_str("foo(1, 2)") {
            Expr::Call { callee, args } => {
                assert!(matches!(callee.node, Expr::Path(_)));
                assert_eq!(args.len(), 2);
            }
            other => panic!("expected call, got {:?}", other),
        }
    }

    #[test]
    fn expr_method_call() {
        match parse_expr_str("x.foo(1)") {
            Expr::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                assert!(matches!(receiver.node, Expr::Path(_)));
                assert_eq!(method.name, "foo");
                assert_eq!(args.len(), 1);
            }
            other => panic!("expected method call, got {:?}", other),
        }
    }

    #[test]
    fn expr_field_access() {
        match parse_expr_str("x.y") {
            Expr::Field { object, field } => {
                assert!(matches!(object.node, Expr::Path(_)));
                assert_eq!(field.name, "y");
            }
            other => panic!("expected field, got {:?}", other),
        }
    }

    #[test]
    fn expr_index() {
        match parse_expr_str("x[0]") {
            Expr::Index { object, index } => {
                assert!(matches!(object.node, Expr::Path(_)));
                assert!(matches!(index.node, Expr::Literal(Literal::Int(0))));
            }
            other => panic!("expected index, got {:?}", other),
        }
    }

    #[test]
    fn expr_propagate() {
        match parse_expr_str("x?") {
            Expr::Propagate(inner) => {
                assert!(matches!(inner.node, Expr::Path(_)));
            }
            other => panic!("expected propagate, got {:?}", other),
        }
    }

    #[test]
    fn expr_if() {
        let expr = parse_expr_str("if x { 1 } else { 2 }");
        assert!(matches!(expr, Expr::If { .. }));
    }

    #[test]
    fn expr_tuple() {
        match parse_expr_str("(1, 2, 3)") {
            Expr::Tuple(elems) => assert_eq!(elems.len(), 3),
            other => panic!("expected tuple, got {:?}", other),
        }
    }

    #[test]
    fn expr_grouped_parens() {
        match parse_expr_str("(1 + 2) * 3") {
            Expr::Binary { left, op, right } => {
                assert_eq!(op.node, BinOp::Mul);
                assert!(matches!(left.node, Expr::Binary { .. }));
                assert!(matches!(right.node, Expr::Literal(Literal::Int(3))));
            }
            other => panic!("expected binary, got {:?}", other),
        }
    }

    #[test]
    fn expr_string_literal() {
        match parse_expr_str(r#""hello""#) {
            Expr::Literal(Literal::String(s)) => assert_eq!(s, "hello"),
            other => panic!("expected string, got {:?}", other),
        }
    }

    #[test]
    fn expr_chained_method_calls() {
        match parse_expr_str("a.b().c()") {
            Expr::MethodCall {
                receiver, method, ..
            } => {
                assert_eq!(method.name, "c");
                assert!(matches!(receiver.node, Expr::MethodCall { .. }));
            }
            other => panic!("expected chained method calls, got {:?}", other),
        }
    }

    // ── Statements ───────────────────────────────────────────────────────

    #[test]
    fn stmt_let() {
        let item = parse_single_item("fn f() { let x = 1; }");
        match item {
            Item::Fn(f) => match f.body.unwrap().node {
                Expr::Block(block) => {
                    assert_eq!(block.stmts.len(), 1);
                    assert!(matches!(block.stmts[0].node, Stmt::Let(_)));
                }
                _ => panic!("expected block"),
            },
            _ => panic!("expected fn"),
        }
    }

    #[test]
    fn stmt_var_no_init() {
        let item = parse_single_item("fn f() { var x: i32; }");
        match item {
            Item::Fn(f) => match f.body.unwrap().node {
                Expr::Block(block) => match &block.stmts[0].node {
                    Stmt::Var(v) => {
                        assert!(v.ty.is_some());
                        assert!(v.value.is_none());
                    }
                    other => panic!("expected var, got {:?}", other),
                },
                _ => panic!("expected block"),
            },
            _ => panic!("expected fn"),
        }
    }

    #[test]
    fn stmt_assign() {
        let item = parse_single_item("fn f() { x = 1; }");
        match item {
            Item::Fn(f) => match f.body.unwrap().node {
                Expr::Block(block) => {
                    assert!(matches!(block.stmts[0].node, Stmt::Assign(_)));
                }
                _ => panic!("expected block"),
            },
            _ => panic!("expected fn"),
        }
    }

    #[test]
    fn stmt_assign_op() {
        let item = parse_single_item("fn f() { x += 1; }");
        match item {
            Item::Fn(f) => match f.body.unwrap().node {
                Expr::Block(block) => match &block.stmts[0].node {
                    Stmt::AssignOp(a) => assert_eq!(a.op.node, BinOp::Add),
                    other => panic!("expected assign op, got {:?}", other),
                },
                _ => panic!("expected block"),
            },
            _ => panic!("expected fn"),
        }
    }

    #[test]
    fn block_with_tail_expr() {
        let item = parse_single_item("fn f() { let x = 1; x }");
        match item {
            Item::Fn(f) => match f.body.unwrap().node {
                Expr::Block(block) => {
                    assert_eq!(block.stmts.len(), 1);
                    assert!(block.tail_expr.is_some());
                }
                _ => panic!("expected block"),
            },
            _ => panic!("expected fn"),
        }
    }

    // ── Items ────────────────────────────────────────────────────────────

    #[test]
    fn item_simple_fn() {
        let item = parse_single_item("fn add(x: i32, y: i32) -> i32 { x + y }");
        match item {
            Item::Fn(f) => {
                assert_eq!(f.name.name, "add");
                assert_eq!(f.params.len(), 2);
                assert!(f.return_ty.is_some());
                assert!(f.body.is_some());
            }
            _ => panic!("expected fn"),
        }
    }

    #[test]
    fn item_fn_effects() {
        let item = parse_single_item("fn read() throws blocking {}");
        match item {
            Item::Fn(f) => {
                assert!(f.effects.throws.is_some());
                assert!(f.effects.blocking.is_some());
            }
            _ => panic!("expected fn"),
        }
    }

    #[test]
    fn item_fn_self_param() {
        let item = parse_single_item("fn method(&self, x: i32) {}");
        match item {
            Item::Fn(f) => {
                assert_eq!(f.self_param.unwrap().node, SelfParam::Ref);
                assert_eq!(f.params.len(), 1);
            }
            _ => panic!("expected fn"),
        }
    }

    #[test]
    fn item_fn_mut_self() {
        let item = parse_single_item("fn method(&var self) {}");
        match item {
            Item::Fn(f) => {
                assert_eq!(f.self_param.unwrap().node, SelfParam::RefMut);
            }
            _ => panic!("expected fn"),
        }
    }

    #[test]
    fn item_struct_named() {
        let item = parse_single_item("struct Point { x: f64, y: f64 }");
        match item {
            Item::Struct(s) => {
                assert_eq!(s.name.name, "Point");
                match s.fields {
                    StructFields::Named(f) => assert_eq!(f.len(), 2),
                    _ => panic!("expected named fields"),
                }
            }
            _ => panic!("expected struct"),
        }
    }

    #[test]
    fn item_struct_positional() {
        let item = parse_single_item("struct Pair(i32, i32);");
        match item {
            Item::Struct(s) => match s.fields {
                StructFields::Positional(types) => assert_eq!(types.len(), 2),
                _ => panic!("expected positional"),
            },
            _ => panic!("expected struct"),
        }
    }

    #[test]
    fn item_struct_unit() {
        let item = parse_single_item("struct Unit;");
        match item {
            Item::Struct(s) => assert!(matches!(s.fields, StructFields::Unit)),
            _ => panic!("expected struct"),
        }
    }

    #[test]
    fn item_enum() {
        let item = parse_single_item("enum Option<T> { Some(T), None }");
        match item {
            Item::Enum(e) => {
                assert_eq!(e.name.name, "Option");
                assert_eq!(e.generic_params.len(), 1);
                assert_eq!(e.variants.len(), 2);
                assert_eq!(e.variants[0].node.name.name, "Some");
                assert_eq!(e.variants[1].node.name.name, "None");
            }
            _ => panic!("expected enum"),
        }
    }

    #[test]
    fn item_trait() {
        let item = parse_single_item("trait Display { fn fmt(&self) -> String; }");
        match item {
            Item::Trait(t) => {
                assert_eq!(t.name.name, "Display");
                assert_eq!(t.methods.len(), 1);
                assert!(t.methods[0].node.body.is_none());
            }
            _ => panic!("expected trait"),
        }
    }

    #[test]
    fn item_impl_inherent() {
        let item =
            parse_single_item("impl Point { fn new() -> Point { Point { x: 0.0, y: 0.0 } } }");
        match item {
            Item::Impl(i) => {
                assert!(i.trait_ty.is_none());
                assert_eq!(i.methods.len(), 1);
            }
            _ => panic!("expected impl"),
        }
    }

    #[test]
    fn item_impl_trait() {
        let item = parse_single_item("impl Display for Point { fn fmt(&self) -> String { } }");
        match item {
            Item::Impl(i) => {
                assert!(i.trait_ty.is_some());
                match &i.trait_ty.as_ref().unwrap().node {
                    TypeExpr::Named { path, .. } => assert_eq!(path[0].name, "Display"),
                    _ => panic!("expected named trait"),
                }
            }
            _ => panic!("expected impl"),
        }
    }

    #[test]
    fn item_use() {
        let item = parse_single_item("use std::io::Read;");
        match item {
            Item::Use(u) => {
                assert_eq!(u.path.len(), 3);
                assert_eq!(u.path[0].name, "std");
                assert_eq!(u.path[2].name, "Read");
                assert!(u.alias.is_none());
            }
            _ => panic!("expected use"),
        }
    }

    #[test]
    fn item_use_alias() {
        let item = parse_single_item("use std::io::Read as StdRead;");
        match item {
            Item::Use(u) => {
                assert_eq!(u.alias.as_ref().unwrap().name, "StdRead");
            }
            _ => panic!("expected use"),
        }
    }

    #[test]
    fn item_use_group() {
        let module = parse_ok("use service::{Shop, Cart};");
        assert_eq!(module.items.len(), 2);
        match &module.items[0].node {
            Item::Use(u) => {
                assert_eq!(u.path.len(), 2);
                assert_eq!(u.path[0].name, "service");
                assert_eq!(u.path[1].name, "Shop");
                assert!(u.alias.is_none());
            }
            _ => panic!("expected use"),
        }
        match &module.items[1].node {
            Item::Use(u) => {
                assert_eq!(u.path.len(), 2);
                assert_eq!(u.path[0].name, "service");
                assert_eq!(u.path[1].name, "Cart");
                assert!(u.alias.is_none());
            }
            _ => panic!("expected use"),
        }
    }

    #[test]
    fn item_use_group_trailing_comma() {
        let module = parse_ok("use service::{Shop, Cart,};");
        assert_eq!(module.items.len(), 2);
        match &module.items[0].node {
            Item::Use(u) => assert_eq!(u.path[1].name, "Shop"),
            _ => panic!("expected use"),
        }
        match &module.items[1].node {
            Item::Use(u) => assert_eq!(u.path[1].name, "Cart"),
            _ => panic!("expected use"),
        }
    }

    #[test]
    fn item_use_group_deep_path() {
        let module = parse_ok("use a::b::{C, D};");
        assert_eq!(module.items.len(), 2);
        match &module.items[0].node {
            Item::Use(u) => {
                assert_eq!(u.path.len(), 3);
                assert_eq!(u.path[0].name, "a");
                assert_eq!(u.path[1].name, "b");
                assert_eq!(u.path[2].name, "C");
            }
            _ => panic!("expected use"),
        }
    }

    // ── Patterns ─────────────────────────────────────────────────────────

    #[test]
    fn pattern_tuple_destructure() {
        let item = parse_single_item("fn f() { let (a, b) = pair; }");
        match item {
            Item::Fn(f) => match f.body.unwrap().node {
                Expr::Block(block) => match &block.stmts[0].node {
                    Stmt::Let(l) => assert!(matches!(l.pattern.node, Pattern::Tuple(_))),
                    other => panic!("expected let, got {:?}", other),
                },
                _ => panic!("expected block"),
            },
            _ => panic!("expected fn"),
        }
    }

    #[test]
    fn pattern_struct_destructure() {
        let item = parse_single_item("fn f() { let Point { x, y } = p; }");
        match item {
            Item::Fn(f) => match f.body.unwrap().node {
                Expr::Block(block) => match &block.stmts[0].node {
                    Stmt::Let(l) => match &l.pattern.node {
                        Pattern::Struct { path, fields, rest } => {
                            assert_eq!(path[0].name, "Point");
                            assert_eq!(fields.len(), 2);
                            assert!(!rest);
                        }
                        other => panic!("expected struct pattern, got {:?}", other),
                    },
                    other => panic!("expected let, got {:?}", other),
                },
                _ => panic!("expected block"),
            },
            _ => panic!("expected fn"),
        }
    }

    #[test]
    fn match_with_variant_patterns() {
        let item = parse_single_item("fn f() { match x { Some(v) => v, None => 0 } }");
        match item {
            Item::Fn(f) => match f.body.unwrap().node {
                Expr::Block(block) => match block.tail_expr.unwrap().node {
                    Expr::Match { arms, .. } => assert_eq!(arms.len(), 2),
                    other => panic!("expected match, got {:?}", other),
                },
                _ => panic!("expected block"),
            },
            _ => panic!("expected fn"),
        }
    }

    // ── Integration ──────────────────────────────────────────────────────

    #[test]
    fn integration_multi_item() {
        let source = r#"
            struct Point {
                x: f64,
                y: f64,
            }

            fn add(a: Point, b: Point) -> Point {
                Point {
                    x: a.x + b.x,
                    y: a.y + b.y,
                }
            }

            fn main() {
                let p1 = Point { x: 1.0, y: 2.0 };
                let p2 = Point { x: 3.0, y: 4.0 };
                let sum = add(p1, p2);
            }
        "#;
        let module = parse_ok(source);
        assert_eq!(module.items.len(), 3);
        assert!(matches!(module.items[0].node, Item::Struct(_)));
        assert!(matches!(module.items[1].node, Item::Fn(_)));
        assert!(matches!(module.items[2].node, Item::Fn(_)));
    }

    #[test]
    fn error_recovery_bad_item() {
        let result = parse("@@@ fn f() {}");
        assert!(result.has_errors());
        assert!(result.module.items.len() >= 1);
    }

    // ── Visibility ──────────────────────────────────────────────────────

    #[test]
    fn pub_fn_sets_is_public() {
        let item = parse_single_item("pub fn add(x: i32, y: i32) -> i32 { x + y }");
        match item {
            Item::Fn(f) => {
                assert!(f.is_public);
                assert_eq!(f.name.name, "add");
            }
            _ => panic!("expected fn"),
        }
    }

    #[test]
    fn fn_without_pub_is_not_public() {
        let item = parse_single_item("fn add(x: i32) -> i32 { x }");
        match item {
            Item::Fn(f) => assert!(!f.is_public),
            _ => panic!("expected fn"),
        }
    }

    #[test]
    fn pub_struct_sets_is_public() {
        let item = parse_single_item("pub struct Point { x: i32, y: i32 }");
        match item {
            Item::Struct(s) => {
                assert!(s.is_public);
                assert_eq!(s.name.name, "Point");
            }
            _ => panic!("expected struct"),
        }
    }

    #[test]
    fn pub_enum_sets_is_public() {
        let item = parse_single_item("pub enum Color { Red, Green, Blue }");
        match item {
            Item::Enum(e) => {
                assert!(e.is_public);
                assert_eq!(e.name.name, "Color");
            }
            _ => panic!("expected enum"),
        }
    }

    #[test]
    fn pub_trait_sets_is_public() {
        let item = parse_single_item("pub trait Show { fn show(&self) -> String; }");
        match item {
            Item::Trait(t) => {
                assert!(t.is_public);
                assert_eq!(t.name.name, "Show");
            }
            _ => panic!("expected trait"),
        }
    }

    #[test]
    fn parse_with_shared_ids() {
        let mut ids = NodeIdGen::new();
        let r1 = parse_with_ids("fn a() {}", &mut ids);
        let r2 = parse_with_ids("fn b() {}", &mut ids);
        assert!(!r1.has_errors());
        assert!(!r2.has_errors());
        // NodeIds should not overlap — all ids in r2 should be > all in r1
        let max_r1 = r1.module.items[0].id;
        let min_r2 = r2.module.items[0].id;
        assert!(min_r2.0 > max_r1.0, "shared NodeIdGen should produce unique ids across files");
    }

    // ── Level declaration ────────────────────────────────────────────────

    #[test]
    fn level_l1_parsed() {
        let m = parse_ok("level L1;\nfn main() {}");
        let level = m.level.expect("level should be Some");
        assert_eq!(level.node, Level::L1);
    }

    #[test]
    fn level_l0_parsed() {
        let m = parse_ok("level L0;\nfn main() {}");
        let level = m.level.expect("level should be Some");
        assert_eq!(level.node, Level::L0);
    }

    #[test]
    fn level_l2_parsed() {
        let m = parse_ok("level L2;\nfn main() {}");
        let level = m.level.expect("level should be Some");
        assert_eq!(level.node, Level::L2);
    }

    #[test]
    fn no_level_is_none() {
        let m = parse_ok("fn main() {}");
        assert!(m.level.is_none());
    }

    #[test]
    fn level_after_item_not_parsed_as_level() {
        // "fn level() {}" — `level` used as function name, not declaration
        let m = parse_ok("fn level() {}");
        assert!(m.level.is_none());
        assert_eq!(m.items.len(), 1);
    }

    // ── Attributes ──────────────────────────────────────────────────────

    #[test]
    fn attribute_on_fn() {
        let item = parse_single_item("#[allow(unused_binding)] fn foo() {}");
        match item {
            Item::Fn(f) => {
                assert_eq!(f.attributes.len(), 1);
                assert_eq!(f.attributes[0].node.name, "allow");
                assert_eq!(f.attributes[0].node.args, vec!["unused_binding"]);
            }
            other => panic!("expected Fn, got {:?}", other),
        }
    }

    #[test]
    fn attribute_multiple_args() {
        let item = parse_single_item("#[allow(unused_binding, float_equality)] fn foo() {}");
        match item {
            Item::Fn(f) => {
                assert_eq!(f.attributes.len(), 1);
                assert_eq!(f.attributes[0].node.args, vec!["unused_binding", "float_equality"]);
            }
            other => panic!("expected Fn, got {:?}", other),
        }
    }

    #[test]
    fn attribute_before_pub() {
        let item = parse_single_item("#[allow(unused_binding)] pub fn foo() {}");
        match item {
            Item::Fn(f) => {
                assert!(f.is_public);
                assert_eq!(f.attributes.len(), 1);
            }
            other => panic!("expected Fn, got {:?}", other),
        }
    }

    #[test]
    fn multiple_attributes() {
        let item = parse_single_item("#[allow(unused_binding)] #[allow(float_equality)] fn foo() {}");
        match item {
            Item::Fn(f) => {
                assert_eq!(f.attributes.len(), 2);
            }
            other => panic!("expected Fn, got {:?}", other),
        }
    }

    #[test]
    fn attribute_no_args() {
        let item = parse_single_item("#[deprecated] fn foo() {}");
        match item {
            Item::Fn(f) => {
                assert_eq!(f.attributes.len(), 1);
                assert_eq!(f.attributes[0].node.name, "deprecated");
                assert!(f.attributes[0].node.args.is_empty());
            }
            other => panic!("expected Fn, got {:?}", other),
        }
    }

    #[test]
    fn no_attributes_is_empty_vec() {
        let item = parse_single_item("fn foo() {}");
        match item {
            Item::Fn(f) => {
                assert!(f.attributes.is_empty());
            }
            other => panic!("expected Fn, got {:?}", other),
        }
    }

    // ── Nested generics (>> splitting) ──────────────────────────────

    #[test]
    fn nested_generic_type_args() {
        let item = parse_single_item("fn f(x: Option<Result<i32, String>>) {}");
        match item {
            Item::Fn(f) => {
                let param_ty = &f.params[0].node.ty.as_ref().unwrap().node;
                match param_ty {
                    TypeExpr::Named { path, type_args } => {
                        assert_eq!(path.last().unwrap().name, "Option");
                        assert_eq!(type_args.len(), 1);
                        match &type_args[0].node {
                            TypeExpr::Named { path, type_args } => {
                                assert_eq!(path.last().unwrap().name, "Result");
                                assert_eq!(type_args.len(), 2);
                            }
                            other => panic!("expected Named, got {:?}", other),
                        }
                    }
                    other => panic!("expected Named, got {:?}", other),
                }
            }
            other => panic!("expected Fn, got {:?}", other),
        }
    }

    #[test]
    fn triple_nested_generic() {
        let item = parse_single_item("fn f(x: Option<Option<Option<i32>>>) {}");
        match item {
            Item::Fn(f) => {
                let param_ty = &f.params[0].node.ty.as_ref().unwrap().node;
                match param_ty {
                    TypeExpr::Named { path, type_args } => {
                        assert_eq!(path.last().unwrap().name, "Option");
                        assert_eq!(type_args.len(), 1);
                        // Second level
                        match &type_args[0].node {
                            TypeExpr::Named { path, type_args } => {
                                assert_eq!(path.last().unwrap().name, "Option");
                                assert_eq!(type_args.len(), 1);
                                // Third level
                                match &type_args[0].node {
                                    TypeExpr::Named { path, .. } => {
                                        assert_eq!(path.last().unwrap().name, "Option");
                                    }
                                    other => panic!("expected Named, got {:?}", other),
                                }
                            }
                            other => panic!("expected Named, got {:?}", other),
                        }
                    }
                    other => panic!("expected Named, got {:?}", other),
                }
            }
            other => panic!("expected Fn, got {:?}", other),
        }
    }

    #[test]
    fn shr_in_expression_still_works() {
        let expr = parse_expr_str("8 >> 2");
        match expr {
            Expr::Binary { op, .. } => assert_eq!(op.node, BinOp::Shr),
            other => panic!("expected Binary, got {:?}", other),
        }
    }

    // ── pub on struct fields ────────────────────────────────────────────

    #[test]
    fn pub_named_field() {
        let item = parse_single_item("struct Point { pub x: i32, y: i32 }");
        let Item::Struct(s) = item else {
            panic!("expected struct");
        };
        let StructFields::Named(fields) = s.fields else {
            panic!("expected named");
        };
        assert!(fields[0].is_public, "x should be public");
        assert!(!fields[1].is_public, "y should be private");
    }

    #[test]
    fn pub_positional_field() {
        let item = parse_single_item("struct Pair(pub i32, i32);");
        let Item::Struct(s) = item else {
            panic!("expected struct");
        };
        let StructFields::Positional(fields) = s.fields else {
            panic!("expected positional");
        };
        assert!(fields[0].0, "first field should be public");
        assert!(!fields[1].0, "second field should be private");
    }

    #[test]
    fn pub_on_enum_variant_field_parses() {
        let module = parse_ok("enum Foo { Bar { pub x: i32 }, Baz(pub i32) }");
        assert_eq!(module.items.len(), 1);
    }

    #[test]
    fn all_fields_default_private() {
        let item = parse_single_item("struct Point { x: i32, y: i32 }");
        let Item::Struct(s) = item else {
            panic!("expected struct");
        };
        let StructFields::Named(fields) = s.fields else {
            panic!("expected named");
        };
        assert!(!fields[0].is_public);
        assert!(!fields[1].is_public);
    }

    // ── &var syntax ─────────────────────────────────────────────────────

    #[test]
    fn type_ref_var_parses_as_ref_mut() {
        let item = parse_single_item("fn foo(x: &var Foo) {}");
        match item {
            Item::Fn(f) => {
                let ty = f.params[0].node.ty.as_ref().unwrap();
                assert!(matches!(ty.node, TypeExpr::RefMut(_)));
            }
            _ => panic!("expected fn"),
        }
    }

    #[test]
    fn self_ref_var_parses_as_ref_mut() {
        let item = parse_single_item("fn bar(&var self) {}");
        match item {
            Item::Fn(f) => {
                assert_eq!(f.self_param.unwrap().node, SelfParam::RefMut);
            }
            _ => panic!("expected fn"),
        }
    }

    #[test]
    fn type_ref_mut_still_parses() {
        // backward compat: &mut should still work
        let item = parse_single_item("fn foo(x: &mut Foo) {}");
        match item {
            Item::Fn(f) => {
                let ty = f.params[0].node.ty.as_ref().unwrap();
                assert!(matches!(ty.node, TypeExpr::RefMut(_)));
            }
            _ => panic!("expected fn"),
        }
    }

    #[test]
    fn var_pattern_in_param() {
        let item = parse_single_item("fn foo(var x: i32) {}");
        match item {
            Item::Fn(f) => {
                assert!(matches!(
                    f.params[0].node.pattern.node,
                    Pattern::Binding { mutable: true, .. }
                ));
            }
            _ => panic!("expected fn"),
        }
    }
}
