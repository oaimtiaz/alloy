pub mod token;

use crate::common::{FileId, Span};
use token::{Lexeme, Token};

/// Tokenize source text into a sequence of lexemes (synthetic FileId(0)).
pub fn lex(source: &str) -> Vec<Lexeme> {
    lex_with_file_id(source, FileId(0))
}

/// Tokenize source text, tagging every span with the given `FileId`.
pub fn lex_with_file_id(source: &str, file_id: FileId) -> Vec<Lexeme> {
    Lexer::new(source.as_bytes(), file_id).lex_all()
}

// ── Scanner ──────────────────────────────────────────────────────────────────

struct Lexer<'src> {
    source: &'src [u8],
    pos: u32,
    file_id: FileId,
    /// Stack of brace-depth counters for nested string interpolation.
    /// Each entry corresponds to one level of interpolated string.
    interp_stack: Vec<u32>,
}

impl<'src> Lexer<'src> {
    fn new(source: &'src [u8], file_id: FileId) -> Self {
        Self {
            source,
            pos: 0,
            file_id,
            interp_stack: Vec::new(),
        }
    }

    fn at_end(&self) -> bool {
        self.pos as usize >= self.source.len()
    }

    fn peek(&self) -> Option<u8> {
        self.source.get(self.pos as usize).copied()
    }

    fn advance(&mut self) -> u8 {
        let byte = self.source[self.pos as usize];
        self.pos += 1;
        byte
    }

    /// Consume current byte if it matches `expected`; return whether it matched.
    fn eat_if(&mut self, expected: u8) -> bool {
        if self.peek() == Some(expected) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn make_lexeme(&self, token: Token, start: u32) -> Lexeme {
        Lexeme {
            token,
            span: Span::new(self.file_id, start, self.pos),
        }
    }

    fn lex_all(&mut self) -> Vec<Lexeme> {
        let mut tokens = Vec::new();

        loop {
            self.skip_whitespace_and_comments();

            if self.at_end() {
                tokens.push(self.make_lexeme(Token::Eof, self.pos));
                break;
            }

            let start = self.pos;
            let byte = self.advance();

            if let Some(depth) = self.interp_stack.last_mut() {
                match byte {
                    b'{' => {
                        *depth += 1;
                        tokens.push(self.make_lexeme(Token::LBrace, start));
                        continue;
                    }
                    b'}' if *depth > 1 => {
                        *depth -= 1;
                        tokens.push(self.make_lexeme(Token::RBrace, start));
                        continue;
                    }
                    b'}' => {
                        // depth == 1: close interpolation hole, resume string scanning
                        let token = self.scan_string_continuation();
                        tokens.push(self.make_lexeme(token, start));
                        continue;
                    }
                    _ => {} // Fall through to normal dispatch
                }
            }

            let token = match byte {
                b'a'..=b'z' | b'A'..=b'Z' | b'_' => self.scan_ident_or_keyword(start),
                b'0'..=b'9' => self.scan_number(),
                b'"' => self.scan_string(),
                b'\'' => self.scan_char(),

                // ── Operators (maximal munch via eat_if) ─────────────────
                b'+' => {
                    if self.eat_if(b'=') {
                        Token::PlusEq
                    } else {
                        Token::Plus
                    }
                }
                b'-' => {
                    if self.eat_if(b'>') {
                        Token::Arrow
                    } else if self.eat_if(b'=') {
                        Token::MinusEq
                    } else {
                        Token::Minus
                    }
                }
                b'*' => {
                    if self.eat_if(b'=') {
                        Token::StarEq
                    } else {
                        Token::Star
                    }
                }
                b'/' => {
                    if self.eat_if(b'=') {
                        Token::SlashEq
                    } else {
                        Token::Slash
                    }
                }
                b'%' => {
                    if self.eat_if(b'=') {
                        Token::PercentEq
                    } else {
                        Token::Percent
                    }
                }
                b'=' => {
                    if self.eat_if(b'=') {
                        Token::Eq
                    } else if self.eat_if(b'>') {
                        Token::FatArrow
                    } else {
                        Token::Assign
                    }
                }
                b'!' => {
                    if self.eat_if(b'=') {
                        Token::Ne
                    } else {
                        Token::Not
                    }
                }
                b'<' => {
                    if self.eat_if(b'=') {
                        Token::Le
                    } else if self.eat_if(b'<') {
                        Token::Shl
                    } else {
                        Token::Lt
                    }
                }
                b'>' => {
                    if self.eat_if(b'=') {
                        Token::Ge
                    } else if self.eat_if(b'>') {
                        Token::Shr
                    } else {
                        Token::Gt
                    }
                }
                b'&' => {
                    if self.eat_if(b'&') {
                        Token::And
                    } else {
                        Token::Amp
                    }
                }
                b'|' => {
                    if self.eat_if(b'|') {
                        Token::Or
                    } else {
                        Token::Pipe
                    }
                }
                b':' => {
                    if self.eat_if(b':') {
                        Token::ColonColon
                    } else {
                        Token::Colon
                    }
                }
                b'.' => {
                    if self.eat_if(b'.') {
                        Token::DotDot
                    } else {
                        Token::Dot
                    }
                }

                // ── Single-byte delimiters / punctuation ─────────────────
                b'(' => Token::LParen,
                b')' => Token::RParen,
                b'{' => Token::LBrace,
                b'}' => Token::RBrace,
                b'[' => Token::LBracket,
                b']' => Token::RBracket,
                b',' => Token::Comma,
                b';' => Token::Semicolon,
                b'^' => Token::Caret,
                b'?' => Token::Question,
                b'#' => Token::Hash,

                // ── Unknown byte ─────────────────────────────────────────
                _ => Token::Error,
            };

            tokens.push(self.make_lexeme(token, start));
        }

        tokens
    }

    // ── Whitespace & comments ────────────────────────────────────────────

    fn skip_whitespace_and_comments(&mut self) {
        loop {
            match self.peek() {
                Some(b' ' | b'\t' | b'\n' | b'\r') => {
                    self.pos += 1;
                }
                Some(b'/') if self.source.get(self.pos as usize + 1) == Some(&b'/') => {
                    self.pos += 2;
                    while let Some(b) = self.peek() {
                        if b == b'\n' {
                            break;
                        }
                        self.pos += 1;
                    }
                }
                _ => break,
            }
        }
    }

    // ── Identifier / keyword ─────────────────────────────────────────────

    fn scan_ident_or_keyword(&mut self, start: u32) -> Token {
        while let Some(b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'_') = self.peek() {
            self.pos += 1;
        }
        let slice = &self.source[start as usize..self.pos as usize];
        keyword_from_slice(slice).unwrap_or(Token::Ident)
    }

    // ── Number ───────────────────────────────────────────────────────────

    fn scan_number(&mut self) -> Token {
        self.eat_digits();

        // Fractional part: require digit after `.` to avoid ambiguity with `1..2`
        if self.peek() == Some(b'.')
            && self
                .source
                .get(self.pos as usize + 1)
                .is_some_and(|b| b.is_ascii_digit())
        {
            self.pos += 1; // consume '.'
            self.eat_digits();
            return Token::Float;
        }

        Token::Int
    }

    fn eat_digits(&mut self) {
        while let Some(b'0'..=b'9' | b'_') = self.peek() {
            self.pos += 1;
        }
    }

    // ── String literal ───────────────────────────────────────────────────

    fn scan_string(&mut self) -> Token {
        loop {
            match self.peek() {
                Some(b'"') => {
                    self.pos += 1; // consume closing quote
                    return Token::String;
                }
                Some(b'\\') => {
                    self.pos += 1; // skip backslash
                    if !self.at_end() {
                        self.pos += 1; // skip escaped byte
                    }
                }
                Some(b'{') => {
                    self.pos += 1; // consume the `{`
                    self.interp_stack.push(1); // enter interpolation, depth=1
                    return Token::StringStart;
                }
                Some(_) => {
                    self.pos += 1;
                }
                None => return Token::Error, // unterminated string
            }
        }
    }

    /// Resume string scanning after a `}` closes an interpolation hole.
    fn scan_string_continuation(&mut self) -> Token {
        // The closing `}` has already been consumed by the caller.
        loop {
            match self.peek() {
                Some(b'"') => {
                    self.pos += 1; // consume closing quote
                    self.interp_stack.pop();
                    return Token::StringEnd;
                }
                Some(b'\\') => {
                    self.pos += 1; // skip backslash
                    if !self.at_end() {
                        self.pos += 1; // skip escaped byte
                    }
                }
                Some(b'{') => {
                    self.pos += 1; // consume the `{`
                    // Stay in same interpolation level, reset depth to 1
                    *self.interp_stack.last_mut().unwrap() = 1;
                    return Token::StringPart;
                }
                Some(_) => {
                    self.pos += 1;
                }
                None => {
                    // EOF inside string continuation
                    self.interp_stack.pop();
                    return Token::Error;
                }
            }
        }
    }

    // ── Char literal ─────────────────────────────────────────────────────

    fn scan_char(&mut self) -> Token {
        loop {
            match self.peek() {
                Some(b'\'') => {
                    self.pos += 1; // consume closing quote
                    return Token::Char;
                }
                Some(b'\\') => {
                    self.pos += 1;
                    if !self.at_end() {
                        self.pos += 1;
                    }
                }
                Some(_) => {
                    self.pos += 1;
                }
                None => return Token::Error, // unterminated char
            }
        }
    }
}

// ── Keyword lookup ───────────────────────────────────────────────────────────

/// Maps a byte slice to a keyword token, or returns `None` for identifiers.
fn keyword_from_slice(slice: &[u8]) -> Option<Token> {
    match slice {
        b"fn" => Some(Token::Fn),
        b"struct" => Some(Token::Struct),
        b"enum" => Some(Token::Enum),
        b"trait" => Some(Token::Trait),
        b"impl" => Some(Token::Impl),
        b"use" => Some(Token::Use),
        b"as" => Some(Token::As),
        b"let" => Some(Token::Let),
        b"var" => Some(Token::Var),
        b"mut" => Some(Token::Mut),
        b"if" => Some(Token::If),
        b"else" => Some(Token::Else),
        b"match" => Some(Token::Match),
        b"loop" => Some(Token::Loop),
        b"while" => Some(Token::While),
        b"for" => Some(Token::For),
        b"in" => Some(Token::In),
        b"return" => Some(Token::Return),
        b"break" => Some(Token::Break),
        b"continue" => Some(Token::Continue),
        b"raise" => Some(Token::Raise),
        b"try" => Some(Token::Try),
        b"throws" => Some(Token::Throws),
        b"blocking" => Some(Token::Blocking),
        b"async" => Some(Token::Async),
        b"await" => Some(Token::Await),
        b"pub" => Some(Token::Pub),
        b"self" => Some(Token::SelfKw),
        b"true" => Some(Token::True),
        b"false" => Some(Token::False),
        _ => None,
    }
}

// ── Tests ────────────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;
    use crate::common::FileId;

    /// Helper: extract just the token kinds from a lex result.
    fn tokens(source: &str) -> Vec<Token> {
        lex(source).into_iter().map(|l| l.token).collect()
    }

    #[test]
    fn empty_source() {
        assert_eq!(tokens(""), vec![Token::Eof]);
    }

    #[test]
    fn single_operators() {
        assert_eq!(tokens("+"), vec![Token::Plus, Token::Eof]);
        assert_eq!(tokens("->"), vec![Token::Arrow, Token::Eof]);
        assert_eq!(tokens("=>"), vec![Token::FatArrow, Token::Eof]);
        assert_eq!(tokens("::"), vec![Token::ColonColon, Token::Eof]);
        assert_eq!(tokens(".."), vec![Token::DotDot, Token::Eof]);
    }

    #[test]
    fn delimiters() {
        assert_eq!(
            tokens("(){}[]"),
            vec![
                Token::LParen,
                Token::RParen,
                Token::LBrace,
                Token::RBrace,
                Token::LBracket,
                Token::RBracket,
                Token::Eof,
            ]
        );
    }

    #[test]
    fn hash_token() {
        assert_eq!(tokens("#"), vec![Token::Hash, Token::Eof]);
        assert_eq!(
            tokens("#[allow]"),
            vec![
                Token::Hash,
                Token::LBracket,
                Token::Ident,
                Token::RBracket,
                Token::Eof,
            ]
        );
    }

    #[test]
    fn keywords_vs_identifiers() {
        assert_eq!(tokens("fn"), vec![Token::Fn, Token::Eof]);
        assert_eq!(tokens("fn_name"), vec![Token::Ident, Token::Eof]);
        assert_eq!(tokens("self"), vec![Token::SelfKw, Token::Eof]);
        assert_eq!(tokens("self_"), vec![Token::Ident, Token::Eof]);
        assert_eq!(tokens("true"), vec![Token::True, Token::Eof]);
        assert_eq!(tokens("trueish"), vec![Token::Ident, Token::Eof]);
    }

    #[test]
    fn all_keywords() {
        let pairs = vec![
            ("fn", Token::Fn),
            ("struct", Token::Struct),
            ("enum", Token::Enum),
            ("trait", Token::Trait),
            ("impl", Token::Impl),
            ("use", Token::Use),
            ("as", Token::As),
            ("let", Token::Let),
            ("var", Token::Var),
            ("mut", Token::Mut),
            ("if", Token::If),
            ("else", Token::Else),
            ("match", Token::Match),
            ("loop", Token::Loop),
            ("while", Token::While),
            ("for", Token::For),
            ("in", Token::In),
            ("return", Token::Return),
            ("break", Token::Break),
            ("continue", Token::Continue),
            ("raise", Token::Raise),
            ("try", Token::Try),
            ("throws", Token::Throws),
            ("blocking", Token::Blocking),
            ("async", Token::Async),
            ("await", Token::Await),
            ("pub", Token::Pub),
            ("self", Token::SelfKw),
            ("true", Token::True),
            ("false", Token::False),
        ];
        for (src, expected) in pairs {
            assert_eq!(tokens(src), vec![expected, Token::Eof], "keyword: {src}");
        }
    }

    #[test]
    fn pub_keyword() {
        assert_eq!(tokens("pub"), vec![Token::Pub, Token::Eof]);
        assert_eq!(tokens("public"), vec![Token::Ident, Token::Eof]);
        assert_eq!(tokens("pub fn"), vec![Token::Pub, Token::Fn, Token::Eof]);
    }

    #[test]
    fn integer_literals() {
        assert_eq!(tokens("42"), vec![Token::Int, Token::Eof]);
        assert_eq!(tokens("1_000"), vec![Token::Int, Token::Eof]);
    }

    #[test]
    fn float_literals() {
        assert_eq!(tokens("3.14"), vec![Token::Float, Token::Eof]);
        assert_eq!(tokens("0.5"), vec![Token::Float, Token::Eof]);
    }

    #[test]
    fn range_not_float() {
        // `1..2` should be Int DotDot Int, not Float
        assert_eq!(
            tokens("1..2"),
            vec![Token::Int, Token::DotDot, Token::Int, Token::Eof]
        );
    }

    #[test]
    fn string_literal() {
        assert_eq!(tokens(r#""hello""#), vec![Token::String, Token::Eof]);
    }

    #[test]
    fn string_with_escape() {
        assert_eq!(tokens(r#""say \"hi\"""#), vec![Token::String, Token::Eof]);
    }

    #[test]
    fn unterminated_string() {
        assert_eq!(tokens(r#""oops"#), vec![Token::Error, Token::Eof]);
    }

    #[test]
    fn char_literal() {
        assert_eq!(tokens("'a'"), vec![Token::Char, Token::Eof]);
        assert_eq!(tokens(r"'\n'"), vec![Token::Char, Token::Eof]);
    }

    #[test]
    fn maximal_munch() {
        assert_eq!(tokens("&&"), vec![Token::And, Token::Eof]);
        assert_eq!(tokens("<="), vec![Token::Le, Token::Eof]);
        assert_eq!(tokens(">>"), vec![Token::Shr, Token::Eof]);
        assert_eq!(tokens("!="), vec![Token::Ne, Token::Eof]);
    }

    #[test]
    fn compound_assignment() {
        assert_eq!(tokens("+="), vec![Token::PlusEq, Token::Eof]);
        assert_eq!(tokens("-="), vec![Token::MinusEq, Token::Eof]);
        assert_eq!(tokens("*="), vec![Token::StarEq, Token::Eof]);
        assert_eq!(tokens("/="), vec![Token::SlashEq, Token::Eof]);
        assert_eq!(tokens("%="), vec![Token::PercentEq, Token::Eof]);
    }

    #[test]
    fn line_comment_skipped() {
        assert_eq!(
            tokens("// this is ignored\n42"),
            vec![Token::Int, Token::Eof]
        );
    }

    #[test]
    fn comment_at_eof() {
        assert_eq!(tokens("42 // trailing"), vec![Token::Int, Token::Eof]);
    }

    #[test]
    fn error_recovery() {
        // Unknown char `@` becomes Error, but scanning continues
        assert_eq!(tokens("@42"), vec![Token::Error, Token::Int, Token::Eof]);
    }

    #[test]
    fn full_expression() {
        let toks = tokens("fn add(x, y) { x + y }");
        assert_eq!(
            toks,
            vec![
                Token::Fn,     // fn
                Token::Ident,  // add
                Token::LParen, // (
                Token::Ident,  // x
                Token::Comma,  // ,
                Token::Ident,  // y
                Token::RParen, // )
                Token::LBrace, // {
                Token::Ident,  // x
                Token::Plus,   // +
                Token::Ident,  // y
                Token::RBrace, // }
                Token::Eof,
            ]
        );
    }

    // ── String interpolation tests ──────────────────────────────────────

    #[test]
    fn string_interp_basic() {
        assert_eq!(
            tokens(r#""hello {name}""#),
            vec![
                Token::StringStart,
                Token::Ident,
                Token::StringEnd,
                Token::Eof
            ]
        );
    }

    #[test]
    fn string_interp_multiple() {
        assert_eq!(
            tokens(r#""a {x} b {y} c""#),
            vec![
                Token::StringStart,
                Token::Ident,
                Token::StringPart,
                Token::Ident,
                Token::StringEnd,
                Token::Eof,
            ]
        );
    }

    #[test]
    fn string_interp_nested_braces() {
        // "result: {if true { 1 } else { 2 }}"
        assert_eq!(
            tokens(r#""result: {if true { 1 } else { 2 }}""#),
            vec![
                Token::StringStart,
                Token::If,
                Token::True,
                Token::LBrace,
                Token::Int,
                Token::RBrace,
                Token::Else,
                Token::LBrace,
                Token::Int,
                Token::RBrace,
                Token::StringEnd,
                Token::Eof,
            ]
        );
    }

    #[test]
    fn string_interp_empty_parts() {
        // "{x}" — empty text segments on both sides
        assert_eq!(
            tokens(r#""{x}""#),
            vec![
                Token::StringStart,
                Token::Ident,
                Token::StringEnd,
                Token::Eof
            ]
        );
    }

    #[test]
    fn string_interp_escaped() {
        // "\{not}" — escaped brace, no interpolation
        assert_eq!(tokens(r#""\{not}""#), vec![Token::String, Token::Eof]);
    }

    #[test]
    fn string_no_interp() {
        // Plain string unchanged
        assert_eq!(tokens(r#""hello""#), vec![Token::String, Token::Eof]);
    }

    #[test]
    fn string_interp_double_close() {
        // "a {if x { 1 } else { 2 }} b" — double }} at end
        assert_eq!(
            tokens(r#""a {if x { 1 } else { 2 }} b""#),
            vec![
                Token::StringStart,
                Token::If,
                Token::Ident,
                Token::LBrace,
                Token::Int,
                Token::RBrace,
                Token::Else,
                Token::LBrace,
                Token::Int,
                Token::RBrace,
                Token::StringEnd,
                Token::Eof,
            ]
        );
    }

    #[test]
    fn spans_are_correct() {
        let lexemes = lex("ab + 42");
        // "ab" at positions 0..2
        assert_eq!(lexemes[0].span, Span::new(FileId(0), 0, 2));
        assert_eq!(lexemes[0].token, Token::Ident);
        // "+" at position 3..4
        assert_eq!(lexemes[1].span, Span::new(FileId(0), 3, 4));
        assert_eq!(lexemes[1].token, Token::Plus);
        // "42" at positions 5..7
        assert_eq!(lexemes[2].span, Span::new(FileId(0), 5, 7));
        assert_eq!(lexemes[2].token, Token::Int);
    }
}
