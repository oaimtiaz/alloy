// ── Conditional LSP logging ──────────────────────────────────────────────────

/// Log to stderr when the `lsp` feature is enabled; compiles to nothing otherwise.
#[cfg(feature = "lsp")]
#[macro_export]
macro_rules! lsp_log {
    ($($arg:tt)*) => { eprintln!($($arg)*) };
}

#[cfg(not(feature = "lsp"))]
#[macro_export]
macro_rules! lsp_log {
    ($($arg:tt)*) => {};
}

// ── Foundation Types ─────────────────────────────────────────────────────────
// Shared across lexer, parser, and all downstream passes.

/// Identity of a source file within the compilation.
/// `FileId(0)` is reserved for synthetic/stdlib/test spans.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct FileId(pub u32);

/// Monotonic counter that hands out unique `FileId`s during tree building.
pub struct FileIdGen {
    next: u32,
}

impl FileIdGen {
    pub fn new() -> Self {
        Self { next: 1 } // 0 reserved for synthetic
    }

    pub fn next(&mut self) -> FileId {
        let id = FileId(self.next);
        self.next += 1;
        id
    }
}

/// Byte offset range in source text, tagged with the originating file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Span {
    pub file_id: FileId,
    pub start: u32,
    pub end: u32,
}

impl Span {
    pub fn new(file_id: FileId, start: u32, end: u32) -> Self {
        Self { file_id, start, end }
    }

    /// A zero-length span with `FileId(0)`, used for synthetic/stdlib constructs.
    pub fn synthetic() -> Self {
        Self { file_id: FileId(0), start: 0, end: 0 }
    }
}

/// Stable identity for side-table annotations.
/// Type checker and move checker key on this.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct NodeId(pub u32);

/// Every AST node wrapped with source location + identity.
#[derive(Debug, Clone)]
pub struct Spanned<T> {
    pub node: T,
    pub span: Span,
    pub id: NodeId,
}

/// An identifier with its source location.
#[derive(Debug, Clone)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

/// Monotonic counter that hands out unique `NodeId`s during parsing.
pub struct NodeIdGen {
    next: u32,
}

impl NodeIdGen {
    pub fn new() -> Self {
        Self { next: 0 }
    }

    pub fn next(&mut self) -> NodeId {
        let id = NodeId(self.next);
        self.next += 1;
        id
    }
}

// ── Source location mapping ──────────────────────────────────────────────────

/// Maps byte offsets to line/column positions.
pub struct LineIndex {
    /// Byte offset of the start of each line.
    line_starts: Vec<u32>,
}

/// A 1-based source location (for human-readable diagnostic output).
pub struct Location {
    pub line: u32, // 1-based
    pub col: u32,  // 1-based
}

impl LineIndex {
    pub fn new(source: &str) -> Self {
        let mut line_starts = vec![0u32];
        for (i, b) in source.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push(i as u32 + 1);
            }
        }
        Self { line_starts }
    }

    /// Returns 1-based line and column for CLI diagnostic output.
    pub fn location(&self, offset: u32) -> Location {
        let line = self
            .line_starts
            .partition_point(|&start| start <= offset);
        let line_start = self.line_starts[line - 1];
        Location {
            line: line as u32,
            col: offset - line_start + 1,
        }
    }

    /// Returns 0-based line and character offset (for LSP Position).
    pub fn offset_to_lsp(&self, offset: u32) -> (u32, u32) {
        let line = self
            .line_starts
            .partition_point(|&start| start <= offset);
        let line_start = self.line_starts[line - 1];
        ((line - 1) as u32, offset - line_start)
    }

    /// Converts 0-based LSP line/character to byte offset.
    pub fn lsp_to_offset(&self, line: u32, character: u32) -> u32 {
        let line_start = self.line_starts.get(line as usize).copied().unwrap_or(0);
        line_start + character
    }

    /// Returns the text of a 1-based line number (without trailing newline).
    pub fn line_text<'a>(&self, source: &'a str, line: u32) -> &'a str {
        let idx = (line - 1) as usize;
        let start = self.line_starts[idx] as usize;
        let end = self
            .line_starts
            .get(idx + 1)
            .map(|&s| (s as usize).saturating_sub(1)) // exclude the '\n'
            .unwrap_or(source.len());
        &source[start..end]
    }
}
