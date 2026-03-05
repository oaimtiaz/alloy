# Roadmap

This document is intended to provide a general sense for the features that will be added to Alloy next, and in their approximate order. For the current state, see the status table in [README.md](README.md).

## Module system

The module system currently handles multi-file projects with cross-module imports and visibility enforcement. Remaining work: `pub use` re-exports for clean module APIs, `super::`/`root::` path prefixes, and inline module declarations.

## Developer experience

The CLI supports run, check, and IR dump modes. The VS Code extension provides syntax highlighting and basic LSP. Remaining: REPL for interactive exploration, watch mode for rerun-on-save, and extending rustc-style rich diagnostics (currently only move errors) to all compiler passes.

## Standard library expansion

The stdlib covers collections (Vec, Map, Set), error types (Result, Option), strings, parsing, and basic I/O (println, input). Next priorities: file I/O, unsigned integer types (u8–u64), fixed-size arrays (`[T; N]`), and const evaluation.

## Type system

Planned additions: wrapper types like `NonZero<i32>` and `NonEmpty<Vec<T>>` (`.first()` returns `T`, not `Option<T>`). These are smart constructors, not dependent types — checked at construction, zero runtime cost after. Generators (`yield` keyword) for lazy iteration are also planned.

## VM Backend

The interpreter proves the language design works. The next major milestone is a VM backend to have usable performance relative to the tree-walk interpreter while keeping relatively quick compilation speed for iteration.

## Compiled backend

A native backend (Cranelift or LLVM) that produces real binaries. This unlocks native performance and fulfills L2's guarantee that no dynamic safety checks remain — everything is proven at compile time. The compiler's existing typed IR was designed with this transition in mind: all type, effect, and ownership information is preserved through lowering, so the backend receives a fully analyzed representation.

## Concurrency

Alloy's async design is specified in [Language.md](Language.md) section 6 but not yet implemented. This includes the async runtime, `Task<T>` as a value type, `await`, and compile-time enforcement of `blocking` in async contexts. The `blocking` effect is seeded in the stdlib and propagated through the call graph — it activates once the async runtime exists to enforce against. The `async` effect and `Task<T>` return type are distinct (same pattern as `throws` and `Result`): `async fn f() -> T` has the effect, `fn f() -> Task<T>` is a sync function that returns a task value.

Alloy does not need a Rust-style borrow checker. Because we do not permit stored references in structs, and forbid borrows across `await`, every borrow lives within a sequential execution segment where aliasing is harmless. The only new static check needed for async is verifying that no borrow is live across an `await` point (error at L2, warning at L0/L1). This is trivially checkable from the AST. A lint for suspicious aliased borrows in sync code (e.g., passing `&v` and `&var v` to the same call) may be added for bug prevention, but it is not strictly required for correctness.
