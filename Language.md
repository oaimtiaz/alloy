# Alloy Constitution

**Status:** Draft
**Version:** 0.1 (2026-03-04)

---

# 1. Motivation

Generally, languages are either viewed as great for prototyping and fast iteration, or for writing robust, scalable code.

Alloy is one language you can use from prototype to production.

- Prototype fast with minimal ceremony (L0)
- Ship with production-grade safety (L1)
- Optimize with Rust-level guarantees (L2)

The language uses progressive strictness levels with per-module granularity to ensure the same language can grow with your requirements.

---

# 2. Design Principles

## 2.1 No Semantic Cliffs

Valid programs form a subset chain: Valid(L2) ⊆ Valid(L1) ⊆ Valid(L0).

- A program valid at a stricter level is valid at all looser levels and behaves identically.
- Looser levels accept but do not require annotations that stricter levels mandate.
- Tightening to a stricter level may require restructuring code, not only adding annotations.
- All levels compile to the same typed core IR.

## 2.2 Nominal Data Modeling

All exported or persisted data must be nominal (`struct` / `enum`).

Structural types must not cross boundaries, directly or indirectly. Structural **callable** types are permitted (eg `(T) -> U` ) because that is clear about intent and mitigates ceremony for ceremony's sake.

- L0/L1: structural types allowed within the declaring module only.
- L2: structural types forbidden. All types must be nominal.

## 2.3 Unified Core Model

All levels lower to the same typed IR.

Levels may differ in: inference requirements, diagnostics, static checks, effect declarations, and whether safety invariants are enforced statically or dynamically.

Levels may not differ in: memory layout, equality semantics, or which ownership and aliasing invariants are enforced.

Backend code generation targets may differ across levels. The typed core IR is the semantic boundary; backends must preserve its semantics.

## 2.4 Safety at Every Level

- Mutation must be declared.
- Shared state must be modeled explicitly.
- No undefined behavior at any level.
- Safety is always enforced: dynamically at looser levels, statically at stricter levels.

## 2.5 Predictable Execution

- Evaluation order: left-to-right.
- Integer overflow: always traps.
- Equality rules are stable and explicit.

---

# 3. Invariants

## 3.1 Type Identity

- `struct` and `enum` are nominal.

---

## 3.2 Ownership

- Move-by-default.
- Assignment and parameter passing move unless it is a `Copy` type. Note: At looser levels, the compiler may infer that a parameter should be borrowed instead of moved without it being explicitly declared. This is permissible.
- Use-after-move is always a compile-time error at all levels.
- Partial moves allowed; accessing partially-moved values is an error.

### Copy Types

- Primitive scalars
- Tuples of `Copy`
- `Option` / `Result` when components are `Copy`
- Structs entirely composed of `Copy` components which derive the `Copy` trait

---

## 3.3 Mutation and Borrowing

- `let` = immutable
- `var` = mutable
- Field assignment requires `var`
- Mutating methods require `&var self`

Auto-borrow of `&var` for `var` locals is pure syntactic sugar and must not change aliasing semantics.

### Enforcement by Level

Simple ownership checks (use-after-move, double-move, partial-move access) are enforced statically at all levels.

### Borrow Inference

Borrow inference determines parameter passing modes from function body analysis using a monotonic lattice: `Read` (`&T`) < `Mutate` (`&var T`) < `Own` (`T`). The compiler analyzes how each parameter is used — read-only access infers `&T`, mutation infers `&var T`, consumption (stored in struct, returned, moved) infers `T`. Inference propagates across the call graph via fixed-point iteration.

- L0: all function parameters inferred.
- L1: public function parameters must be declared explicitly; private functions inferred.
- L2: all function parameters must be declared explicitly. Non-copy, non-ref parameters default to `Own`.

Aliasing and borrowing invariants are the same at all levels. Only the enforcement mechanism differs. Aliasing enforcement (preventing simultaneous `&T` + `&var T`) is planned for the compiled backend. In the current interpreter, Alloy's design constraints (no stored references in structs, value-semantic collections, single-threaded execution) eliminate the scenarios where aliasing violations cause bugs. This will almost certainly change as async is introduced.

- L0/1: ownership enforced statically; aliasing enforcement deferred to compiled backend. Code which cannot be statically validated should warn, and simultaneous data acess panics at runtime.
- L2: ownership enforced statically; full static aliasing enforcement planned for compiled backend.

---

## 3.4 Closure Semantics

- Default capture: move-by-value.
- `&var` captures must be non-escaping. This is enforced statically at all levels.
- Shared mutation requires handle types.

---

## 3.5 Equality

- Derived equality is compositional: value fields compare structurally, handle fields compare by identity.
- `Eq` must be consistent with `Hash` for `Map`/`Set` keys.
- Custom `Eq` implementations may override the derived behavior
- Floating-point equality follows IEEE semantics (`NaN != NaN`).

TODO: Move this section into the Traits section

---

## 3.6 Pattern Matching

- Pattern matching on enums is checked for exhaustiveness at all levels. At L0, non-exhaustive matches produce warnings but panics on missing branch at runtime; at L1 and above, they are static errors.
- A wildcard arm (`_`) satisfies exhaustiveness explicitly.

---

# 4. Traits

- Traits define required methods.
- No dynamic dispatch in MVP.
- Trait bounds allowed in generics.
- Traits are nominally typed

### Derive by Level

Builtin derivable traits: `Eq`, `Hash`, `Ord`, `Default`, `Clone`, `Copy`.

- L0: `Clone`, `Eq`, `Hash`, `Ord`, and `Default` are auto-derived when all fields satisfy the trait's requirements. `Copy` always requires explicit `#[derive(Copy)]` because it silently changes assignment semantics (copy vs move).
- L1+: all derivable traits must be declared explicitly with `#[derive(TraitName)]`.

Derive checking is recursive. For example, a struct can only derive `Clone` if all its fields implement `Clone`.

### Global Coherence

- A type may have at most one implementation of a trait across the whole program.
- Orphan rule: an implementation is allowed only if either the trait or the type is defined in the current package.

---

# 5. Effects

Alloy has three effect qualifiers: `throws` (error), `async`, and `blocking`. At L0, all three are inferred, including through higher-order functions. At L1+, these must be declared.

### Effect Subtyping

A function without an effect is a subtype of a function with that effect. `fn(A) -> B` may be used where `fn(A) -> B throws` is expected.

## 5.1 Error Handling

`throws` is an effect governing error propagation. `Result<T, E>` is a value type representing fallible outcomes. They are semantically distinct: `throws` governs control flow, `Result` is data.

- Errors are values. Any type can be raised or wrapped in `Result`. An `Error` trait for common error behavior is planned but not required.
- Within a `throws` function, calling another `throws` function propagates errors automatically.
- `raise expr` manually throws `expr`. This is a control flow keyword like `return`, and automatically makes the enclosing function `throws`.
- `try expr` captures a `throws` expression into a `Result`. The `throws` effect no longer propagates up from this call-site.
- `?` on a `Result` returns early on `Err`. Requires the enclosing function to return `Result`.
- `.throw()` on a `Result` unwraps `Ok` or raises `Err`. Requires a `throws` context.
- Panics are reserved for logic errors (e.g., out-of-bounds, failed assertions, aliasing violations) and are not recoverable via `throws` or `Result`.

### Level Policy

- L0: `throws` inferred; raised error types inferred
- L1: `throws` declared on public interface; raised error types inferred by compiler
- L2: `throws` forbidden; errors represented as `Result` values; `?` for propagation

## 5.2 Blocking[^3]

`blocking` is a compile-time effect qualifier that propagates transitively, seeded from the stdlib. The `blocking` effect indicates a function may park the current thread while waiting for an external event to complete.

Calling a `blocking` function from an `async` context requires: `await blocking { f() }`

### Level Policy

- L0: `blocking` inferred
- L1: `blocking` declared in exports
- L2: `blocking` declared explicitly

---

# 6. Concurrency (Planned)

Concurrency is not yet implemented, but the following outlines the intended design.

`async` is an effect qualifier. `Task<T>` is its reified value type.

- `async fn f() -> T` declares the `async` effect. Callers receive `Task<T>`.
- Tasks are eager: execution begins immediately.
- `await` allowed only in `async` functions.
- No borrow may live across `await`. Enforced statically at L2, dynamically at L0/L1.
- Cancellation is not specified in MVP.

### Level Policy

- L0: `async` inferred
- L1: `async` declared in exports
- L2: `async` declared explicitly

---

# 7. Levels

Levels are set per module. Modules at different levels must interoperate freely within a package.

When a stricter module imports from a looser module, the caller must handle any effects the looser module's signatures expose. For example, an L2 module calling a `throws` function must capture the error with `try` at the call site.

## L0

Inference-heavy, with minimal annotations required. Parameter types, return types, `throws`, `blocking`, and `async` inferred where the compiler can determine them. Insufficient inference is a compile error. The language never resorts to dynamic typing. Borrow modes are inferred from deep body analysis. Default visibility is public. Code quality issues (unused variables, unused Result/Option, unreachable code) are warnings.

## L1

Public APIs explicit: type annotations and effect declarations required on exports. Private functions retain full inference. Borrow modes inferred for private functions, explicit for public API. `throws`, `blocking`, and `async` declared in exports. Default visibility is private. Errors must be declared or handled at public API boundaries. Code quality checks enforced: unused variables, unused Result/Option, unnecessary `var`, and unreachable code are errors.

## L2

L2 accepts the subset of programs where all ownership, aliasing, and effect invariants can be verified fully statically. No dynamic safety checks remain. All types must be nominal. `throws` forbidden; errors represented as `Result` values. Default visibility is private. L2's capabilities grow as the static analyzer improves.

---

# 9. Change Policy

Changes to: ownership invariants, type identity, error model, effect model, memory model, coherence rules, or level semantics require a constitution version bump.
