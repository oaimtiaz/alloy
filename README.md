# Alloy

One language from prototype to production.

Start loose, tighten per-module as code matures. Same syntax, same semantics, and the same language at all levels, without heavy rewrites.

## The level system

Every module declares a level. Levels control what the compiler _requires_, not what it _allows_. The same logic at three levels:

```alloy
// L0 — prototype: types inferred, string errors, just make it work
fn parse_user(raw) {
    let age = i32::parse(raw.age).throw();
    if age < 18 { raise "too young: {age}" }
    User { name: raw.name, email: raw.email, age: age }
}

// L1 — production: public contract explicit, errors nudged toward consistency
pub fn parse_user(raw: RawRecord) -> User throws {
    let age = i32::parse(raw.age).throw();
    if age < 18 { raise RecordError::InvalidAge(age) }
    User { name: raw.name, email: raw.email, age: age }
}

// L2 — hardened: no throws, every error path is a typed Result
pub fn parse_user(raw: RawRecord) -> Result<User, RecordError> {
    let age = i32::parse(raw.age)
        .map_err(|_: ParseError| RecordError::UnparseableAge(raw.age))?;
    if age < 18 { return Err(RecordError::InvalidAge(age)) }
    Ok(User { name: raw.name, email: raw.email, age: age })
}
```

**Valid(L2) ⊆ Valid(L1) ⊆ Valid(L0)** — any L2 module is valid L1, any L1 module is valid L0. No semantic cliffs between levels. Tightening a module never changes what the code _does_, only what the compiler _checks_.

Levels are per-module, and modules interoperate freely. One could build a battle-tested parsing library, or a financial module with strict correctness requirements, while keeping the test harness and new features at L0.

## Getting started

```
git clone https://github.com/oaimtiaz/alloy.git
cd alloy
cargo build
```

Run the language tour:

```
cargo run examples/tour.aly
```

Run the cross-module pricing example (L0 + L1 + L2 in one project):

```
cargo run examples/pricing/main.aly
```

Check without running:

```
cargo run --check examples/pricing/main.aly
```

File extension: `.aly`

## Features

**Progressive strictness**

- Per-module levels: L0 (prototype), L1 (production), L2 (hardened), and they mix freely in one project
- Levels control what the compiler requires, not what it allows. Tightening or loosening a module never changes the runtime behavior.
- Level-dependent lint severity: the same lint is a warning at L0 and an error at L1+. `.unwrap()` is suppressed at L0, warning at L1, error at L2.
- `#[derive(Clone, Eq, Hash, Ord, Default)]` auto-derived at L0, explicit at L1+
- No undefined behavior at any level

**Ownership without lifetimes**

- Move-by-default ownership: use-after-move is always a compile error, with no lifetime annotations ever.
- Borrow inference: write `fn process(data)` and the compiler analyzes the call graph to determine the minimal permission each parameter needs (`&T`, `&var T`, or `T`). Borrow annotations only required on L1 public APIs or L2.
- Call-site auto-borrow
- Partial moves
- Smart move diagnostics: on use-after-move, the compiler suggests whether to borrow, reorder, clone, or restructure based on how both sites use the value

**Error handling**

- Two error models that compose: `throws` + `raise` keep the error path lightweight and out of the way, `Result<T, E>` + `?` for production code where strict correctness needs matter.
- Explicit bridge points: `try expr` catches raises into Result, `.throw()` converts Result into a raise
- Both are viable in a package. L0 modules can use `throws` for speed, L2 modules must use `Result` for precision, they interoperate at module boundaries

**Effect system**

- `throws`, `blocking`, `async` inferred at L0, declared at L1+, `throws` forbidden at L2
- Effects propagate transitively through the call graph, including through higher-order functions, mutual recursion, and forward references
- `blocking` tracks functions that may park the current thread — enforced at async boundaries

**Standard library**

- `Vec<T>`, `Map<K, V>`, `Set<T>`, `Result<T, E>`, `Option<T>` with combinators
- String methods, parse functions, `input(prompt)`, `println` with string interpolation

**Tooling**

- VS Code extension with syntax highlighting
- Simple LSP server with diagnostics, go-to-definition, and type hover
- Rustc-style rich diagnostics for move errors with contextual suggestions

## Examples

**`examples/tour.aly`**: a single-file tour of the language at L0: variables, functions, structs, enums, pattern matching, collections, closures, error handling, traits, iteration.

**`examples/data_pipeline/`**: the same program at three levels, showing the upgrade path:

- `v0_prototype.aly` (L0) — types inferred, string errors, fast iteration
- `v1_production.aly` (L1) — explicit pub signatures, error enum, `#[derive]`
- `v2_hardened.aly` (L2) — all signatures explicit, `Result` only, no throws

**`examples/pricing/`**: cross-module level mixing in one project:

- `money.aly` (L2) — cents-based arithmetic with `MoneyError` enum
- `service.aly` (L1) — shop, cart, checkout with `ShopError` wrapping `MoneyError`
- `main.aly` (L0) — test harness exercising five scenarios

## Implementation status

| Phase                    | Status                                                     |
| ------------------------ | ---------------------------------------------------------- |
| Lexer                    | Done                                                       |
| Parser                   | Done                                                       |
| Name resolution          | Done                                                       |
| Type inference           | Done                                                       |
| Effect checking          | Done                                                       |
| Borrow inference         | Done                                                       |
| Move analysis            | Done                                                       |
| Level enforcement        | Done (L0, L1, L2)                                          |
| Lint system              | Done (11 checks + exhaustiveness)                          |
| IR lowering              | Done                                                       |
| Tree-walk interpreter    | Done                                                       |
| Standard library         | Done (Vec, Map, Set, Result, Option, String, parse, input) |
| VS Code extension        | Done (syntax highlighting + LSP)                           |
| Borrow safety (aliasing) | [Not needed without async](#borrow-safety)                 |
| Code generation          | Not started                                                |

For context on roadmap and general direction, see [ROADMAP.md](ROADMAP.md).

### Borrow safety

Alloy does not need a traditional borrow checker. This is the result of two key design constraints: Alloy forbids stored references on structs and borrows across `await`. These constraints mean that every borrow lives within a sequential execution segment where aliasing is harmless and permissible. Aliasing enforcement becomes relevant only when async is introduced, regardless of backend. See [ROADMAP.md](ROADMAP.md) for details.

## Design

The full language design is documented in [Language.md](Language.md). Key design specs:
NOTE: The docs are still under construction, so these files are not presently available.

- [Borrowing & lifetimes](docs/borrowing-spec.md) with no lifetime annotations, ever
- [Type system](docs/type-system-spec.md)
- [Level system](docs/level-spec.md)

## License

[MIT](LICENSE)
