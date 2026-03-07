use std::collections::{HashMap, HashSet};

use crate::common::{NodeId, Span, Spanned};
use crate::driver::ModuleId;
use crate::parser::ast::*;
use crate::resolve::{DefId, Definition, ResolveResult};
use crate::stdlib::BuiltinRegistry;

// ── TypeId ──────────────────────────────────────────────────────────────────

/// Index into `TypeStore::types`. Every expression, pattern, and local
/// ultimately maps to a `TypeId`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TypeId(u32);

impl TypeId {
    /// Well-known TypeId for the `Unit` type (always index 7 in TypeStore).
    pub const UNIT: TypeId = TypeId(7);
}

// ── Type ────────────────────────────────────────────────────────────────────

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Type {
    I32,
    I64,
    F32,
    F64,
    Bool,
    Char,
    Str,
    Unit,
    Never,
    Struct {
        def_id: DefId,
        type_args: Vec<TypeId>,
    },
    Enum {
        def_id: DefId,
        type_args: Vec<TypeId>,
    },
    Tuple(Vec<TypeId>),
    Vec(TypeId),
    Map {
        key: TypeId,
        val: TypeId,
    },
    Set(TypeId),
    Range,
    Ref(TypeId),
    RefMut(TypeId),
    Function {
        params: Vec<TypeId>,
        ret: TypeId,
    },
    TypeVar(u32),
    IntVar(u32),
    FloatVar(u32),
    // Generic parameter (T from `fn foo<T>`)
    Param(DefId),
    // Poison — unifies with anything, suppresses cascading errors
    Error,
}

// ── TypeStore ───────────────────────────────────────────────────────────────

/// Append-only type storage. No dedup — every `intern()` allocates a new slot.
struct TypeStore {
    types: Vec<Type>,
    next_var: u32,
    i32_ty: TypeId,
    i64_ty: TypeId,
    f32_ty: TypeId,
    f64_ty: TypeId,
    bool_ty: TypeId,
    char_ty: TypeId,
    str_ty: TypeId,
    unit_ty: TypeId,
    never_ty: TypeId,
    error_ty: TypeId,
    range_ty: TypeId,
}

impl TypeStore {
    fn new() -> Self {
        let mut types = Vec::new();
        let mut push = |ty: Type| -> TypeId {
            let id = TypeId(types.len() as u32);
            types.push(ty);
            id
        };
        let i32_ty = push(Type::I32);
        let i64_ty = push(Type::I64);
        let f32_ty = push(Type::F32);
        let f64_ty = push(Type::F64);
        let bool_ty = push(Type::Bool);
        let char_ty = push(Type::Char);
        let str_ty = push(Type::Str);
        let unit_ty = push(Type::Unit);
        let never_ty = push(Type::Never);
        let error_ty = push(Type::Error);
        let range_ty = push(Type::Range);
        Self {
            types,
            next_var: 0,
            i32_ty,
            i64_ty,
            f32_ty,
            f64_ty,
            bool_ty,
            char_ty,
            str_ty,
            unit_ty,
            never_ty,
            error_ty,
            range_ty,
        }
    }

    fn intern(&mut self, ty: Type) -> TypeId {
        let id = TypeId(self.types.len() as u32);
        self.types.push(ty);
        id
    }

    fn get(&self, id: TypeId) -> &Type {
        &self.types[id.0 as usize]
    }

    fn fresh_type_var(&mut self) -> TypeId {
        let v = self.next_var;
        self.next_var += 1;
        self.intern(Type::TypeVar(v))
    }

    fn fresh_int_var(&mut self) -> TypeId {
        let v = self.next_var;
        self.next_var += 1;
        self.intern(Type::IntVar(v))
    }

    fn fresh_float_var(&mut self) -> TypeId {
        let v = self.next_var;
        self.next_var += 1;
        self.intern(Type::FloatVar(v))
    }
}

// ── Substitution ────────────────────────────────────────────────────────────

/// Maps inference variable ids to their resolved types.
/// Replaces a full union-find with a simple HashMap + recursive chase.
struct Substitution {
    bindings: HashMap<u32, TypeId>,
}

impl Substitution {
    fn new() -> Self {
        Self {
            bindings: HashMap::new(),
        }
    }

    fn bind(&mut self, var_id: u32, ty: TypeId) {
        self.bindings.insert(var_id, ty);
    }

    fn resolve(&self, store: &TypeStore, id: TypeId) -> TypeId {
        match store.get(id) {
            Type::TypeVar(v) | Type::IntVar(v) | Type::FloatVar(v) => {
                if let Some(&target) = self.bindings.get(v) {
                    if target != id {
                        return self.resolve(store, target);
                    }
                }
                id
            }
            _ => id,
        }
    }

    /// Recursively resolve all inference variables inside compound types.
    /// Interns new types when inner TypeIds change.
    fn resolve_deep(&self, store: &mut TypeStore, id: TypeId) -> TypeId {
        let top = self.resolve(store, id);
        match store.get(top).clone() {
            Type::Struct { def_id, type_args } => {
                let resolved: Vec<TypeId> = type_args
                    .iter()
                    .map(|&a| self.resolve_deep(store, a))
                    .collect();
                if resolved == type_args {
                    top
                } else {
                    store.intern(Type::Struct {
                        def_id,
                        type_args: resolved,
                    })
                }
            }
            Type::Enum { def_id, type_args } => {
                let resolved: Vec<TypeId> = type_args
                    .iter()
                    .map(|&a| self.resolve_deep(store, a))
                    .collect();
                if resolved == type_args {
                    top
                } else {
                    store.intern(Type::Enum {
                        def_id,
                        type_args: resolved,
                    })
                }
            }
            Type::Tuple(elems) => {
                let resolved: Vec<TypeId> =
                    elems.iter().map(|&e| self.resolve_deep(store, e)).collect();
                if resolved == elems {
                    top
                } else {
                    store.intern(Type::Tuple(resolved))
                }
            }
            Type::Vec(inner) => {
                let r = self.resolve_deep(store, inner);
                if r == inner {
                    top
                } else {
                    store.intern(Type::Vec(r))
                }
            }
            Type::Map { key, val } => {
                let rk = self.resolve_deep(store, key);
                let rv = self.resolve_deep(store, val);
                if rk == key && rv == val {
                    top
                } else {
                    store.intern(Type::Map { key: rk, val: rv })
                }
            }
            Type::Set(inner) => {
                let r = self.resolve_deep(store, inner);
                if r == inner {
                    top
                } else {
                    store.intern(Type::Set(r))
                }
            }
            Type::Ref(inner) => {
                let r = self.resolve_deep(store, inner);
                if r == inner {
                    top
                } else {
                    store.intern(Type::Ref(r))
                }
            }
            Type::RefMut(inner) => {
                let r = self.resolve_deep(store, inner);
                if r == inner {
                    top
                } else {
                    store.intern(Type::RefMut(r))
                }
            }
            Type::Function { params, ret } => {
                let rp: Vec<TypeId> = params
                    .iter()
                    .map(|&p| self.resolve_deep(store, p))
                    .collect();
                let rr = self.resolve_deep(store, ret);
                if rp == params && rr == ret {
                    top
                } else {
                    store.intern(Type::Function {
                        params: rp,
                        ret: rr,
                    })
                }
            }
            _ => top,
        }
    }
}

// ── Diagnostics ─────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub struct TypeDiagnostic {
    pub span: Span,
    pub kind: TypeDiagnosticKind,
}

#[derive(Debug, Clone)]
pub enum TypeDiagnosticKind {
    TypeMismatch {
        expected: String,
        found: String,
    },
    CannotInfer,
    NotCallable {
        ty: String,
    },
    WrongArgCount {
        expected: usize,
        found: usize,
    },
    UnknownField {
        ty: String,
        field: String,
    },
    MissingFields {
        ty: String,
        fields: Vec<String>,
    },
    NotNumeric {
        ty: String,
    },
    NoSuchMethod {
        ty: String,
        method: String,
    },
    MissingTraitMethod {
        trait_name: String,
        method_name: String,
    },
    TraitMethodMismatch {
        trait_name: String,
        method: String,
        detail: String,
    },
    BoundNotSatisfied {
        ty: String,
        trait_name: String,
        reason: Option<String>,
    },
    DuplicateTraitImpl {
        trait_name: String,
        ty: String,
    },
    BoundIsNotATrait {
        name: String,
    },
    OrphanImpl {
        trait_name: String,
        ty: String,
    },
    UnknownDeriveTrait {
        name: String,
    },
    PrivateField {
        ty: String,
        field: String,
    },
    CannotMutateImmutable {
        name: String,
    },
    RaiseInResultFunction,
    ThrowsOnResultFunction,
    PropagateInNonResultFunction,
    InvalidCast {
        from: String,
        to: String,
    },
    BorrowInReturnType,
    BorrowInFieldType,
}

// ── Signature types ─────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub struct FnSig {
    pub generic_params: Vec<DefId>,
    pub param_types: Vec<TypeId>,
    pub ret: TypeId,
    pub throws: bool,
}

#[derive(Debug, Clone)]
pub struct StructInfo {
    pub generic_params: Vec<DefId>,
    pub fields: StructFieldInfo,
}

#[derive(Debug, Clone)]
pub struct EnumInfo {
    pub generic_params: Vec<DefId>,
    pub variants: HashMap<DefId, VariantInfo>,
}

#[derive(Debug, Clone)]
pub struct VariantInfo {
    pub name: String,
    pub fields: StructFieldInfo,
}

#[derive(Debug, Clone)]
pub struct FieldEntry {
    pub name: String,
    pub ty: TypeId,
    pub is_public: bool,
}

#[derive(Debug, Clone)]
pub enum StructFieldInfo {
    Named(Vec<FieldEntry>),
    Positional(Vec<(TypeId, bool)>),
    Unit,
}

#[derive(Debug, Clone)]
struct ImplInfo {
    self_ty: TypeId,
    trait_def_id: Option<DefId>,
    methods: HashMap<String, DefId>,
}

#[derive(Debug, Clone)]
struct TraitInfo {
    #[allow(dead_code)]
    generic_params: Vec<DefId>,
    required_methods: HashMap<String, (DefId, FnSig)>,
}

// ── Result ──────────────────────────────────────────────────────────────────

pub struct TypeCheckResult {
    pub node_types: HashMap<NodeId, TypeId>,
    pub method_resolutions: HashMap<NodeId, DefId>,
    pub non_copy_nodes: HashSet<NodeId>,
    /// Non-copy nodes whose type implements Clone (subset of non_copy_nodes).
    pub cloneable_nodes: HashSet<NodeId>,
    /// For non-copy non-clone nodes, a note like "`Session` does not implement `Clone`".
    pub non_clone_notes: HashMap<NodeId, String>,
    pub fn_self_params: HashMap<DefId, SelfParam>,
    pub fn_sigs: HashMap<DefId, FnSig>,
    pub diagnostics: Vec<TypeDiagnostic>,
    pub enum_infos: HashMap<DefId, EnumInfo>,
    pub struct_infos: HashMap<DefId, StructInfo>,
    /// Maps (concrete_type_def_id, trait_method_def_id) → impl_method_def_id
    /// for runtime dispatch of trait methods on generic params.
    pub impl_dispatch: HashMap<(DefId, DefId), DefId>,
    /// Synthesized `default()` fn DefIds: struct_def_id → fn_def_id.
    pub derived_default_fns: HashMap<DefId, DefId>,
    /// Type storage — kept alive for downstream passes (IR lowering, interpreter).
    types: TypeStore,
}

impl TypeCheckResult {
    pub fn has_errors(&self) -> bool {
        !self.diagnostics.is_empty()
    }

    /// Look up the resolved `Type` for a `TypeId`. All inference variables
    /// have been eagerly resolved in `finish()`, so this is a direct index.
    pub fn get_type(&self, id: TypeId) -> &Type {
        self.types.get(id)
    }

    /// Look up the field info for a struct by its DefId.
    pub fn struct_fields(&self, def_id: DefId) -> Option<&StructFieldInfo> {
        self.struct_infos.get(&def_id).map(|info| &info.fields)
    }
}

/// Format a type for display (e.g. in LSP hover). Works post-check — all
/// inference variables have been resolved in `finish()`.
pub fn format_type(
    id: TypeId,
    result: &TypeCheckResult,
    definitions: &HashMap<DefId, Definition>,
) -> String {
    match result.get_type(id) {
        Type::I32 => "i32".into(),
        Type::I64 => "i64".into(),
        Type::F32 => "f32".into(),
        Type::F64 => "f64".into(),
        Type::Bool => "bool".into(),
        Type::Char => "char".into(),
        Type::Str => "String".into(),
        Type::Unit => "()".into(),
        Type::Never => "!".into(),
        Type::Error => "<error>".into(),
        Type::TypeVar(_) | Type::IntVar(_) | Type::FloatVar(_) => "_".into(),
        Type::Param(def_id) => match definitions.get(def_id) {
            Some(Definition::GenericParam { name, .. }) => name.clone(),
            _ => format!("?Param({:?})", def_id),
        },
        Type::Struct { def_id, type_args } | Type::Enum { def_id, type_args } => {
            let name = def_display_name(*def_id, definitions);
            if type_args.is_empty() {
                name
            } else {
                let args: Vec<_> = type_args
                    .iter()
                    .map(|&a| format_type(a, result, definitions))
                    .collect();
                format!("{}<{}>", name, args.join(", "))
            }
        }
        Type::Tuple(elems) => {
            let parts: Vec<_> = elems
                .iter()
                .map(|&e| format_type(e, result, definitions))
                .collect();
            format!("({})", parts.join(", "))
        }
        Type::Vec(inner) => format!("Vec<{}>", format_type(*inner, result, definitions)),
        Type::Map { key, val } => format!(
            "Map<{}, {}>",
            format_type(*key, result, definitions),
            format_type(*val, result, definitions)
        ),
        Type::Set(inner) => format!("Set<{}>", format_type(*inner, result, definitions)),
        Type::Range => "Range".into(),
        Type::Ref(inner) => format!("&{}", format_type(*inner, result, definitions)),
        Type::RefMut(inner) => format!("&var {}", format_type(*inner, result, definitions)),
        Type::Function { params, ret } => {
            let ps: Vec<_> = params
                .iter()
                .map(|&p| format_type(p, result, definitions))
                .collect();
            format!(
                "fn({}) -> {}",
                ps.join(", "),
                format_type(*ret, result, definitions)
            )
        }
    }
}

/// Format a function signature for LSP hover (e.g. `fn greet(name: String) -> () throws`).
pub fn format_fn_sig(
    name: &str,
    sig: &FnSig,
    result: &TypeCheckResult,
    definitions: &HashMap<DefId, Definition>,
) -> String {
    let params: Vec<String> = sig
        .param_types
        .iter()
        .map(|&t| format_type(t, result, definitions))
        .collect();
    let ret = format_type(sig.ret, result, definitions);
    let throws = if sig.throws { " throws" } else { "" };
    if ret == "()" {
        format!("fn {}({}){}", name, params.join(", "), throws)
    } else {
        format!("fn {}({}) -> {}{}", name, params.join(", "), ret, throws)
    }
}

fn def_display_name(def_id: DefId, definitions: &HashMap<DefId, Definition>) -> String {
    match definitions.get(&def_id) {
        Some(Definition::Struct { name, .. })
        | Some(Definition::Enum { name, .. })
        | Some(Definition::Fn { name, .. })
        | Some(Definition::Trait { name, .. })
        | Some(Definition::Builtin { name, .. }) => name.clone(),
        _ => format!("{:?}", def_id),
    }
}

// ── Checker ─────────────────────────────────────────────────────────────────

struct Checker<'a> {
    module: &'a Module,
    resolutions: &'a HashMap<NodeId, DefId>,
    definitions: &'a HashMap<DefId, Definition>,
    enum_variants: &'a HashMap<DefId, HashMap<String, DefId>>,
    stdlib: &'a BuiltinRegistry,

    types: TypeStore,
    subst: Substitution,
    node_types: HashMap<NodeId, TypeId>,
    def_types: HashMap<DefId, TypeId>,

    fn_sigs: HashMap<DefId, FnSig>,
    struct_infos: HashMap<DefId, StructInfo>,
    enum_infos: HashMap<DefId, EnumInfo>,
    impl_infos: Vec<ImplInfo>,
    trait_infos: HashMap<DefId, TraitInfo>,
    generic_bounds: HashMap<DefId, Vec<DefId>>,

    current_return_ty: Option<TypeId>,
    current_throws: bool,
    current_self_ty: Option<TypeId>,
    loop_break_tys: Vec<TypeId>,
    method_resolutions: HashMap<NodeId, DefId>,
    fn_self_params: HashMap<DefId, SelfParam>,
    diagnostics: Vec<TypeDiagnostic>,

    // Generic param scoping for resolve_named_type
    current_generic_scope: Vec<DefId>,

    // Synthetic DefId counter for stdlib generic params (counts down from u32::MAX)
    next_synthetic_def_id: u32,

    // Derive system
    module_levels: &'a HashMap<ModuleId, Level>,
    item_module: &'a HashMap<DefId, ModuleId>,
    derive_attrs: HashMap<DefId, HashSet<String>>,
    derived_default_fns: &'a HashMap<DefId, DefId>,

    // Field visibility: tracks which module the current fn body belongs to
    current_module_id: Option<ModuleId>,

    // Deferred field checks for TypeVar receivers (resolved after all bodies)
    deferred_field_checks: Vec<DeferredFieldCheck>,

    // Tracks nesting depth inside `try` blocks (raise inside try is valid in Result fns)
    in_try_depth: u32,
}

#[derive(Debug)]
struct DeferredFieldCheck {
    obj_ty: TypeId, // the TypeVar we couldn't resolve
    field_name: String,
    result_ty: TypeId, // fresh TypeVar returned as placeholder
    span: Span,
    module_id: Option<ModuleId>, // caller's module (for field visibility checks)
}

impl<'a> Checker<'a> {
    fn new(module: &'a Module, resolved: &'a ResolveResult) -> Self {
        Self {
            module,
            resolutions: &resolved.resolutions,
            definitions: &resolved.definitions,
            enum_variants: &resolved.enum_variants,
            stdlib: &resolved.stdlib,
            types: TypeStore::new(),
            subst: Substitution::new(),
            node_types: HashMap::new(),
            def_types: HashMap::new(),
            fn_sigs: HashMap::new(),
            struct_infos: HashMap::new(),
            enum_infos: HashMap::new(),
            impl_infos: Vec::new(),
            trait_infos: HashMap::new(),
            generic_bounds: HashMap::new(),
            current_return_ty: None,
            current_throws: false,
            current_self_ty: None,
            loop_break_tys: Vec::new(),
            method_resolutions: HashMap::new(),
            fn_self_params: HashMap::new(),
            diagnostics: Vec::new(),
            current_generic_scope: Vec::new(),
            module_levels: &resolved.module_levels,
            item_module: &resolved.item_module,
            derive_attrs: HashMap::new(),
            derived_default_fns: &resolved.derived_default_fns,
            current_module_id: None,
            deferred_field_checks: Vec::new(),
            in_try_depth: 0,
            next_synthetic_def_id: u32::MAX,
        }
    }

    fn fresh_def_id(&mut self) -> DefId {
        let id = DefId(self.next_synthetic_def_id);
        self.next_synthetic_def_id -= 1;
        id
    }

    fn item_level(&self, def_id: DefId) -> Level {
        self.item_module
            .get(&def_id)
            .and_then(|mid| self.module_levels.get(mid))
            .copied()
            .unwrap_or(Level::L0)
    }

    /// Check if a struct field is accessible from the current module.
    /// Returns true if access is allowed, false if private.
    fn check_field_visibility(
        &mut self,
        struct_def_id: DefId,
        field_name: &str,
        is_public: bool,
        span: Span,
    ) -> bool {
        // Only enforce at L1+
        let level = self.item_level(struct_def_id);
        if !matches!(level, Level::L1 | Level::L2) {
            return true;
        }
        // Same-module access is always allowed
        let struct_module = self.item_module.get(&struct_def_id).copied();
        if struct_module == self.current_module_id {
            return true;
        }
        // Cross-module: enforce pub
        if !is_public {
            self.error(
                span,
                TypeDiagnosticKind::PrivateField {
                    ty: self.def_name(struct_def_id),
                    field: field_name.to_string(),
                },
            );
            return false;
        }
        true
    }

    fn error(&mut self, span: Span, kind: TypeDiagnosticKind) {
        self.diagnostics.push(TypeDiagnostic { span, kind });
    }

    fn record(&mut self, node_id: NodeId, ty: TypeId) {
        self.node_types.insert(node_id, ty);
    }

    // ── Unification ─────────────────────────────────────────────────────

    fn resolve_ty(&self, id: TypeId) -> TypeId {
        self.subst.resolve(&self.types, id)
    }

    fn occurs_in(&self, var_id: u32, ty: TypeId) -> bool {
        let ty = self.resolve_ty(ty);
        match self.types.get(ty) {
            Type::TypeVar(v) | Type::IntVar(v) | Type::FloatVar(v) => *v == var_id,
            Type::Struct { type_args, .. } | Type::Enum { type_args, .. } => {
                type_args.iter().any(|&a| self.occurs_in(var_id, a))
            }
            Type::Tuple(elems) => elems.iter().any(|&e| self.occurs_in(var_id, e)),
            Type::Vec(inner) | Type::Set(inner) | Type::Ref(inner) | Type::RefMut(inner) => {
                self.occurs_in(var_id, *inner)
            }
            Type::Map { key, val } => self.occurs_in(var_id, *key) || self.occurs_in(var_id, *val),
            Type::Function { params, ret } => {
                params.iter().any(|&p| self.occurs_in(var_id, p)) || self.occurs_in(var_id, *ret)
            }
            _ => false,
        }
    }

    fn unify(&mut self, a: TypeId, b: TypeId, span: Span) -> TypeId {
        let a = self.resolve_ty(a);
        let b = self.resolve_ty(b);

        if a == b {
            return a;
        }

        let a_ty = self.types.get(a).clone();
        let b_ty = self.types.get(b).clone();

        match (&a_ty, &b_ty) {
            // Error is poison — absorbs everything silently
            (Type::Error, _) => return a,
            (_, Type::Error) => return b,

            // Never is bottom — unifies with anything, returns the other
            (Type::Never, _) => return b,
            (_, Type::Never) => return a,

            // TypeVar binds to anything (occurs check first)
            (Type::TypeVar(v), _) => {
                let v = *v;
                if !self.occurs_in(v, b) {
                    self.subst.bind(v, b);
                    return b;
                }
            }
            (_, Type::TypeVar(v)) => {
                let v = *v;
                if !self.occurs_in(v, a) {
                    self.subst.bind(v, a);
                    return a;
                }
            }

            // IntVar can unify with integer types or other IntVars
            (Type::IntVar(v), Type::I32 | Type::I64) => {
                self.subst.bind(*v, b);
                return b;
            }
            (Type::I32 | Type::I64, Type::IntVar(v)) => {
                self.subst.bind(*v, a);
                return a;
            }
            (Type::IntVar(v1), Type::IntVar(_v2)) => {
                self.subst.bind(*v1, b);
                return b;
            }

            // FloatVar can unify with float types or other FloatVars
            (Type::FloatVar(v), Type::F32 | Type::F64) => {
                self.subst.bind(*v, b);
                return b;
            }
            (Type::F32 | Type::F64, Type::FloatVar(v)) => {
                self.subst.bind(*v, a);
                return a;
            }
            (Type::FloatVar(v1), Type::FloatVar(_v2)) => {
                self.subst.bind(*v1, b);
                return b;
            }

            // IntVar can also unify with float types (integer literal promotion)
            (Type::IntVar(v), Type::F32 | Type::F64) => {
                self.subst.bind(*v, b);
                return b;
            }
            (Type::F32 | Type::F64, Type::IntVar(v)) => {
                self.subst.bind(*v, a);
                return a;
            }

            // IntVar + FloatVar: promote IntVar to FloatVar
            (Type::IntVar(v), Type::FloatVar(_)) => {
                self.subst.bind(*v, b);
                return b;
            }
            (Type::FloatVar(_), Type::IntVar(v)) => {
                self.subst.bind(*v, a);
                return a;
            }

            (
                Type::Struct {
                    def_id: d1,
                    type_args: a1,
                },
                Type::Struct {
                    def_id: d2,
                    type_args: a2,
                },
            ) if d1 == d2 && a1.len() == a2.len() => {
                let pairs: Vec<_> = a1.iter().zip(a2.iter()).map(|(&x, &y)| (x, y)).collect();
                for (x, y) in pairs {
                    self.unify(x, y, span);
                }
                return a;
            }

            (
                Type::Enum {
                    def_id: d1,
                    type_args: a1,
                },
                Type::Enum {
                    def_id: d2,
                    type_args: a2,
                },
            ) if d1 == d2 && a1.len() == a2.len() => {
                let pairs: Vec<_> = a1.iter().zip(a2.iter()).map(|(&x, &y)| (x, y)).collect();
                for (x, y) in pairs {
                    self.unify(x, y, span);
                }
                return a;
            }

            (Type::Tuple(elems_a), Type::Tuple(elems_b)) if elems_a.len() == elems_b.len() => {
                let pairs: Vec<_> = elems_a
                    .iter()
                    .zip(elems_b.iter())
                    .map(|(&x, &y)| (x, y))
                    .collect();
                for (x, y) in pairs {
                    self.unify(x, y, span);
                }
                return a;
            }

            (
                Type::Function {
                    params: p1,
                    ret: r1,
                },
                Type::Function {
                    params: p2,
                    ret: r2,
                },
            ) if p1.len() == p2.len() => {
                let param_pairs: Vec<_> = p1.iter().zip(p2.iter()).map(|(&x, &y)| (x, y)).collect();
                let r1 = *r1;
                let r2 = *r2;
                for (x, y) in param_pairs {
                    self.unify(x, y, span);
                }
                self.unify(r1, r2, span);
                return a;
            }

            (Type::Ref(inner_a), Type::Ref(inner_b)) => {
                let (ia, ib) = (*inner_a, *inner_b);
                self.unify(ia, ib, span);
                return a;
            }
            (Type::RefMut(inner_a), Type::RefMut(inner_b)) => {
                let (ia, ib) = (*inner_a, *inner_b);
                self.unify(ia, ib, span);
                return a;
            }

            (Type::Vec(inner_a), Type::Vec(inner_b)) => {
                let (ia, ib) = (*inner_a, *inner_b);
                self.unify(ia, ib, span);
                return a;
            }

            (Type::Map { key: ka, val: va }, Type::Map { key: kb, val: vb }) => {
                let (ka, va, kb, vb) = (*ka, *va, *kb, *vb);
                self.unify(ka, kb, span);
                self.unify(va, vb, span);
                return a;
            }

            (Type::Set(ia), Type::Set(ib)) => {
                let (ia, ib) = (*ia, *ib);
                self.unify(ia, ib, span);
                return a;
            }

            (Type::I32, Type::I32)
            | (Type::I64, Type::I64)
            | (Type::F32, Type::F32)
            | (Type::F64, Type::F64)
            | (Type::Bool, Type::Bool)
            | (Type::Char, Type::Char)
            | (Type::Str, Type::Str)
            | (Type::Unit, Type::Unit) => return a,

            (Type::Param(d1), Type::Param(d2)) if d1 == d2 => return a,

            // Auto-borrow: expected &T, got T → coerce T to &T
            (Type::Ref(inner_a), _) => {
                let inner = *inner_a;
                self.unify(inner, b, span);
                return a;
            }
            (Type::RefMut(inner_a), _) => {
                let inner = *inner_a;
                self.unify(inner, b, span);
                return a;
            }

            _ => {}
        }

        // Mismatch
        self.error(
            span,
            TypeDiagnosticKind::TypeMismatch {
                expected: self.display_type(a),
                found: self.display_type(b),
            },
        );
        self.types.error_ty
    }

    // ── Type display ────────────────────────────────────────────────────

    fn display_type(&self, id: TypeId) -> String {
        let id = self.resolve_ty(id);
        match self.types.get(id) {
            Type::I32 => "i32".into(),
            Type::I64 => "i64".into(),
            Type::F32 => "f32".into(),
            Type::F64 => "f64".into(),
            Type::Bool => "bool".into(),
            Type::Char => "char".into(),
            Type::Str => "String".into(),
            Type::Unit => "()".into(),
            Type::Never => "!".into(),
            Type::Error => "<error>".into(),
            Type::TypeVar(v) => format!("?T{}", v),
            Type::IntVar(v) => format!("?Int{}", v),
            Type::FloatVar(v) => format!("?Float{}", v),
            Type::Param(def_id) => {
                if let Some(def) = self.definitions.get(def_id) {
                    match def {
                        Definition::GenericParam { name, .. } => name.clone(),
                        _ => format!("?Param({:?})", def_id),
                    }
                } else {
                    format!("?Param({:?})", def_id)
                }
            }
            Type::Struct { def_id, type_args } => {
                let name = self.def_name(*def_id);
                if type_args.is_empty() {
                    name
                } else {
                    let args: Vec<_> = type_args.iter().map(|&a| self.display_type(a)).collect();
                    format!("{}<{}>", name, args.join(", "))
                }
            }
            Type::Enum { def_id, type_args } => {
                let name = self.def_name(*def_id);
                if type_args.is_empty() {
                    name
                } else {
                    let args: Vec<_> = type_args.iter().map(|&a| self.display_type(a)).collect();
                    format!("{}<{}>", name, args.join(", "))
                }
            }
            Type::Tuple(elems) => {
                let parts: Vec<_> = elems.iter().map(|&e| self.display_type(e)).collect();
                format!("({})", parts.join(", "))
            }
            Type::Vec(inner) => format!("Vec<{}>", self.display_type(*inner)),
            Type::Map { key, val } => format!(
                "Map<{}, {}>",
                self.display_type(*key),
                self.display_type(*val)
            ),
            Type::Set(inner) => format!("Set<{}>", self.display_type(*inner)),
            Type::Range => "Range".into(),
            Type::Ref(inner) => format!("&{}", self.display_type(*inner)),
            Type::RefMut(inner) => format!("&var {}", self.display_type(*inner)),
            Type::Function { params, ret } => {
                let ps: Vec<_> = params.iter().map(|&p| self.display_type(p)).collect();
                format!("fn({}) -> {}", ps.join(", "), self.display_type(*ret))
            }
        }
    }

    fn def_name(&self, def_id: DefId) -> String {
        match self.definitions.get(&def_id) {
            Some(Definition::Struct { name, .. }) => name.clone(),
            Some(Definition::Enum { name, .. }) => name.clone(),
            Some(Definition::Fn { name, .. }) => name.clone(),
            Some(Definition::Trait { name, .. }) => name.clone(),
            Some(Definition::Builtin { name, .. }) => name.clone(),
            _ => format!("{:?}", def_id),
        }
    }

    // ── TypeExpr resolution ─────────────────────────────────────────────

    fn resolve_type_expr(&mut self, ty: &Spanned<TypeExpr>) -> TypeId {
        match &ty.node {
            TypeExpr::Unit => self.types.unit_ty,
            TypeExpr::Infer => self.types.fresh_type_var(),
            TypeExpr::Error => self.types.error_ty,
            TypeExpr::Named { path, type_args } => {
                self.resolve_named_type(path, type_args, ty.span)
            }
            TypeExpr::Tuple(elems) => {
                let elem_tys: Vec<TypeId> =
                    elems.iter().map(|e| self.resolve_type_expr(e)).collect();
                if elem_tys.is_empty() {
                    self.types.unit_ty
                } else {
                    self.types.intern(Type::Tuple(elem_tys))
                }
            }
            TypeExpr::Ref(inner) => {
                let inner_ty = self.resolve_type_expr(inner);
                self.types.intern(Type::Ref(inner_ty))
            }
            TypeExpr::RefMut(inner) => {
                let inner_ty = self.resolve_type_expr(inner);
                self.types.intern(Type::RefMut(inner_ty))
            }
            TypeExpr::Function {
                params, return_ty, ..
            } => {
                let param_tys: Vec<TypeId> =
                    params.iter().map(|p| self.resolve_type_expr(p)).collect();
                let ret = self.resolve_type_expr(return_ty);
                self.types.intern(Type::Function {
                    params: param_tys,
                    ret,
                })
            }
        }
    }

    fn resolve_named_type(
        &mut self,
        path: &[Ident],
        type_args: &[Spanned<TypeExpr>],
        _span: Span,
    ) -> TypeId {
        if path.len() != 1 {
            // Multi-segment type paths not supported yet
            return self.types.error_ty;
        }

        let name = &path[0].name;
        let resolved_args: Vec<TypeId> = type_args
            .iter()
            .map(|a| self.resolve_type_expr(a))
            .collect();

        match name.as_str() {
            "i32" => return self.types.i32_ty,
            "i64" => return self.types.i64_ty,
            "f32" => return self.types.f32_ty,
            "f64" => return self.types.f64_ty,
            "bool" => return self.types.bool_ty,
            "char" => return self.types.char_ty,
            "String" => return self.types.str_ty,
            "Vec" => {
                let inner = if resolved_args.is_empty() {
                    self.types.fresh_type_var()
                } else {
                    resolved_args[0]
                };
                return self.types.intern(Type::Vec(inner));
            }
            "Map" => {
                let k = if resolved_args.is_empty() {
                    self.types.fresh_type_var()
                } else {
                    resolved_args[0]
                };
                let v = if resolved_args.len() < 2 {
                    self.types.fresh_type_var()
                } else {
                    resolved_args[1]
                };
                return self.types.intern(Type::Map { key: k, val: v });
            }
            "Set" => {
                let inner = if resolved_args.is_empty() {
                    self.types.fresh_type_var()
                } else {
                    resolved_args[0]
                };
                return self.types.intern(Type::Set(inner));
            }
            "Range" => return self.types.range_ty,
            "Self" => {
                if let Some(self_ty) = self.current_self_ty {
                    return self_ty;
                }
                return self.types.error_ty;
            }
            _ => {}
        }

        // Check current generic scope first (handles same-name params in different functions)
        for &param_def_id in &self.current_generic_scope {
            if let Some(Definition::GenericParam { name: n, .. }) =
                self.definitions.get(&param_def_id)
            {
                if n == name {
                    return self.types.intern(Type::Param(param_def_id));
                }
            }
        }

        for def in self.definitions.values() {
            match def {
                Definition::Struct {
                    def_id, name: n, ..
                } if n == name => {
                    return self.types.intern(Type::Struct {
                        def_id: *def_id,
                        type_args: resolved_args,
                    });
                }
                Definition::Enum {
                    def_id, name: n, ..
                } if n == name => {
                    return self.types.intern(Type::Enum {
                        def_id: *def_id,
                        type_args: resolved_args,
                    });
                }
                Definition::GenericParam {
                    def_id, name: n, ..
                } if n == name => {
                    return self.types.intern(Type::Param(*def_id));
                }
                _ => {}
            }
        }

        // Not found — error already reported by resolver
        self.types.error_ty
    }

    // ── Generic instantiation ───────────────────────────────────────────

    fn instantiate_generics(&mut self, params: &[DefId]) -> HashMap<DefId, TypeId> {
        let mut map = HashMap::new();
        for &def_id in params {
            let fresh = self.types.fresh_type_var();
            map.insert(def_id, fresh);
        }
        map
    }

    fn substitute_ty(&mut self, ty: TypeId, map: &HashMap<DefId, TypeId>) -> TypeId {
        if map.is_empty() {
            return ty;
        }
        let ty = self.resolve_ty(ty);
        match self.types.get(ty).clone() {
            Type::Param(def_id) => {
                if let Some(&replacement) = map.get(&def_id) {
                    replacement
                } else {
                    ty
                }
            }
            Type::Struct { def_id, type_args } => {
                let new_args: Vec<_> = type_args
                    .iter()
                    .map(|&a| self.substitute_ty(a, map))
                    .collect();
                self.types.intern(Type::Struct {
                    def_id,
                    type_args: new_args,
                })
            }
            Type::Enum { def_id, type_args } => {
                let new_args: Vec<_> = type_args
                    .iter()
                    .map(|&a| self.substitute_ty(a, map))
                    .collect();
                self.types.intern(Type::Enum {
                    def_id,
                    type_args: new_args,
                })
            }
            Type::Tuple(elems) => {
                let new_elems: Vec<_> = elems.iter().map(|&e| self.substitute_ty(e, map)).collect();
                self.types.intern(Type::Tuple(new_elems))
            }
            Type::Vec(inner) => {
                let new_inner = self.substitute_ty(inner, map);
                self.types.intern(Type::Vec(new_inner))
            }
            Type::Map { key, val } => {
                let nk = self.substitute_ty(key, map);
                let nv = self.substitute_ty(val, map);
                self.types.intern(Type::Map { key: nk, val: nv })
            }
            Type::Set(inner) => {
                let ni = self.substitute_ty(inner, map);
                self.types.intern(Type::Set(ni))
            }
            Type::Ref(inner) => {
                let new_inner = self.substitute_ty(inner, map);
                self.types.intern(Type::Ref(new_inner))
            }
            Type::RefMut(inner) => {
                let new_inner = self.substitute_ty(inner, map);
                self.types.intern(Type::RefMut(new_inner))
            }
            Type::Function { params, ret } => {
                let new_params: Vec<_> =
                    params.iter().map(|&p| self.substitute_ty(p, map)).collect();
                let new_ret = self.substitute_ty(ret, map);
                self.types.intern(Type::Function {
                    params: new_params,
                    ret: new_ret,
                })
            }
            _ => ty,
        }
    }

    // ── Literal inference ───────────────────────────────────────────────

    fn infer_literal(&mut self, lit: &Literal) -> TypeId {
        match lit {
            Literal::Int(_) => self.types.fresh_int_var(),
            Literal::Float(_) => self.types.fresh_float_var(),
            Literal::String(_) => self.types.str_ty,
            Literal::Bool(_) => self.types.bool_ty,
            Literal::Char(_) => self.types.char_ty,
        }
    }

    // ── Pass 1: Collect signatures ──────────────────────────────────────

    fn collect_signatures(&mut self) {
        for def in self.definitions.values() {
            if let Definition::Builtin { def_id, name } = def {
                let ty = match name.as_str() {
                    "i32" => self.types.i32_ty,
                    "i64" => self.types.i64_ty,
                    "f32" => self.types.f32_ty,
                    "f64" => self.types.f64_ty,
                    "bool" => self.types.bool_ty,
                    "char" => self.types.char_ty,
                    "String" => self.types.str_ty,
                    _ => self.types.error_ty,
                };
                self.def_types.insert(*def_id, ty);
            }
        }

        // Pass 1a: Collect traits first (so collect_impl can look them up)
        for item in &self.module.items {
            if let Item::Trait(t) = &item.node {
                self.collect_trait(t);
            }
        }

        for item in &self.module.items {
            match &item.node {
                Item::Fn(f) => self.collect_fn_sig(f),
                Item::Struct(s) => self.collect_struct(s),
                Item::Enum(e) => self.collect_enum(e),
                Item::Impl(i) => self.collect_impl(i),
                Item::Trait(_) | Item::Use(_) | Item::Error => {}
            }
        }
    }

    fn register_stdlib(&mut self) {
        let stdlib = self.stdlib;

        // print/println: accept one argument of any type, return Unit
        // Each gets a synthetic generic param so every call site instantiates fresh.
        for &name in &["print", "println"] {
            if let Some(&def_id) = stdlib.functions.get(name) {
                let generic_def_id = self.fresh_def_id();
                let param_ty = self.types.intern(Type::Param(generic_def_id));
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![generic_def_id],
                        param_types: vec![param_ty],
                        ret: self.types.unit_ty,
                        throws: false,
                    },
                );
            }
        }

        let str_ty = self.types.str_ty;
        let i32_ty = self.types.i32_ty;
        let i64_ty = self.types.i64_ty;
        let f64_ty = self.types.f64_ty;
        let bool_ty = self.types.bool_ty;
        let _unit_ty = self.types.unit_ty;

        if let Some(&def_id) = stdlib.functions.get("panic") {
            self.fn_sigs.insert(
                def_id,
                FnSig {
                    generic_params: vec![],
                    param_types: vec![str_ty],
                    ret: self.types.never_ty,
                    throws: false,
                },
            );
        }

        let methods = &stdlib.methods;

        // ── String methods ──────────────────────────────────────────────
        let mut str_methods = HashMap::new();
        let vec_str_ty = self.types.intern(Type::Vec(str_ty));
        let vec_char_ty = self.types.intern(Type::Vec(self.types.char_ty));
        let str_method_sigs: &[(&str, Vec<TypeId>, TypeId)] = &[
            ("len", vec![], i32_ty),
            ("is_empty", vec![], bool_ty),
            ("contains", vec![str_ty], bool_ty),
            ("to_uppercase", vec![], str_ty),
            ("to_lowercase", vec![], str_ty),
            ("trim", vec![], str_ty),
            ("to_string", vec![], str_ty),
            ("split", vec![str_ty], vec_str_ty),
            ("chars", vec![], vec_char_ty),
        ];
        for (name, param_types, ret) in str_method_sigs {
            if let Some(&def_id) = methods.get(&("String", *name)) {
                str_methods.insert(name.to_string(), def_id);
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![],
                        param_types: param_types.clone(),
                        ret: *ret,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Ref);
            }
        }
        self.impl_infos.push(ImplInfo {
            self_ty: str_ty,
            trait_def_id: None,
            methods: str_methods,
        });

        // ── i32 methods ─────────────────────────────────────────────────
        let mut i32_methods_map = HashMap::new();
        let i32_method_sigs: &[(&str, Vec<TypeId>, TypeId)] = &[
            ("to_string", vec![], str_ty),
            ("abs", vec![], i32_ty),
            ("min", vec![i32_ty], i32_ty),
            ("max", vec![i32_ty], i32_ty),
        ];
        for (name, param_types, ret) in i32_method_sigs {
            if let Some(&def_id) = methods.get(&("i32", *name)) {
                i32_methods_map.insert(name.to_string(), def_id);
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![],
                        param_types: param_types.clone(),
                        ret: *ret,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Ref);
            }
        }
        self.impl_infos.push(ImplInfo {
            self_ty: i32_ty,
            trait_def_id: None,
            methods: i32_methods_map,
        });

        // ── i64 methods ─────────────────────────────────────────────────
        let mut i64_methods_map = HashMap::new();
        let i64_method_sigs: &[(&str, Vec<TypeId>, TypeId)] =
            &[("to_string", vec![], str_ty), ("abs", vec![], i64_ty)];
        for (name, param_types, ret) in i64_method_sigs {
            if let Some(&def_id) = methods.get(&("i64", *name)) {
                i64_methods_map.insert(name.to_string(), def_id);
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![],
                        param_types: param_types.clone(),
                        ret: *ret,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Ref);
            }
        }
        self.impl_infos.push(ImplInfo {
            self_ty: i64_ty,
            trait_def_id: None,
            methods: i64_methods_map,
        });

        // ── f64 methods ─────────────────────────────────────────────────
        let mut f64_methods_map = HashMap::new();
        let f64_method_sigs: &[(&str, Vec<TypeId>, TypeId)] = &[
            ("to_string", vec![], str_ty),
            ("abs", vec![], f64_ty),
            ("min", vec![f64_ty], f64_ty),
            ("max", vec![f64_ty], f64_ty),
            ("exact_eq", vec![f64_ty], bool_ty),
            ("approx_eq", vec![f64_ty, f64_ty], bool_ty),
            ("floor", vec![], i32_ty),
            ("ceil", vec![], i32_ty),
            ("round", vec![], i32_ty),
            ("trunc", vec![], i32_ty),
        ];
        for (name, param_types, ret) in f64_method_sigs {
            if let Some(&def_id) = methods.get(&("f64", *name)) {
                f64_methods_map.insert(name.to_string(), def_id);
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![],
                        param_types: param_types.clone(),
                        ret: *ret,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Ref);
            }
        }
        self.impl_infos.push(ImplInfo {
            self_ty: f64_ty,
            trait_def_id: None,
            methods: f64_methods_map,
        });

        // ── f32 methods ─────────────────────────────────────────────────
        let f32_ty = self.types.f32_ty;
        let mut f32_methods_map = HashMap::new();
        let f32_method_sigs: &[(&str, Vec<TypeId>, TypeId)] = &[
            ("to_string", vec![], str_ty),
            ("abs", vec![], f32_ty),
            ("min", vec![f32_ty], f32_ty),
            ("max", vec![f32_ty], f32_ty),
            ("exact_eq", vec![f32_ty], bool_ty),
            ("approx_eq", vec![f32_ty, f32_ty], bool_ty),
            ("floor", vec![], i32_ty),
            ("ceil", vec![], i32_ty),
            ("round", vec![], i32_ty),
            ("trunc", vec![], i32_ty),
        ];
        for (name, param_types, ret) in f32_method_sigs {
            if let Some(&def_id) = methods.get(&("f32", *name)) {
                f32_methods_map.insert(name.to_string(), def_id);
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![],
                        param_types: param_types.clone(),
                        ret: *ret,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Ref);
            }
        }
        self.impl_infos.push(ImplInfo {
            self_ty: f32_ty,
            trait_def_id: None,
            methods: f32_methods_map,
        });

        // ── bool methods ────────────────────────────────────────────────
        let mut bool_methods_map = HashMap::new();
        if let Some(&def_id) = methods.get(&("bool", "to_string")) {
            bool_methods_map.insert("to_string".to_string(), def_id);
            self.fn_sigs.insert(
                def_id,
                FnSig {
                    generic_params: vec![],
                    param_types: vec![],
                    ret: str_ty,
                    throws: false,
                },
            );
            self.fn_self_params.insert(def_id, SelfParam::Ref);
        }
        self.impl_infos.push(ImplInfo {
            self_ty: bool_ty,
            trait_def_id: None,
            methods: bool_methods_map,
        });

        // ── char methods ────────────────────────────────────────────────
        let char_ty = self.types.char_ty;
        let mut char_methods_map = HashMap::new();
        if let Some(&def_id) = methods.get(&("char", "to_string")) {
            char_methods_map.insert("to_string".to_string(), def_id);
            self.fn_sigs.insert(
                def_id,
                FnSig {
                    generic_params: vec![],
                    param_types: vec![],
                    ret: str_ty,
                    throws: false,
                },
            );
            self.fn_self_params.insert(def_id, SelfParam::Ref);
        }
        self.impl_infos.push(ImplInfo {
            self_ty: char_ty,
            trait_def_id: None,
            methods: char_methods_map,
        });

        // ── Vec<T> ───────────────────────────────────────────────────
        let vec_t_param = stdlib.vec_t_param;

        if let Some(&def_id) = stdlib.functions.get("Vec::new") {
            let fresh_t = self.types.intern(Type::Param(vec_t_param));
            let ret_ty = self.types.intern(Type::Vec(fresh_t));
            self.fn_sigs.insert(
                def_id,
                FnSig {
                    generic_params: vec![vec_t_param],
                    param_types: vec![],
                    ret: ret_ty,
                    throws: false,
                },
            );
        }

        // ── ParseError enum type ──
        let parse_error_ty = self.types.intern(Type::Enum {
            def_id: stdlib.parse_error_type,
            type_args: vec![],
        });
        self.def_types
            .insert(stdlib.parse_error_type, parse_error_ty);

        let mut pe_variants = HashMap::new();
        pe_variants.insert(
            stdlib.parse_error_invalid_integer,
            VariantInfo {
                name: "InvalidInteger".to_string(),
                fields: StructFieldInfo::Positional(vec![(self.types.str_ty, true)]),
            },
        );
        pe_variants.insert(
            stdlib.parse_error_invalid_float,
            VariantInfo {
                name: "InvalidFloat".to_string(),
                fields: StructFieldInfo::Positional(vec![(self.types.str_ty, true)]),
            },
        );
        pe_variants.insert(
            stdlib.parse_error_invalid_bool,
            VariantInfo {
                name: "InvalidBool".to_string(),
                fields: StructFieldInfo::Positional(vec![(self.types.str_ty, true)]),
            },
        );
        self.enum_infos.insert(
            stdlib.parse_error_type,
            EnumInfo {
                generic_params: vec![],
                variants: pe_variants,
            },
        );

        if let Some(&def_id) = stdlib.functions.get("i32::parse") {
            let result_ty = self.types.intern(Type::Enum {
                def_id: stdlib.result_type,
                type_args: vec![self.types.i32_ty, parse_error_ty],
            });
            self.fn_sigs.insert(
                def_id,
                FnSig {
                    generic_params: vec![],
                    param_types: vec![self.types.str_ty],
                    ret: result_ty,
                    throws: false,
                },
            );
        }

        if let Some(&def_id) = stdlib.functions.get("i64::parse") {
            let result_ty = self.types.intern(Type::Enum {
                def_id: stdlib.result_type,
                type_args: vec![self.types.i64_ty, parse_error_ty],
            });
            self.fn_sigs.insert(
                def_id,
                FnSig {
                    generic_params: vec![],
                    param_types: vec![self.types.str_ty],
                    ret: result_ty,
                    throws: false,
                },
            );
        }

        if let Some(&def_id) = stdlib.functions.get("f32::parse") {
            let result_ty = self.types.intern(Type::Enum {
                def_id: stdlib.result_type,
                type_args: vec![self.types.f32_ty, parse_error_ty],
            });
            self.fn_sigs.insert(
                def_id,
                FnSig {
                    generic_params: vec![],
                    param_types: vec![self.types.str_ty],
                    ret: result_ty,
                    throws: false,
                },
            );
        }

        if let Some(&def_id) = stdlib.functions.get("f64::parse") {
            let result_ty = self.types.intern(Type::Enum {
                def_id: stdlib.result_type,
                type_args: vec![self.types.f64_ty, parse_error_ty],
            });
            self.fn_sigs.insert(
                def_id,
                FnSig {
                    generic_params: vec![],
                    param_types: vec![self.types.str_ty],
                    ret: result_ty,
                    throws: false,
                },
            );
        }

        if let Some(&def_id) = stdlib.functions.get("bool::parse") {
            let result_ty = self.types.intern(Type::Enum {
                def_id: stdlib.result_type,
                type_args: vec![self.types.bool_ty, parse_error_ty],
            });
            self.fn_sigs.insert(
                def_id,
                FnSig {
                    generic_params: vec![],
                    param_types: vec![self.types.str_ty],
                    ret: result_ty,
                    throws: false,
                },
            );
        }

        let io_error_ty = self.types.intern(Type::Enum {
            def_id: stdlib.io_error_type,
            type_args: vec![],
        });
        self.def_types.insert(stdlib.io_error_type, io_error_ty);

        let mut ie_variants = HashMap::new();
        ie_variants.insert(
            stdlib.io_error_stdin_read_failed,
            VariantInfo {
                name: "StdinReadFailed".to_string(),
                fields: StructFieldInfo::Positional(vec![(self.types.str_ty, true)]),
            },
        );
        self.enum_infos.insert(
            stdlib.io_error_type,
            EnumInfo {
                generic_params: vec![],
                variants: ie_variants,
            },
        );

        if let Some(&def_id) = stdlib.functions.get("input") {
            let result_ty = self.types.intern(Type::Enum {
                def_id: stdlib.result_type,
                type_args: vec![self.types.str_ty, io_error_ty],
            });
            self.fn_sigs.insert(
                def_id,
                FnSig {
                    generic_params: vec![],
                    param_types: vec![self.types.str_ty],
                    ret: result_ty,
                    throws: false,
                },
            );
        }

        if let Some(&def_id) = stdlib.methods.get(&("IoError", "to_string")) {
            self.fn_sigs.insert(
                def_id,
                FnSig {
                    generic_params: vec![],
                    param_types: vec![],
                    ret: self.types.str_ty,
                    throws: false,
                },
            );
            self.fn_self_params.insert(def_id, SelfParam::Ref);

            let mut ie_methods = HashMap::new();
            ie_methods.insert("to_string".to_string(), def_id);
            self.impl_infos.push(ImplInfo {
                self_ty: io_error_ty,
                trait_def_id: None,
                methods: ie_methods,
            });
        }

        if let Some(&def_id) = stdlib.methods.get(&("ParseError", "to_string")) {
            self.fn_sigs.insert(
                def_id,
                FnSig {
                    generic_params: vec![],
                    param_types: vec![],
                    ret: self.types.str_ty,
                    throws: false,
                },
            );
            self.fn_self_params.insert(def_id, SelfParam::Ref);

            let mut pe_methods = HashMap::new();
            pe_methods.insert("to_string".to_string(), def_id);
            self.impl_infos.push(ImplInfo {
                self_ty: parse_error_ty,
                trait_def_id: None,
                methods: pe_methods,
            });
        }

        // The impl self_ty is Vec<Param(vec_t_param)> — a generic Vec.
        let t_ty = self.types.intern(Type::Param(vec_t_param));
        let vec_self_ty = self.types.intern(Type::Vec(t_ty));

        let mut vec_methods_map = HashMap::new();

        if let Some(&def_id) = methods.get(&("Vec", "push")) {
            vec_methods_map.insert("push".to_string(), def_id);
            self.fn_sigs.insert(
                def_id,
                FnSig {
                    generic_params: vec![vec_t_param],
                    param_types: vec![t_ty],
                    ret: self.types.unit_ty,
                    throws: false,
                },
            );
            self.fn_self_params.insert(def_id, SelfParam::RefMut);
        }

        if let Some(&def_id) = methods.get(&("Vec", "pop")) {
            vec_methods_map.insert("pop".to_string(), def_id);
            self.fn_sigs.insert(
                def_id,
                FnSig {
                    generic_params: vec![vec_t_param],
                    param_types: vec![],
                    ret: t_ty,
                    throws: false,
                },
            );
            self.fn_self_params.insert(def_id, SelfParam::RefMut);
        }

        if let Some(&def_id) = methods.get(&("Vec", "len")) {
            vec_methods_map.insert("len".to_string(), def_id);
            self.fn_sigs.insert(
                def_id,
                FnSig {
                    generic_params: vec![],
                    param_types: vec![],
                    ret: i32_ty,
                    throws: false,
                },
            );
            self.fn_self_params.insert(def_id, SelfParam::Ref);
        }

        if let Some(&def_id) = methods.get(&("Vec", "is_empty")) {
            vec_methods_map.insert("is_empty".to_string(), def_id);
            self.fn_sigs.insert(
                def_id,
                FnSig {
                    generic_params: vec![],
                    param_types: vec![],
                    ret: bool_ty,
                    throws: false,
                },
            );
            self.fn_self_params.insert(def_id, SelfParam::Ref);
        }

        if let Some(&def_id) = methods.get(&("Vec", "get")) {
            vec_methods_map.insert("get".to_string(), def_id);
            self.fn_sigs.insert(
                def_id,
                FnSig {
                    generic_params: vec![vec_t_param],
                    param_types: vec![i32_ty],
                    ret: t_ty,
                    throws: false,
                },
            );
            self.fn_self_params.insert(def_id, SelfParam::Ref);
        }

        self.impl_infos.push(ImplInfo {
            self_ty: vec_self_ty,
            trait_def_id: None,
            methods: vec_methods_map,
        });

        // ── Result<T, E> ────────────────────────────────────────────
        {
            let result_t = stdlib.result_t_param;
            let result_e = stdlib.result_e_param;
            let t_ty = self.types.intern(Type::Param(result_t));
            let e_ty = self.types.intern(Type::Param(result_e));

            let mut variants = HashMap::new();
            variants.insert(
                stdlib.result_ok,
                VariantInfo {
                    name: "Ok".to_string(),
                    fields: StructFieldInfo::Positional(vec![(t_ty, true)]),
                },
            );
            variants.insert(
                stdlib.result_err,
                VariantInfo {
                    name: "Err".to_string(),
                    fields: StructFieldInfo::Positional(vec![(e_ty, true)]),
                },
            );
            self.enum_infos.insert(
                stdlib.result_type,
                EnumInfo {
                    generic_params: vec![result_t, result_e],
                    variants,
                },
            );

            let result_enum_ty = self.types.intern(Type::Enum {
                def_id: stdlib.result_type,
                type_args: vec![t_ty, e_ty],
            });
            self.def_types.insert(stdlib.result_type, result_enum_ty);

            let result_method_names = [
                "unwrap",
                "throw",
                "is_ok",
                "is_err",
                "unwrap_or",
                "ok",
                "err",
                "map",
                "and_then",
                "unwrap_or_else",
                "map_err",
            ];
            let mut result_methods_map = HashMap::new();
            for name in result_method_names {
                if let Some(&def_id) = methods.get(&("Result", name)) {
                    result_methods_map.insert(name.to_string(), def_id);
                }
            }

            if let Some(&def_id) = methods.get(&("Result", "unwrap")) {
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![result_t, result_e],
                        param_types: vec![],
                        ret: t_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Owned);
            }

            if let Some(&def_id) = methods.get(&("Result", "throw")) {
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![result_t, result_e],
                        param_types: vec![],
                        ret: t_ty,
                        throws: true,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Owned);
            }

            if let Some(&def_id) = methods.get(&("Result", "is_ok")) {
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![result_t, result_e],
                        param_types: vec![],
                        ret: self.types.bool_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Ref);
            }

            if let Some(&def_id) = methods.get(&("Result", "is_err")) {
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![result_t, result_e],
                        param_types: vec![],
                        ret: self.types.bool_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Ref);
            }

            if let Some(&def_id) = methods.get(&("Result", "unwrap_or")) {
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![result_t, result_e],
                        param_types: vec![t_ty],
                        ret: t_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Owned);
            }

            if let Some(&def_id) = methods.get(&("Result", "ok")) {
                let option_t_ty = self.types.intern(Type::Enum {
                    def_id: stdlib.option_type,
                    type_args: vec![t_ty],
                });
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![result_t, result_e],
                        param_types: vec![],
                        ret: option_t_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Owned);
            }

            if let Some(&def_id) = methods.get(&("Result", "err")) {
                let option_e_ty = self.types.intern(Type::Enum {
                    def_id: stdlib.option_type,
                    type_args: vec![e_ty],
                });
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![result_t, result_e],
                        param_types: vec![],
                        ret: option_e_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Owned);
            }

            // Closure combinators — shared U param
            let u_param = stdlib.combinator_u_param;
            let u_ty = self.types.intern(Type::Param(u_param));

            if let Some(&def_id) = methods.get(&("Result", "map")) {
                let fn_ty = self.types.intern(Type::Function {
                    params: vec![t_ty],
                    ret: u_ty,
                });
                let ret_ty = self.types.intern(Type::Enum {
                    def_id: stdlib.result_type,
                    type_args: vec![u_ty, e_ty],
                });
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![result_t, result_e, u_param],
                        param_types: vec![fn_ty],
                        ret: ret_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Owned);
            }

            if let Some(&def_id) = methods.get(&("Result", "and_then")) {
                let result_u_e = self.types.intern(Type::Enum {
                    def_id: stdlib.result_type,
                    type_args: vec![u_ty, e_ty],
                });
                let fn_ty = self.types.intern(Type::Function {
                    params: vec![t_ty],
                    ret: result_u_e,
                });
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![result_t, result_e, u_param],
                        param_types: vec![fn_ty],
                        ret: result_u_e,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Owned);
            }

            if let Some(&def_id) = methods.get(&("Result", "map_err")) {
                let fn_ty = self.types.intern(Type::Function {
                    params: vec![e_ty],
                    ret: u_ty,
                });
                let ret_ty = self.types.intern(Type::Enum {
                    def_id: stdlib.result_type,
                    type_args: vec![t_ty, u_ty],
                });
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![result_t, result_e, u_param],
                        param_types: vec![fn_ty],
                        ret: ret_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Owned);
            }

            if let Some(&def_id) = methods.get(&("Result", "unwrap_or_else")) {
                let fn_ty = self.types.intern(Type::Function {
                    params: vec![e_ty],
                    ret: t_ty,
                });
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![result_t, result_e],
                        param_types: vec![fn_ty],
                        ret: t_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Owned);
            }

            self.impl_infos.push(ImplInfo {
                self_ty: result_enum_ty,
                trait_def_id: None,
                methods: result_methods_map,
            });
        }

        // ── Option<T> ───────────────────────────────────────────────
        {
            let option_t = stdlib.option_t_param;
            let t_ty = self.types.intern(Type::Param(option_t));

            let mut variants = HashMap::new();
            variants.insert(
                stdlib.option_some,
                VariantInfo {
                    name: "Some".to_string(),
                    fields: StructFieldInfo::Positional(vec![(t_ty, true)]),
                },
            );
            variants.insert(
                stdlib.option_none,
                VariantInfo {
                    name: "None".to_string(),
                    fields: StructFieldInfo::Unit,
                },
            );
            self.enum_infos.insert(
                stdlib.option_type,
                EnumInfo {
                    generic_params: vec![option_t],
                    variants,
                },
            );

            let option_enum_ty = self.types.intern(Type::Enum {
                def_id: stdlib.option_type,
                type_args: vec![t_ty],
            });
            self.def_types.insert(stdlib.option_type, option_enum_ty);

            let option_method_names = [
                "unwrap",
                "is_some",
                "is_none",
                "unwrap_or",
                "ok_or",
                "map",
                "and_then",
                "unwrap_or_else",
                "ok_or_else",
                "throw",
            ];
            let mut option_methods_map = HashMap::new();
            for name in option_method_names {
                if let Some(&def_id) = methods.get(&("Option", name)) {
                    option_methods_map.insert(name.to_string(), def_id);
                }
            }

            if let Some(&def_id) = methods.get(&("Option", "unwrap")) {
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![option_t],
                        param_types: vec![],
                        ret: t_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Owned);
            }

            if let Some(&def_id) = methods.get(&("Option", "is_some")) {
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![option_t],
                        param_types: vec![],
                        ret: self.types.bool_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Ref);
            }

            if let Some(&def_id) = methods.get(&("Option", "is_none")) {
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![option_t],
                        param_types: vec![],
                        ret: self.types.bool_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Ref);
            }

            if let Some(&def_id) = methods.get(&("Option", "unwrap_or")) {
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![option_t],
                        param_types: vec![t_ty],
                        ret: t_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Owned);
            }

            // Shared U param for ok_or and closure combinators
            let u_param = stdlib.combinator_u_param;
            let u_ty = self.types.intern(Type::Param(u_param));

            if let Some(&def_id) = methods.get(&("Option", "ok_or")) {
                let result_ty = self.types.intern(Type::Enum {
                    def_id: stdlib.result_type,
                    type_args: vec![t_ty, u_ty],
                });
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![option_t, u_param],
                        param_types: vec![u_ty],
                        ret: result_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Owned);
            }

            if let Some(&def_id) = methods.get(&("Option", "map")) {
                let fn_ty = self.types.intern(Type::Function {
                    params: vec![t_ty],
                    ret: u_ty,
                });
                let ret_ty = self.types.intern(Type::Enum {
                    def_id: stdlib.option_type,
                    type_args: vec![u_ty],
                });
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![option_t, u_param],
                        param_types: vec![fn_ty],
                        ret: ret_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Owned);
            }

            if let Some(&def_id) = methods.get(&("Option", "and_then")) {
                let option_u = self.types.intern(Type::Enum {
                    def_id: stdlib.option_type,
                    type_args: vec![u_ty],
                });
                let fn_ty = self.types.intern(Type::Function {
                    params: vec![t_ty],
                    ret: option_u,
                });
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![option_t, u_param],
                        param_types: vec![fn_ty],
                        ret: option_u,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Owned);
            }

            if let Some(&def_id) = methods.get(&("Option", "unwrap_or_else")) {
                let fn_ty = self.types.intern(Type::Function {
                    params: vec![],
                    ret: t_ty,
                });
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![option_t],
                        param_types: vec![fn_ty],
                        ret: t_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Owned);
            }

            if let Some(&def_id) = methods.get(&("Option", "ok_or_else")) {
                let fn_ty = self.types.intern(Type::Function {
                    params: vec![],
                    ret: u_ty,
                });
                let result_ty = self.types.intern(Type::Enum {
                    def_id: stdlib.result_type,
                    type_args: vec![t_ty, u_ty],
                });
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![option_t, u_param],
                        param_types: vec![fn_ty],
                        ret: result_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Owned);
            }

            if let Some(&def_id) = methods.get(&("Option", "throw")) {
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![option_t],
                        param_types: vec![],
                        ret: t_ty,
                        throws: true,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Owned);
            }

            self.impl_infos.push(ImplInfo {
                self_ty: option_enum_ty,
                trait_def_id: None,
                methods: option_methods_map,
            });
        }

        // ── Map<K, V> ────────────────────────────────────────────────
        {
            let map_k_param = stdlib.map_k_param;
            let map_v_param = stdlib.map_v_param;
            let k_ty = self.types.intern(Type::Param(map_k_param));
            let v_ty = self.types.intern(Type::Param(map_v_param));
            let map_self_ty = self.types.intern(Type::Map {
                key: k_ty,
                val: v_ty,
            });

            self.generic_bounds
                .insert(map_k_param, vec![stdlib.eq_trait, stdlib.hash_trait]);

            if let Some(&def_id) = stdlib.functions.get("Map::new") {
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![map_k_param, map_v_param],
                        param_types: vec![],
                        ret: map_self_ty,
                        throws: false,
                    },
                );
            }

            let mut map_methods_map = HashMap::new();

            if let Some(&def_id) = methods.get(&("Map", "insert")) {
                map_methods_map.insert("insert".to_string(), def_id);
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![map_k_param, map_v_param],
                        param_types: vec![k_ty, v_ty],
                        ret: self.types.unit_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::RefMut);
            }

            if let Some(&def_id) = methods.get(&("Map", "get")) {
                map_methods_map.insert("get".to_string(), def_id);
                let option_v = self.types.intern(Type::Enum {
                    def_id: stdlib.option_type,
                    type_args: vec![v_ty],
                });
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![map_k_param, map_v_param],
                        param_types: vec![k_ty],
                        ret: option_v,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Ref);
            }

            if let Some(&def_id) = methods.get(&("Map", "contains_key")) {
                map_methods_map.insert("contains_key".to_string(), def_id);
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![map_k_param, map_v_param],
                        param_types: vec![k_ty],
                        ret: bool_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Ref);
            }

            if let Some(&def_id) = methods.get(&("Map", "remove")) {
                map_methods_map.insert("remove".to_string(), def_id);
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![map_k_param, map_v_param],
                        param_types: vec![k_ty],
                        ret: bool_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::RefMut);
            }

            if let Some(&def_id) = methods.get(&("Map", "len")) {
                map_methods_map.insert("len".to_string(), def_id);
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![],
                        param_types: vec![],
                        ret: i32_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Ref);
            }

            if let Some(&def_id) = methods.get(&("Map", "is_empty")) {
                map_methods_map.insert("is_empty".to_string(), def_id);
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![],
                        param_types: vec![],
                        ret: bool_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Ref);
            }

            self.impl_infos.push(ImplInfo {
                self_ty: map_self_ty,
                trait_def_id: None,
                methods: map_methods_map,
            });
        }

        // ── Set<T> ────────────────────────────────────────────────────
        {
            let set_t_param = stdlib.set_t_param;
            let set_t_ty = self.types.intern(Type::Param(set_t_param));
            let set_self_ty = self.types.intern(Type::Set(set_t_ty));

            self.generic_bounds
                .insert(set_t_param, vec![stdlib.eq_trait, stdlib.hash_trait]);

            if let Some(&def_id) = stdlib.functions.get("Set::new") {
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![set_t_param],
                        param_types: vec![],
                        ret: set_self_ty,
                        throws: false,
                    },
                );
            }

            let mut set_methods_map = HashMap::new();

            if let Some(&def_id) = methods.get(&("Set", "insert")) {
                set_methods_map.insert("insert".to_string(), def_id);
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![set_t_param],
                        param_types: vec![set_t_ty],
                        ret: bool_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::RefMut);
            }

            if let Some(&def_id) = methods.get(&("Set", "remove")) {
                set_methods_map.insert("remove".to_string(), def_id);
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![set_t_param],
                        param_types: vec![set_t_ty],
                        ret: bool_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::RefMut);
            }

            if let Some(&def_id) = methods.get(&("Set", "contains")) {
                set_methods_map.insert("contains".to_string(), def_id);
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![set_t_param],
                        param_types: vec![set_t_ty],
                        ret: bool_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Ref);
            }

            if let Some(&def_id) = methods.get(&("Set", "len")) {
                set_methods_map.insert("len".to_string(), def_id);
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![],
                        param_types: vec![],
                        ret: i32_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Ref);
            }

            if let Some(&def_id) = methods.get(&("Set", "is_empty")) {
                set_methods_map.insert("is_empty".to_string(), def_id);
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![],
                        param_types: vec![],
                        ret: bool_ty,
                        throws: false,
                    },
                );
                self.fn_self_params.insert(def_id, SelfParam::Ref);
            }

            self.impl_infos.push(ImplInfo {
                self_ty: set_self_ty,
                trait_def_id: None,
                methods: set_methods_map,
            });
        }

        // ── Builtin traits ────────────────────
        let eq_id = stdlib.eq_trait;
        let hash_id = stdlib.hash_trait;

        self.trait_infos.insert(
            eq_id,
            TraitInfo {
                generic_params: vec![],
                required_methods: HashMap::new(),
            },
        );
        self.trait_infos.insert(
            hash_id,
            TraitInfo {
                generic_params: vec![],
                required_methods: HashMap::new(),
            },
        );

        let eq_types = [
            i32_ty,
            i64_ty,
            self.types.f64_ty,
            bool_ty,
            self.types.char_ty,
            str_ty,
        ];
        for &ty in &eq_types {
            self.impl_infos.push(ImplInfo {
                self_ty: ty,
                trait_def_id: Some(eq_id),
                methods: HashMap::new(),
            });
        }
        let hash_types = [i32_ty, i64_ty, bool_ty, self.types.char_ty, str_ty];
        for &ty in &hash_types {
            self.impl_infos.push(ImplInfo {
                self_ty: ty,
                trait_def_id: Some(hash_id),
                methods: HashMap::new(),
            });
        }

        let ord_id = stdlib.ord_trait;
        self.trait_infos.insert(
            ord_id,
            TraitInfo {
                generic_params: vec![],
                required_methods: HashMap::new(),
            },
        );
        let ord_types = [
            i32_ty,
            i64_ty,
            self.types.f64_ty,
            self.types.char_ty,
            str_ty,
        ];
        for &ty in &ord_types {
            self.impl_infos.push(ImplInfo {
                self_ty: ty,
                trait_def_id: Some(ord_id),
                methods: HashMap::new(),
            });
        }

        let copy_types = [
            i32_ty,
            i64_ty,
            self.types.f64_ty,
            f32_ty,
            bool_ty,
            self.types.char_ty,
        ];
        for &ty in &copy_types {
            self.impl_infos.push(ImplInfo {
                self_ty: ty,
                trait_def_id: Some(stdlib.copy_trait),
                methods: HashMap::new(),
            });
        }

        // ── Default trait (with required method) ────────────────────────
        let default_id = stdlib.default_trait;
        let mut default_methods = HashMap::new();
        // The "default" method: () -> Self. Use a fresh TypeVar as placeholder for Self.
        let self_placeholder = self.types.fresh_type_var();
        default_methods.insert(
            "default".to_string(),
            (
                stdlib.default_method,
                FnSig {
                    generic_params: vec![],
                    param_types: vec![],
                    ret: self_placeholder,
                    throws: false,
                },
            ),
        );
        self.trait_infos.insert(
            default_id,
            TraitInfo {
                generic_params: vec![],
                required_methods: default_methods,
            },
        );

        let default_types: &[(TypeId, &str)] = &[
            (i32_ty, "i32::default"),
            (i64_ty, "i64::default"),
            (self.types.f32_ty, "f32::default"),
            (self.types.f64_ty, "f64::default"),
            (bool_ty, "bool::default"),
            (self.types.char_ty, "char::default"),
            (str_ty, "String::default"),
        ];
        for &(ty, fn_key) in default_types {
            if let Some(&def_id) = stdlib.functions.get(fn_key) {
                self.fn_sigs.insert(
                    def_id,
                    FnSig {
                        generic_params: vec![],
                        param_types: vec![],
                        ret: ty,
                        throws: false,
                    },
                );
                let mut methods = HashMap::new();
                methods.insert("default".to_string(), def_id);
                self.impl_infos.push(ImplInfo {
                    self_ty: ty,
                    trait_def_id: Some(default_id),
                    methods,
                });
            }
        }

        // Option<T> implements Default (defaults to None) regardless of T
        {
            let option_ty = *self.def_types.get(&stdlib.option_type).unwrap();
            let mut methods = HashMap::new();
            // Reuse the default_method DefId — we handle dispatch in the interpreter
            methods.insert("default".to_string(), stdlib.default_method);
            self.impl_infos.push(ImplInfo {
                self_ty: option_ty,
                trait_def_id: Some(default_id),
                methods,
            });
        }

        // ── Clone trait (marker — .clone() dispatched via special-case) ──
        let clone_id = stdlib.clone_trait;
        self.trait_infos.insert(
            clone_id,
            TraitInfo {
                generic_params: vec![],
                required_methods: HashMap::new(),
            },
        );
        let clone_types = [
            i32_ty,
            i64_ty,
            self.types.f32_ty,
            self.types.f64_ty,
            bool_ty,
            self.types.char_ty,
            str_ty,
        ];
        for &ty in &clone_types {
            self.impl_infos.push(ImplInfo {
                self_ty: ty,
                trait_def_id: Some(clone_id),
                methods: HashMap::new(),
            });
        }
        self.fn_self_params
            .insert(stdlib.clone_method, SelfParam::Ref);
    }

    fn collect_trait(&mut self, t: &TraitDef) {
        let trait_def_id = match self.find_def_id_for_name(&t.name.name, t.name.span) {
            Some(id) => id,
            None => return,
        };
        let generic_params = self.collect_generic_param_def_ids(&t.generic_params);
        self.current_generic_scope = generic_params.clone();
        self.collect_bounds_from_params(&t.generic_params);

        let mut required_methods = HashMap::new();
        for method in &t.methods {
            // Reuse collect_fn_sig to register the method's FnSig
            self.collect_fn_sig(&method.node);
            if let Some(def_id) =
                self.find_def_id_for_name(&method.node.name.name, method.node.name.span)
            {
                if let Some(sig) = self.fn_sigs.get(&def_id).cloned() {
                    required_methods.insert(method.node.name.name.clone(), (def_id, sig));
                }
            }
        }
        self.current_generic_scope.clear();

        self.trait_infos.insert(
            trait_def_id,
            TraitInfo {
                generic_params,
                required_methods,
            },
        );
    }

    fn collect_bounds_from_params(&mut self, params: &[Spanned<GenericParam>]) {
        for gp in params {
            // Find this GenericParam's DefId
            let param_def_id = self.collect_generic_param_def_ids(&[gp.clone()]);
            let param_def_id = match param_def_id.first() {
                Some(&id) => id,
                None => continue,
            };

            let mut trait_bounds = Vec::new();
            for bound in &gp.node.bounds {
                if let Some(&bound_def_id) = self.resolutions.get(&bound.id) {
                    if matches!(
                        self.definitions.get(&bound_def_id),
                        Some(Definition::Trait { .. })
                    ) {
                        trait_bounds.push(bound_def_id);
                    } else {
                        let name = self.def_name(bound_def_id);
                        self.error(bound.span, TypeDiagnosticKind::BoundIsNotATrait { name });
                    }
                }
            }
            if !trait_bounds.is_empty() {
                self.generic_bounds.insert(param_def_id, trait_bounds);
            }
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

    fn find_def_id_for_name(&self, name: &str, span: Span) -> Option<DefId> {
        for def in self.definitions.values() {
            match def {
                Definition::Fn {
                    def_id,
                    name: n,
                    span: s,
                } if n == name && *s == span => return Some(*def_id),
                Definition::Struct {
                    def_id,
                    name: n,
                    span: s,
                } if n == name && *s == span => return Some(*def_id),
                Definition::Enum {
                    def_id,
                    name: n,
                    span: s,
                } if n == name && *s == span => return Some(*def_id),
                Definition::Trait {
                    def_id,
                    name: n,
                    span: s,
                } if n == name && *s == span => return Some(*def_id),
                _ => {}
            }
        }
        None
    }

    fn collect_fn_sig(&mut self, f: &FnDef) {
        let def_id = match self.find_def_id_for_name(&f.name.name, f.name.span) {
            Some(id) => id,
            None => return,
        };

        let generic_params = self.collect_generic_param_def_ids(&f.generic_params);
        self.current_generic_scope = generic_params.clone();
        self.collect_bounds_from_params(&f.generic_params);

        let param_types: Vec<TypeId> = f
            .params
            .iter()
            .map(|p| {
                if let Some(ty) = &p.node.ty {
                    self.resolve_type_expr(ty)
                } else {
                    self.types.fresh_type_var()
                }
            })
            .collect();

        let ret = if let Some(ret_ty) = &f.return_ty {
            let ty_id = self.resolve_type_expr(ret_ty);
            if self.type_contains_ref(ty_id) {
                self.error(ret_ty.span, TypeDiagnosticKind::BorrowInReturnType);
            }
            ty_id
        } else {
            self.types.fresh_type_var()
        };
        self.current_generic_scope.clear();

        let fn_ty = self.types.intern(Type::Function {
            params: param_types.clone(),
            ret,
        });
        self.def_types.insert(def_id, fn_ty);

        self.fn_sigs.insert(
            def_id,
            FnSig {
                generic_params,
                param_types,
                ret,
                throws: f.effects.throws.is_some(),
            },
        );

        // Forbid throws + Result return — two error channels is a contradiction
        if f.effects.throws.is_some() {
            let resolved_ret = self.subst.resolve(&self.types, ret);
            if let Type::Enum {
                def_id: ret_def, ..
            } = self.types.get(resolved_ret)
            {
                if *ret_def == self.stdlib.result_type {
                    self.error(f.name.span, TypeDiagnosticKind::ThrowsOnResultFunction);
                }
            }
        }

        if let Some(sp) = &f.self_param {
            self.fn_self_params.insert(def_id, sp.node);
        }
    }

    fn collect_struct(&mut self, s: &StructDef) {
        let def_id = match self.find_def_id_for_name(&s.name.name, s.name.span) {
            Some(id) => id,
            None => return,
        };

        let generic_params = self.collect_generic_param_def_ids(&s.generic_params);
        self.current_generic_scope = generic_params.clone();

        let fields = match &s.fields {
            StructFields::Named(field_defs) => {
                let fs: Vec<FieldEntry> = field_defs
                    .iter()
                    .map(|f| {
                        let ty_id = self.resolve_type_expr(&f.ty);
                        if self.type_contains_ref(ty_id) {
                            self.error(f.ty.span, TypeDiagnosticKind::BorrowInFieldType);
                        }
                        FieldEntry {
                            name: f.name.name.clone(),
                            ty: ty_id,
                            is_public: f.is_public,
                        }
                    })
                    .collect();
                StructFieldInfo::Named(fs)
            }
            StructFields::Positional(types) => {
                let ts: Vec<(TypeId, bool)> = types
                    .iter()
                    .map(|(is_pub, t)| {
                        let ty_id = self.resolve_type_expr(t);
                        if self.type_contains_ref(ty_id) {
                            self.error(t.span, TypeDiagnosticKind::BorrowInFieldType);
                        }
                        (ty_id, *is_pub)
                    })
                    .collect();
                StructFieldInfo::Positional(ts)
            }
            StructFields::Unit => StructFieldInfo::Unit,
        };
        self.current_generic_scope.clear();

        let type_args: Vec<TypeId> = generic_params
            .iter()
            .map(|&def_id| self.types.intern(Type::Param(def_id)))
            .collect();
        let struct_ty = self.types.intern(Type::Struct { def_id, type_args });
        self.def_types.insert(def_id, struct_ty);

        self.struct_infos.insert(
            def_id,
            StructInfo {
                generic_params,
                fields,
            },
        );

        let mut derive_set = HashSet::new();
        for attr in &s.attributes {
            if attr.node.name == "derive" {
                for arg in &attr.node.args {
                    derive_set.insert(arg.clone());
                }
            }
        }
        self.derive_attrs.insert(def_id, derive_set);
    }

    fn collect_enum(&mut self, e: &EnumDef) {
        let def_id = match self.find_def_id_for_name(&e.name.name, e.name.span) {
            Some(id) => id,
            None => return,
        };

        let generic_params = self.collect_generic_param_def_ids(&e.generic_params);
        self.current_generic_scope = generic_params.clone();

        let mut variants = HashMap::new();
        if let Some(variant_map) = self.enum_variants.get(&def_id) {
            for ast_variant in &e.variants {
                if let Some(&variant_def_id) = variant_map.get(&ast_variant.node.name.name) {
                    let fields = match &ast_variant.node.fields {
                        StructFields::Named(field_defs) => {
                            let fs: Vec<FieldEntry> = field_defs
                                .iter()
                                .map(|f| FieldEntry {
                                    name: f.name.name.clone(),
                                    ty: self.resolve_type_expr(&f.ty),
                                    is_public: true, // enum variant fields always public
                                })
                                .collect();
                            StructFieldInfo::Named(fs)
                        }
                        StructFields::Positional(types) => {
                            let ts: Vec<(TypeId, bool)> = types
                                .iter()
                                .map(|(_, t)| (self.resolve_type_expr(t), true))
                                .collect();
                            StructFieldInfo::Positional(ts)
                        }
                        StructFields::Unit => StructFieldInfo::Unit,
                    };
                    variants.insert(
                        variant_def_id,
                        VariantInfo {
                            name: ast_variant.node.name.name.clone(),
                            fields,
                        },
                    );
                }
            }
        }

        self.current_generic_scope.clear();

        let type_args: Vec<TypeId> = generic_params
            .iter()
            .map(|&def_id| self.types.intern(Type::Param(def_id)))
            .collect();
        let enum_ty = self.types.intern(Type::Enum { def_id, type_args });
        self.def_types.insert(def_id, enum_ty);

        self.enum_infos.insert(
            def_id,
            EnumInfo {
                generic_params,
                variants,
            },
        );

        let mut derive_set = HashSet::new();
        for attr in &e.attributes {
            if attr.node.name == "derive" {
                for arg in &attr.node.args {
                    derive_set.insert(arg.clone());
                }
            }
        }
        self.derive_attrs.insert(def_id, derive_set);
    }

    fn collect_impl(&mut self, i: &ImplBlock) {
        let impl_generics = self.collect_generic_param_def_ids(&i.generic_params);
        self.current_generic_scope = impl_generics;
        let self_ty = self.resolve_type_expr(&i.self_ty);
        self.current_generic_scope.clear();
        self.collect_bounds_from_params(&i.generic_params);

        let mut methods = HashMap::new();
        let prev_self = self.current_self_ty.replace(self_ty);
        for method in &i.methods {
            if let Some(method_def_id) =
                self.find_def_id_for_name(&method.node.name.name, method.node.name.span)
            {
                self.collect_fn_sig(&method.node);
                methods.insert(method.node.name.name.clone(), method_def_id);
            }
        }
        self.current_self_ty = prev_self;

        let trait_def_id = if let Some(trait_ty_expr) = &i.trait_ty {
            if let Some(&t_def_id) = self.resolutions.get(&trait_ty_expr.id) {
                if let Some(trait_info) = self.trait_infos.get(&t_def_id).cloned() {
                    self.validate_trait_impl(&trait_info, t_def_id, &methods, i);
                    self.check_coherence(t_def_id, self_ty, i.self_ty.span);
                    // Orphan rule: at least one of (trait, type) must be user-defined
                    let trait_is_builtin = t_def_id == self.stdlib.eq_trait
                        || t_def_id == self.stdlib.hash_trait
                        || t_def_id == self.stdlib.ord_trait
                        || t_def_id == self.stdlib.default_trait
                        || t_def_id == self.stdlib.clone_trait;
                    if trait_is_builtin && self.is_builtin_type(self_ty) {
                        self.error(
                            i.self_ty.span,
                            TypeDiagnosticKind::OrphanImpl {
                                trait_name: self.def_name(t_def_id),
                                ty: self.display_type(self_ty),
                            },
                        );
                    }
                    Some(t_def_id)
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            None
        };

        self.impl_infos.push(ImplInfo {
            self_ty,
            trait_def_id,
            methods,
        });
    }

    fn validate_trait_impl(
        &mut self,
        trait_info: &TraitInfo,
        trait_def_id: DefId,
        impl_methods: &HashMap<String, DefId>,
        i: &ImplBlock,
    ) {
        let trait_name = self.def_name(trait_def_id);

        for (method_name, (_trait_method_def_id, required_sig)) in &trait_info.required_methods {
            match impl_methods.get(method_name) {
                None => {
                    self.error(
                        i.self_ty.span,
                        TypeDiagnosticKind::MissingTraitMethod {
                            trait_name: trait_name.clone(),
                            method_name: method_name.clone(),
                        },
                    );
                }
                Some(&impl_def_id) => {
                    if let Some(impl_sig) = self.fn_sigs.get(&impl_def_id).cloned() {
                        if impl_sig.param_types.len() != required_sig.param_types.len() {
                            self.error(
                                i.self_ty.span,
                                TypeDiagnosticKind::TraitMethodMismatch {
                                    trait_name: trait_name.clone(),
                                    method: method_name.clone(),
                                    detail: format!(
                                        "expected {} params, found {}",
                                        required_sig.param_types.len(),
                                        impl_sig.param_types.len()
                                    ),
                                },
                            );
                        }
                        if impl_sig.throws != required_sig.throws {
                            self.error(
                                i.self_ty.span,
                                TypeDiagnosticKind::TraitMethodMismatch {
                                    trait_name: trait_name.clone(),
                                    method: method_name.clone(),
                                    detail: format!(
                                        "effects mismatch: trait method {} throws",
                                        if required_sig.throws {
                                            "declares"
                                        } else {
                                            "does not declare"
                                        }
                                    ),
                                },
                            );
                        }
                    }
                }
            }
        }
    }

    fn check_coherence(&mut self, trait_def_id: DefId, self_ty: TypeId, span: Span) {
        for info in &self.impl_infos.clone() {
            if info.trait_def_id == Some(trait_def_id) && self.types_match(self_ty, info.self_ty) {
                let trait_name = self.def_name(trait_def_id);
                let ty_name = self.display_type(self_ty);
                self.error(
                    span,
                    TypeDiagnosticKind::DuplicateTraitImpl {
                        trait_name,
                        ty: ty_name,
                    },
                );
                return;
            }
        }
    }

    /// Called after `collect_signatures` so that `struct_infos` and `def_types`
    /// are populated.
    fn register_derived_defaults(&mut self) {
        let entries: Vec<(DefId, DefId)> = self
            .derived_default_fns
            .iter()
            .map(|(&s, &f)| (s, f))
            .collect();
        for (struct_def_id, fn_def_id) in entries {
            let Some(&struct_ty) = self.def_types.get(&struct_def_id) else {
                continue;
            };
            // Only register if the struct can actually derive Default
            // (all fields implement Default). Otherwise leave it for
            // validate_derive_attrs to report the error.
            let mut checking = HashSet::new();
            if !self.can_derive(struct_ty, self.stdlib.default_trait, &mut checking) {
                continue;
            }
            let generic_params = self
                .struct_infos
                .get(&struct_def_id)
                .map(|info| info.generic_params.clone())
                .unwrap_or_default();
            self.fn_sigs.insert(
                fn_def_id,
                FnSig {
                    generic_params: generic_params.clone(),
                    param_types: vec![],
                    ret: struct_ty,
                    throws: false,
                },
            );
            let mut methods = HashMap::new();
            methods.insert("default".to_string(), fn_def_id);
            self.impl_infos.push(ImplInfo {
                self_ty: struct_ty,
                trait_def_id: Some(self.stdlib.default_trait),
                methods,
            });
        }
    }

    /// Called after `collect_signatures` so that `struct_infos` and `def_types`
    /// are populated.
    fn register_derived_copies(&mut self) {
        for item in &self.module.items {
            // TODO: find_def_id_for_name is O(n) per call - could be optimized
            let (name, span, attrs) = match &item.node {
                Item::Struct(s) => (&s.name.name, s.name.span, &s.attributes),
                Item::Enum(e) => (&e.name.name, e.name.span, &e.attributes),
                _ => continue,
            };
            let has_copy = attrs.iter().any(|attr| {
                attr.node.name == "derive" && attr.node.args.iter().any(|a| a == "Copy")
            });
            if !has_copy {
                continue;
            }
            let Some(def_id) = self.find_def_id_for_name(name, span) else {
                continue;
            };
            let Some(&ty) = self.def_types.get(&def_id) else {
                continue;
            };
            let mut checking = HashSet::new();
            if !self.can_derive(ty, self.stdlib.copy_trait, &mut checking) {
                continue; // validate_derive_attrs will report the error
            }
            self.impl_infos.push(ImplInfo {
                self_ty: ty,
                trait_def_id: Some(self.stdlib.copy_trait),
                methods: HashMap::new(),
            });
        }
    }

    fn validate_derive_attrs(&mut self) {
        let valid_names: HashSet<&str> = ["Clone", "Eq", "Hash", "Ord", "Default", "Copy"]
            .iter()
            .copied()
            .collect();
        for item in &self.module.items {
            let (attrs, item_name, item_span) = match &item.node {
                Item::Struct(s) => (&s.attributes, &s.name.name, s.name.span),
                Item::Enum(e) => (&e.attributes, &e.name.name, e.name.span),
                _ => continue,
            };
            for attr in attrs {
                if attr.node.name == "derive" {
                    for arg in &attr.node.args {
                        if !valid_names.contains(arg.as_str()) {
                            self.error(
                                attr.span,
                                TypeDiagnosticKind::UnknownDeriveTrait { name: arg.clone() },
                            );
                            continue;
                        }
                        let trait_id = match arg.as_str() {
                            "Clone" => self.stdlib.clone_trait,
                            "Eq" => self.stdlib.eq_trait,
                            "Hash" => self.stdlib.hash_trait,
                            "Ord" => self.stdlib.ord_trait,
                            "Default" => self.stdlib.default_trait,
                            _ => continue,
                        };
                        if let Some(def_id) = self.find_def_id_for_name(item_name, item_span) {
                            if let Some(&ty) = self.def_types.get(&def_id) {
                                if !self.type_implements_trait(ty, trait_id) {
                                    let reason = self.derive_failure_reason(ty, trait_id);
                                    self.error(
                                        attr.span,
                                        TypeDiagnosticKind::BoundNotSatisfied {
                                            ty: item_name.clone(),
                                            trait_name: arg.clone(),
                                            reason,
                                        },
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    fn check_bounds(&mut self, map: &HashMap<DefId, TypeId>, span: Span) {
        for (&param_def_id, concrete_ty) in map {
            if let Some(bound_traits) = self.generic_bounds.get(&param_def_id).cloned() {
                let mut resolved = self.resolve_ty(*concrete_ty);
                // Force defaults for IntVar/FloatVar so bound checking sees concrete types
                match self.types.get(resolved) {
                    Type::IntVar(_) => {
                        self.unify(resolved, self.types.i32_ty, span);
                        resolved = self.resolve_ty(*concrete_ty);
                    }
                    Type::FloatVar(_) => {
                        self.unify(resolved, self.types.f64_ty, span);
                        resolved = self.resolve_ty(*concrete_ty);
                    }
                    _ => {}
                }
                if matches!(self.types.get(resolved), Type::TypeVar(_) | Type::Error) {
                    continue;
                }
                for trait_id in &bound_traits {
                    if !self.type_implements_trait(resolved, *trait_id) {
                        let reason = self.derive_failure_reason(resolved, *trait_id);
                        self.error(
                            span,
                            TypeDiagnosticKind::BoundNotSatisfied {
                                ty: self.display_type(resolved),
                                trait_name: self.def_name(*trait_id),
                                reason,
                            },
                        );
                    }
                }
            }
        }
    }

    fn is_primitive_or_unresolved(&self, ty: TypeId) -> bool {
        matches!(
            self.types.get(ty),
            Type::I32
                | Type::I64
                | Type::F32
                | Type::F64
                | Type::Bool
                | Type::Char
                | Type::Str
                | Type::Unit
                | Type::Never
                | Type::IntVar(_)
                | Type::FloatVar(_)
                | Type::TypeVar(_)
                | Type::Error
        )
    }

    fn type_implements_trait(&self, ty: TypeId, trait_def_id: DefId) -> bool {
        // Bound-forwarding: generic param with the same bound satisfies it
        if let Type::Param(param_id) = self.types.get(ty) {
            if let Some(bounds) = self.generic_bounds.get(param_id) {
                if bounds.contains(&trait_def_id) {
                    return true;
                }
            }
        }
        // Explicit impl check
        if self.impl_infos.iter().any(|info| {
            info.trait_def_id == Some(trait_def_id) && self.types_match(ty, info.self_ty)
        }) {
            return true;
        }
        if trait_def_id == self.stdlib.copy_trait {
            return false;
        }
        // Recursive derive check for structs/enums/collections
        let mut checking = HashSet::new();
        self.can_derive(ty, trait_def_id, &mut checking)
    }

    // ── Derive system ──────────────────────────────────────────────────────

    fn is_derivable_trait(&self, trait_id: DefId) -> bool {
        trait_id == self.stdlib.eq_trait
            || trait_id == self.stdlib.hash_trait
            || trait_id == self.stdlib.ord_trait
            || trait_id == self.stdlib.default_trait
            || trait_id == self.stdlib.clone_trait
            || trait_id == self.stdlib.copy_trait
    }

    fn can_derive(
        &self,
        ty: TypeId,
        trait_id: DefId,
        checking: &mut HashSet<(DefId, DefId)>,
    ) -> bool {
        if !self.is_derivable_trait(trait_id) {
            return false;
        }
        let resolved = self.resolve_ty(ty);
        // Check explicit impls first (catches primitives with auto-impls)
        if self.impl_infos.iter().any(|info| {
            info.trait_def_id == Some(trait_id) && self.types_match(resolved, info.self_ty)
        }) {
            return true;
        }
        match self.types.get(resolved).clone() {
            Type::Struct { def_id, type_args } => {
                self.can_derive_nominal(def_id, &type_args, trait_id, checking)
            }
            Type::Enum { def_id, type_args } => {
                // Enums cannot derive Default (no way to pick a variant)
                if trait_id == self.stdlib.default_trait {
                    return false;
                }
                self.can_derive_nominal(def_id, &type_args, trait_id, checking)
            }
            Type::Vec(elem) => self.can_derive(elem, trait_id, checking),
            Type::Map { key, val } => {
                self.can_derive(key, trait_id, checking) && self.can_derive(val, trait_id, checking)
            }
            Type::Set(elem) => self.can_derive(elem, trait_id, checking),
            Type::Tuple(elems) => elems
                .iter()
                .all(|e| self.can_derive(*e, trait_id, checking)),
            Type::Function { .. } => false, // closures are not cloneable/equatable
            // IntVar/FloatVar not yet defaulted — treat as their defaults (i32/f64)
            Type::IntVar(_) => self.can_derive(self.types.i32_ty, trait_id, checking),
            Type::FloatVar(_) => self.can_derive(self.types.f64_ty, trait_id, checking),
            _ => false,
        }
    }

    fn can_derive_nominal(
        &self,
        def_id: DefId,
        type_args: &[TypeId],
        trait_id: DefId,
        checking: &mut HashSet<(DefId, DefId)>,
    ) -> bool {
        // Permission: L0 always auto-derives, L1+ needs explicit #[derive]
        if !self.derive_permitted(def_id, trait_id) {
            return false;
        }
        // Cycle guard (protects against infinite recursion on hypothetical recursive types)
        if !checking.insert((def_id, trait_id)) {
            return true;
        }

        let result = if let Some(info) = self.struct_infos.get(&def_id).cloned() {
            let subst: HashMap<DefId, TypeId> = info
                .generic_params
                .iter()
                .zip(type_args.iter())
                .map(|(&p, &a)| (p, a))
                .collect();
            self.fields_implement(&info.fields, trait_id, &subst, checking)
        } else if let Some(info) = self.enum_infos.get(&def_id).cloned() {
            let subst: HashMap<DefId, TypeId> = info
                .generic_params
                .iter()
                .zip(type_args.iter())
                .map(|(&p, &a)| (p, a))
                .collect();
            // All variants must satisfy the trait
            info.variants
                .values()
                .all(|v| self.fields_implement(&v.fields, trait_id, &subst, checking))
        } else {
            false
        };

        checking.remove(&(def_id, trait_id));
        result
    }

    fn derive_permitted(&self, def_id: DefId, trait_id: DefId) -> bool {
        let level = self.item_level(def_id);
        match level {
            Level::L0 => true,
            Level::L1 | Level::L2 => {
                // L1+: need explicit #[derive(TraitName)]
                let trait_name = self.def_name(trait_id);
                self.derive_attrs
                    .get(&def_id)
                    .is_some_and(|attrs| attrs.contains(&trait_name))
            }
        }
    }

    fn fields_implement(
        &self,
        fields: &StructFieldInfo,
        trait_id: DefId,
        subst: &HashMap<DefId, TypeId>,
        checking: &mut HashSet<(DefId, DefId)>,
    ) -> bool {
        match fields {
            StructFieldInfo::Named(fs) => fs
                .iter()
                .all(|f| self.field_type_implements(f.ty, trait_id, subst, checking)),
            StructFieldInfo::Positional(ts) => ts
                .iter()
                .all(|&(ty, _)| self.field_type_implements(ty, trait_id, subst, checking)),
            StructFieldInfo::Unit => true,
        }
    }

    fn derive_failure_reason(&self, ty: TypeId, trait_id: DefId) -> Option<String> {
        if !self.is_derivable_trait(trait_id) {
            return None;
        }
        let resolved = self.resolve_ty(ty);
        let trait_name = self.def_name(trait_id);
        match self.types.get(resolved).clone() {
            Type::Struct { def_id, type_args } => {
                // Check if L1+ and missing #[derive]
                let level = self.item_level(def_id);
                if matches!(level, Level::L1 | Level::L2) {
                    if !self
                        .derive_attrs
                        .get(&def_id)
                        .is_some_and(|attrs| attrs.contains(&trait_name))
                    {
                        let type_name = self.def_name(def_id);
                        return Some(format!(
                            "add `#[derive({})]` to `{}`",
                            trait_name, type_name
                        ));
                    }
                }
                if let Some(info) = self.struct_infos.get(&def_id).cloned() {
                    let subst: HashMap<DefId, TypeId> = info
                        .generic_params
                        .iter()
                        .zip(type_args.iter())
                        .map(|(&p, &a)| (p, a))
                        .collect();
                    self.find_blocking_field(&info.fields, trait_id, &subst)
                } else {
                    None
                }
            }
            Type::Enum { def_id, type_args } => {
                if trait_id == self.stdlib.default_trait {
                    return Some("enums cannot derive `Default`".to_string());
                }
                let level = self.item_level(def_id);
                if matches!(level, Level::L1 | Level::L2) {
                    if !self
                        .derive_attrs
                        .get(&def_id)
                        .is_some_and(|attrs| attrs.contains(&trait_name))
                    {
                        let type_name = self.def_name(def_id);
                        return Some(format!(
                            "add `#[derive({})]` to `{}`",
                            trait_name, type_name
                        ));
                    }
                }
                if let Some(info) = self.enum_infos.get(&def_id).cloned() {
                    let subst: HashMap<DefId, TypeId> = info
                        .generic_params
                        .iter()
                        .zip(type_args.iter())
                        .map(|(&p, &a)| (p, a))
                        .collect();
                    for variant in info.variants.values() {
                        if let Some(reason) =
                            self.find_blocking_field(&variant.fields, trait_id, &subst)
                        {
                            return Some(reason);
                        }
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn find_blocking_field(
        &self,
        fields: &StructFieldInfo,
        trait_id: DefId,
        subst: &HashMap<DefId, TypeId>,
    ) -> Option<String> {
        let trait_name = self.def_name(trait_id);
        let mut checking = HashSet::new();
        match fields {
            StructFieldInfo::Named(fs) => {
                for f in fs {
                    if !self.field_type_implements(f.ty, trait_id, subst, &mut checking) {
                        let field_ty = self.resolve_ty(f.ty);
                        let display = if let Type::Param(p) = self.types.get(field_ty) {
                            if let Some(&concrete) = subst.get(p) {
                                self.display_type(concrete)
                            } else {
                                self.display_type(field_ty)
                            }
                        } else {
                            self.display_type(field_ty)
                        };
                        return Some(format!(
                            "field `{}` has type `{}` which does not implement `{}`",
                            f.name, display, trait_name
                        ));
                    }
                }
            }
            StructFieldInfo::Positional(ts) => {
                for (i, &(ty, _)) in ts.iter().enumerate() {
                    if !self.field_type_implements(ty, trait_id, subst, &mut checking) {
                        let field_ty = self.resolve_ty(ty);
                        let display = if let Type::Param(p) = self.types.get(field_ty) {
                            if let Some(&concrete) = subst.get(p) {
                                self.display_type(concrete)
                            } else {
                                self.display_type(field_ty)
                            }
                        } else {
                            self.display_type(field_ty)
                        };
                        return Some(format!(
                            "field {} has type `{}` which does not implement `{}`",
                            i, display, trait_name
                        ));
                    }
                }
            }
            StructFieldInfo::Unit => {}
        }
        None
    }

    fn field_type_implements(
        &self,
        ty: TypeId,
        trait_id: DefId,
        subst: &HashMap<DefId, TypeId>,
        checking: &mut HashSet<(DefId, DefId)>,
    ) -> bool {
        let resolved = self.resolve_ty(ty);
        if let Type::Param(p) = self.types.get(resolved) {
            if let Some(&concrete) = subst.get(p) {
                return self.can_derive(concrete, trait_id, checking);
            }
            // Param not in subst — check generic bounds
            if let Some(bounds) = self.generic_bounds.get(p) {
                return bounds.contains(&trait_id);
            }
            return false;
        }
        if self.impl_infos.iter().any(|info| {
            info.trait_def_id == Some(trait_id) && self.types_match(resolved, info.self_ty)
        }) {
            return true;
        }
        self.can_derive(resolved, trait_id, checking)
    }

    fn collect_generic_param_def_ids(&self, params: &[Spanned<GenericParam>]) -> Vec<DefId> {
        params
            .iter()
            .filter_map(|gp| {
                for def in self.definitions.values() {
                    if let Definition::GenericParam { def_id, name, span } = def {
                        if name == &gp.node.name.name && *span == gp.node.name.span {
                            return Some(*def_id);
                        }
                    }
                }
                None
            })
            .collect()
    }

    // ── Pass 2: Check bodies ────────────────────────────────────────────

    fn check_bodies(&mut self) {
        for item in &self.module.items {
            match &item.node {
                Item::Fn(f) => {
                    if let Some(def_id) = self.find_def_id_for_name(&f.name.name, f.name.span) {
                        self.check_fn_body(f, def_id);
                    }
                }
                Item::Impl(i) => {
                    let self_ty = self.resolve_type_expr(&i.self_ty);
                    for method in &i.methods {
                        if let Some(method_def_id) =
                            self.find_def_id_for_name(&method.node.name.name, method.node.name.span)
                        {
                            let prev = self.current_self_ty.replace(self_ty);
                            self.check_fn_body(&method.node, method_def_id);
                            self.current_self_ty = prev;
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn check_fn_body(&mut self, f: &FnDef, def_id: DefId) {
        let sig = match self.fn_sigs.get(&def_id) {
            Some(s) => s.clone(),
            None => return,
        };

        let prev_return = self.current_return_ty.replace(sig.ret);
        let prev_throws = self.current_throws;
        self.current_throws = sig.throws;
        let prev_module = self.current_module_id;
        self.current_module_id = self.item_module.get(&def_id).copied();

        for (param, &param_ty) in f.params.iter().zip(sig.param_types.iter()) {
            self.bind_pattern(&param.node.pattern, param_ty);
        }

        if let Some(self_param) = &f.self_param {
            if let Some(self_ty) = self.current_self_ty {
                let self_def_id = self
                    .resolutions
                    .get(&self_param.id)
                    .copied()
                    .unwrap_or(DefId(u32::MAX));
                let param_ty = match self_param.node {
                    SelfParam::Owned => self_ty,
                    SelfParam::Ref => self.types.intern(Type::Ref(self_ty)),
                    SelfParam::RefMut => self.types.intern(Type::RefMut(self_ty)),
                };
                self.def_types.insert(self_def_id, param_ty);
                // Also key fn_self_params by the self-param's own DefId so that
                // immutable_binding_name can look up mutability from Definition::SelfParam.
                self.fn_self_params.insert(self_def_id, self_param.node);
            }
        }

        if let Some(body) = &f.body {
            let body_ty = self.infer_expr(body);
            // Body's type should unify with return type
            self.unify(sig.ret, body_ty, body.span);
        }

        self.current_return_ty = prev_return;
        self.current_throws = prev_throws;
        self.current_module_id = prev_module;
    }

    // ── Expression inference ────────────────────────────────────────────

    fn infer_expr(&mut self, expr: &Spanned<Expr>) -> TypeId {
        let ty = match &expr.node {
            Expr::Literal(lit) => self.infer_literal(lit),
            Expr::Path(path) => self.infer_path(path, expr.id, expr.span),
            Expr::Binary { left, op, right } => self.infer_binary(left, &op.node, right, expr.span),
            Expr::Unary { op, operand } => self.infer_unary(&op.node, operand, expr.span),
            Expr::Call { callee, args } => self.infer_call(callee, args, expr.span),
            Expr::MethodCall {
                receiver,
                method,
                args,
                ..
            } => self.infer_method_call(receiver, method, args, expr.id, expr.span),
            Expr::Field { object, field } => self.infer_field(object, field, expr.span),
            Expr::StructLiteral { path, fields, .. } => {
                self.infer_struct_literal(path, fields, expr.span)
            }
            Expr::Tuple(elems) => {
                let tys: Vec<TypeId> = elems.iter().map(|e| self.infer_expr(e)).collect();
                if tys.is_empty() {
                    self.types.unit_ty
                } else {
                    self.types.intern(Type::Tuple(tys))
                }
            }
            Expr::Block(block) => self.infer_block(block, expr.span),
            Expr::If {
                condition,
                then_branch,
                else_branch,
            } => self.infer_if(condition, then_branch, else_branch.as_deref(), expr.span),
            Expr::Match { scrutinee, arms } => self.infer_match(scrutinee, arms, expr.span),
            Expr::Loop { body } => {
                let break_ty = self.types.fresh_type_var();
                self.loop_break_tys.push(break_ty);
                self.infer_expr(body);
                self.loop_break_tys.pop();
                break_ty
            }
            Expr::While { condition, body } => {
                let cond_ty = self.infer_expr(condition);
                self.unify(self.types.bool_ty, cond_ty, condition.span);
                let break_ty = self.types.fresh_type_var();
                self.loop_break_tys.push(break_ty);
                self.infer_expr(body);
                self.loop_break_tys.pop();
                self.types.unit_ty
            }
            Expr::For {
                pattern,
                iterable,
                body,
            } => {
                let iter_ty = self.infer_expr(iterable);
                let iter_resolved = self.resolve_ty(iter_ty);
                let elem_ty = match self.types.get(iter_resolved).clone() {
                    Type::Vec(inner) => inner,
                    Type::Set(inner) => inner,
                    Type::Map { key, .. } => key,
                    Type::Range => self.types.i32_ty,
                    _ => self.types.fresh_type_var(),
                };
                self.bind_pattern(pattern, elem_ty);
                let break_ty = self.types.fresh_type_var();
                self.loop_break_tys.push(break_ty);
                self.infer_expr(body);
                self.loop_break_tys.pop();
                self.types.unit_ty
            }
            Expr::Return(value) => {
                let ret_ty = if let Some(val) = value {
                    self.infer_expr(val)
                } else {
                    self.types.unit_ty
                };
                if let Some(expected) = self.current_return_ty {
                    self.unify(expected, ret_ty, expr.span);
                }
                self.types.never_ty
            }
            Expr::Break(value) => {
                let val_ty = if let Some(val) = value {
                    self.infer_expr(val)
                } else {
                    self.types.unit_ty
                };
                if let Some(&break_ty) = self.loop_break_tys.last() {
                    self.unify(break_ty, val_ty, expr.span);
                }
                self.types.never_ty
            }
            Expr::Continue => self.types.never_ty,
            Expr::Raise(inner) => {
                self.infer_expr(inner);
                // Forbid raise in a function returning Result<T, E> (unless inside try)
                if self.in_try_depth == 0 {
                    if let Some(ret_ty) = self.current_return_ty {
                        let resolved = self.subst.resolve(&self.types, ret_ty);
                        if let Type::Enum { def_id, .. } = self.types.get(resolved) {
                            if *def_id == self.stdlib.result_type {
                                self.error(expr.span, TypeDiagnosticKind::RaiseInResultFunction);
                            }
                        }
                    }
                }
                self.types.never_ty
            }
            Expr::Closure {
                params,
                return_ty,
                body,
            } => self.infer_closure(params, return_ty.as_deref(), body, expr.span),
            Expr::Interpolation(parts) => {
                for part in parts {
                    self.infer_expr(part);
                }
                self.types.str_ty
            }
            Expr::Range { start, end } => {
                let start_ty = self.infer_expr(start);
                self.unify(self.types.i32_ty, start_ty, start.span);
                let end_ty = self.infer_expr(end);
                self.unify(self.types.i32_ty, end_ty, end.span);
                self.types.range_ty
            }
            Expr::Cast { expr: inner, ty } => {
                let source_ty = self.infer_expr(inner);
                let target_ty = self.resolve_type_expr(ty);
                let source_resolved = self.resolve_ty(source_ty);
                let target_resolved = self.resolve_ty(target_ty);
                let src = self.types.get(source_resolved).clone();
                let tgt = self.types.get(target_resolved).clone();

                // Guard: poison/bottom types pass through
                if matches!(src, Type::Error) || matches!(tgt, Type::Error) {
                    return target_ty;
                }
                if matches!(src, Type::Never) {
                    return target_ty;
                }

                // Check widening-only numeric casts
                let valid = matches!(
                    (&src, &tgt),
                    (Type::I32, Type::I32)
                        | (Type::I64, Type::I64)
                        | (Type::F32, Type::F32)
                        | (Type::F64, Type::F64)
                        | (Type::I32, Type::I64)
                        | (Type::I32, Type::F32)
                        | (Type::I32, Type::F64)
                        | (Type::I64, Type::F32)
                        | (Type::I64, Type::F64)
                        | (Type::F32, Type::F64)
                        | (Type::IntVar(_), Type::I32)
                        | (Type::IntVar(_), Type::I64)
                        | (Type::IntVar(_), Type::F32)
                        | (Type::IntVar(_), Type::F64)
                        | (Type::FloatVar(_), Type::F32)
                        | (Type::FloatVar(_), Type::F64)
                );

                if !valid {
                    self.error(
                        expr.span,
                        TypeDiagnosticKind::InvalidCast {
                            from: self.display_type(source_resolved),
                            to: self.display_type(target_resolved),
                        },
                    );
                }
                target_ty
            }
            Expr::Index { object, index } => {
                let obj_ty = self.infer_expr(object);
                let idx_ty = self.infer_expr(index);
                let obj_resolved = self.resolve_ty(obj_ty);
                match self.types.get(obj_resolved).clone() {
                    Type::Vec(inner) => {
                        self.unify(idx_ty, self.types.i32_ty, index.span);
                        inner
                    }
                    Type::Map { key, val } => {
                        self.unify(idx_ty, key, index.span);
                        val
                    }
                    Type::Str => {
                        self.unify(idx_ty, self.types.i32_ty, index.span);
                        self.types.char_ty
                    }
                    _ => self.types.fresh_type_var(),
                }
            }
            Expr::Propagate(inner) => {
                let operand_ty = self.infer_expr(inner);
                let t_var = self.types.fresh_type_var();
                let e_var = self.types.fresh_type_var();
                let expected_result = self.types.intern(Type::Enum {
                    def_id: self.stdlib.result_type,
                    type_args: vec![t_var, e_var],
                });
                self.unify(operand_ty, expected_result, expr.span);

                if self.current_throws {
                    self.error(expr.span, TypeDiagnosticKind::PropagateInNonResultFunction);
                } else if let Some(ret_ty) = self.current_return_ty {
                    let resolved = self.subst.resolve(&self.types, ret_ty);
                    match self.types.get(resolved) {
                        Type::Enum { def_id, .. } if *def_id == self.stdlib.result_type => {}
                        Type::TypeVar(_) | Type::IntVar(_) | Type::FloatVar(_) => {}
                        _ => {
                            self.error(expr.span, TypeDiagnosticKind::PropagateInNonResultFunction);
                        }
                    }
                }

                t_var
            }
            Expr::Try(inner) => {
                self.in_try_depth += 1;
                let body_ty = self.infer_expr(inner);
                self.in_try_depth -= 1;
                let e_var = self.types.fresh_type_var();
                self.types.intern(Type::Enum {
                    def_id: self.stdlib.result_type,
                    type_args: vec![body_ty, e_var],
                })
            }
            Expr::Await(inner) | Expr::AwaitBlocking(inner) => {
                // MVP: just infer inner expression, effects deferred
                self.infer_expr(inner)
            }
            Expr::Error => self.types.error_ty,
        };
        self.record(expr.id, ty);
        ty
    }

    fn infer_path(&mut self, _path: &[Ident], node_id: NodeId, _span: Span) -> TypeId {
        let def_id = match self.resolutions.get(&node_id) {
            Some(&id) => id,
            None => return self.types.error_ty,
        };

        if let Some(def) = self.definitions.get(&def_id) {
            if let Definition::Variant { parent_def_id, .. } = def {
                if let Some(&enum_ty) = self.def_types.get(parent_def_id) {
                    let enum_ty_resolved = self.resolve_ty(enum_ty);
                    // If the enum has generics, instantiate them
                    if let Some(info) = self.enum_infos.get(parent_def_id).cloned() {
                        if !info.generic_params.is_empty() {
                            let map = self.instantiate_generics(&info.generic_params);
                            return self.substitute_ty(enum_ty_resolved, &map);
                        }
                    }
                    return enum_ty_resolved;
                }
            }
        }

        if let Some(&ty) = self.def_types.get(&def_id) {
            return ty;
        }

        // Local variable — might have been bound by a pattern
        // Return error if we have no type for this def
        self.types.error_ty
    }

    fn infer_binary(
        &mut self,
        left: &Spanned<Expr>,
        op: &BinOp,
        right: &Spanned<Expr>,
        span: Span,
    ) -> TypeId {
        let left_ty = self.infer_expr(left);
        let right_ty = self.infer_expr(right);

        match op {
            // Arithmetic — operands must be same numeric type (Add also allows String)
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                self.unify(left_ty, right_ty, span);
                let resolved = self.resolve_ty(left_ty);
                let is_string_add =
                    *op == BinOp::Add && matches!(self.types.get(resolved), Type::Str);
                if !self.is_numeric(resolved) && !is_string_add {
                    self.error(
                        span,
                        TypeDiagnosticKind::NotNumeric {
                            ty: self.display_type(resolved),
                        },
                    );
                }
                left_ty
            }
            BinOp::Eq | BinOp::Ne => {
                self.unify(left_ty, right_ty, span);
                let resolved = self.resolve_ty(left_ty);
                if !self.is_primitive_or_unresolved(resolved) {
                    if !self.type_implements_trait(resolved, self.stdlib.eq_trait) {
                        let reason = self.derive_failure_reason(resolved, self.stdlib.eq_trait);
                        self.error(
                            span,
                            TypeDiagnosticKind::BoundNotSatisfied {
                                ty: self.display_type(resolved),
                                trait_name: "Eq".to_string(),
                                reason,
                            },
                        );
                    }
                }
                self.types.bool_ty
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                self.unify(left_ty, right_ty, span);
                let resolved = self.resolve_ty(left_ty);
                if !self.is_primitive_or_unresolved(resolved) {
                    if !self.type_implements_trait(resolved, self.stdlib.ord_trait) {
                        let reason = self.derive_failure_reason(resolved, self.stdlib.ord_trait);
                        self.error(
                            span,
                            TypeDiagnosticKind::BoundNotSatisfied {
                                ty: self.display_type(resolved),
                                trait_name: "Ord".to_string(),
                                reason,
                            },
                        );
                    }
                }
                self.types.bool_ty
            }
            BinOp::And | BinOp::Or => {
                self.unify(self.types.bool_ty, left_ty, left.span);
                self.unify(self.types.bool_ty, right_ty, right.span);
                self.types.bool_ty
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => {
                self.unify(left_ty, right_ty, span);
                let resolved = self.resolve_ty(left_ty);
                if !self.is_numeric(resolved) {
                    self.error(
                        span,
                        TypeDiagnosticKind::NotNumeric {
                            ty: self.display_type(resolved),
                        },
                    );
                }
                left_ty
            }
        }
    }

    fn infer_unary(&mut self, op: &UnaryOp, operand: &Spanned<Expr>, _span: Span) -> TypeId {
        let operand_ty = self.infer_expr(operand);
        match op {
            UnaryOp::Neg => operand_ty, // requires numeric, MVP trusts it
            UnaryOp::Not => {
                self.unify(self.types.bool_ty, operand_ty, operand.span);
                self.types.bool_ty
            }
            UnaryOp::Ref => self.types.intern(Type::Ref(operand_ty)),
            UnaryOp::RefMut => self.types.intern(Type::RefMut(operand_ty)),
        }
    }

    fn infer_call(&mut self, callee: &Spanned<Expr>, args: &[Spanned<Expr>], span: Span) -> TypeId {
        let callee_ty = self.infer_expr(callee);
        let callee_resolved = self.resolve_ty(callee_ty);

        let fn_sig = if let Some(&def_id) = self.resolutions.get(&callee.id) {
            self.fn_sigs.get(&def_id).cloned()
        } else {
            None
        };

        if let Some(sig) = fn_sig {
            let map = self.instantiate_generics(&sig.generic_params);

            if sig.param_types.len() != args.len() {
                self.error(
                    span,
                    TypeDiagnosticKind::WrongArgCount {
                        expected: sig.param_types.len(),
                        found: args.len(),
                    },
                );
                return self.types.error_ty;
            }

            for (arg, &param_ty) in args.iter().zip(sig.param_types.iter()) {
                let arg_ty = self.infer_expr(arg);
                let param_ty = self.substitute_ty(param_ty, &map);
                self.unify(param_ty, arg_ty, arg.span);
            }

            self.check_bounds(&map, span);

            let ret_ty = self.substitute_ty(sig.ret, &map);
            return ret_ty;
        }

        if let Some(&def_id) = self.resolutions.get(&callee.id) {
            if let Some(Definition::Variant { parent_def_id, .. }) =
                self.definitions.get(&def_id).cloned()
            {
                if let Some(info) = self.enum_infos.get(&parent_def_id).cloned() {
                    if let Some(variant_info) = info.variants.get(&def_id).cloned() {
                        // Instantiate enum generics
                        let map = self.instantiate_generics(&info.generic_params);

                        // Get the positional field types for this variant
                        let field_types: Vec<TypeId> = match &variant_info.fields {
                            StructFieldInfo::Positional(tys) => {
                                tys.iter().map(|&(ty, _)| ty).collect()
                            }
                            StructFieldInfo::Unit => vec![],
                            StructFieldInfo::Named(fields) => fields.iter().map(|f| f.ty).collect(),
                        };

                        if field_types.len() != args.len() {
                            self.error(
                                span,
                                TypeDiagnosticKind::WrongArgCount {
                                    expected: field_types.len(),
                                    found: args.len(),
                                },
                            );
                            return self.types.error_ty;
                        }

                        for (arg, &field_ty) in args.iter().zip(field_types.iter()) {
                            let arg_ty = self.infer_expr(arg);
                            let field_ty = self.substitute_ty(field_ty, &map);
                            self.unify(field_ty, arg_ty, arg.span);
                        }

                        // Return the enum type with substituted type args
                        let param_tys: Vec<TypeId> = info
                            .generic_params
                            .iter()
                            .map(|p| self.types.intern(Type::Param(*p)))
                            .collect();
                        let type_args: Vec<TypeId> = param_tys
                            .iter()
                            .map(|&t| self.substitute_ty(t, &map))
                            .collect();
                        return self.types.intern(Type::Enum {
                            def_id: parent_def_id,
                            type_args,
                        });
                    }
                }
            }
        }

        if let Some(&raw_def_id) = self.resolutions.get(&callee.id) {
            // Resolve SelfType to the actual struct DefId
            let def_id = if matches!(
                self.definitions.get(&raw_def_id),
                Some(Definition::SelfType { .. })
            ) {
                if let Some(self_ty) = self.current_self_ty {
                    match self.types.get(self.resolve_ty(self_ty)).clone() {
                        Type::Struct { def_id, .. } => def_id,
                        _ => raw_def_id,
                    }
                } else {
                    raw_def_id
                }
            } else {
                raw_def_id
            };
            if let Some(Definition::Struct { .. }) = self.definitions.get(&def_id).cloned() {
                if let Some(info) = self.struct_infos.get(&def_id).cloned() {
                    if let StructFieldInfo::Positional(fields) = &info.fields {
                        let map = self.instantiate_generics(&info.generic_params);

                        if fields.len() != args.len() {
                            self.error(
                                span,
                                TypeDiagnosticKind::WrongArgCount {
                                    expected: fields.len(),
                                    found: args.len(),
                                },
                            );
                            return self.types.error_ty;
                        }

                        for (arg, &(field_ty, _)) in args.iter().zip(fields.iter()) {
                            let arg_ty = self.infer_expr(arg);
                            let field_ty = self.substitute_ty(field_ty, &map);
                            self.unify(field_ty, arg_ty, arg.span);
                        }

                        let param_tys: Vec<TypeId> = info
                            .generic_params
                            .iter()
                            .map(|p| self.types.intern(Type::Param(*p)))
                            .collect();
                        let type_args: Vec<TypeId> = param_tys
                            .iter()
                            .map(|&t| self.substitute_ty(t, &map))
                            .collect();
                        return self.types.intern(Type::Struct { def_id, type_args });
                    } else {
                        self.error(
                            span,
                            TypeDiagnosticKind::NotCallable {
                                ty: self.display_type(callee_resolved),
                            },
                        );
                        return self.types.error_ty;
                    }
                }
            }
        }

        match self.types.get(callee_resolved).clone() {
            Type::Function { params, ret } => {
                if params.len() != args.len() {
                    self.error(
                        span,
                        TypeDiagnosticKind::WrongArgCount {
                            expected: params.len(),
                            found: args.len(),
                        },
                    );
                    return self.types.error_ty;
                }
                for (arg, &param_ty) in args.iter().zip(params.iter()) {
                    let arg_ty = self.infer_expr(arg);
                    self.unify(param_ty, arg_ty, arg.span);
                }
                ret
            }
            Type::Error => self.types.error_ty,
            _ => {
                self.error(
                    span,
                    TypeDiagnosticKind::NotCallable {
                        ty: self.display_type(callee_resolved),
                    },
                );
                self.types.error_ty
            }
        }
    }

    fn infer_method_call(
        &mut self,
        receiver: &Spanned<Expr>,
        method: &Ident,
        args: &[Spanned<Expr>],
        node_id: NodeId,
        span: Span,
    ) -> TypeId {
        let recv_ty = self.infer_expr(receiver);
        let mut recv_resolved = self.resolve_ty(recv_ty);

        // Force integer/float inference variables to their defaults so that
        // method resolution can match against concrete ImplInfos.
        match self.types.get(recv_resolved) {
            Type::IntVar(_) => {
                self.unify(recv_resolved, self.types.i32_ty, receiver.span);
                recv_resolved = self.resolve_ty(recv_ty);
            }
            Type::FloatVar(_) => {
                self.unify(recv_resolved, self.types.f64_ty, receiver.span);
                recv_resolved = self.resolve_ty(recv_ty);
            }
            _ => {}
        }

        // Special-case: .clone() — works on any type that implements Clone
        // Auto-deref: (&T).clone() and (&var T).clone() return T, not &T
        if method.name == "clone" && args.is_empty() {
            let clone_ty = match self.types.get(recv_resolved) {
                Type::Ref(inner) | Type::RefMut(inner) => self.resolve_ty(*inner),
                _ => recv_resolved,
            };
            if self.type_implements_trait(clone_ty, self.stdlib.clone_trait) {
                self.method_resolutions
                    .insert(node_id, self.stdlib.clone_method);
                return clone_ty;
            }
            // Clone failed — check if the type has #[derive(Clone)].
            // If so, the derive site already reported the error; skip duplicate here.
            let has_derive_clone = match self.types.get(clone_ty).clone() {
                Type::Struct { def_id, .. } | Type::Enum { def_id, .. } => self
                    .derive_attrs
                    .get(&def_id)
                    .is_some_and(|attrs| attrs.contains("Clone")),
                _ => false,
            };
            if !has_derive_clone {
                let reason = self.derive_failure_reason(clone_ty, self.stdlib.clone_trait);
                self.error(
                    span,
                    TypeDiagnosticKind::BoundNotSatisfied {
                        ty: self.display_type(clone_ty),
                        trait_name: "Clone".to_string(),
                        reason,
                    },
                );
            }
            return clone_ty;
        }

        let derefed = match self.types.get(recv_resolved) {
            Type::Ref(inner) => self.resolve_ty(*inner),
            Type::RefMut(inner) => self.resolve_ty(*inner),
            _ => recv_resolved,
        };

        for impl_info in &self.impl_infos.clone() {
            // Try unifying receiver type with impl self_ty
            let impl_self = impl_info.self_ty;
            // Check structural match (don't emit errors for non-matches)
            if self.types_match(derefed, impl_self) {
                if let Some(&method_def_id) = impl_info.methods.get(&method.name) {
                    self.method_resolutions.insert(node_id, method_def_id);

                    // Check immutability: &mut self methods cannot be called on immutable bindings
                    if matches!(
                        self.fn_self_params.get(&method_def_id),
                        Some(SelfParam::RefMut)
                    ) {
                        if let Some(name) = self.immutable_binding_name(receiver) {
                            self.error(span, TypeDiagnosticKind::CannotMutateImmutable { name });
                        }
                    }

                    if let Some(sig) = self.fn_sigs.get(&method_def_id).cloned() {
                        let mut map = self.instantiate_generics(&sig.generic_params);

                        // For Vec<T> methods: seed T from the concrete receiver type.
                        // If receiver is Vec<i32> and impl self_ty is Vec<Param(p)),
                        // bind p → i32 in the generic map.
                        // Use derefed to handle &Vec<T> and &var Vec<T> receivers.
                        if let (Type::Vec(recv_inner), Type::Vec(impl_inner)) = (
                            self.types.get(derefed).clone(),
                            self.types.get(impl_self).clone(),
                        ) {
                            if let Type::Param(p) = self.types.get(impl_inner) {
                                map.insert(*p, recv_inner);
                            }
                        }

                        // For Map<K,V> methods: seed K and V from receiver
                        if let (Type::Map { key: rk, val: rv }, Type::Map { key: ik, val: iv }) = (
                            self.types.get(derefed).clone(),
                            self.types.get(impl_self).clone(),
                        ) {
                            if let Type::Param(pk) = self.types.get(ik) {
                                map.insert(*pk, rk);
                            }
                            if let Type::Param(pv) = self.types.get(iv) {
                                map.insert(*pv, rv);
                            }
                        }
                        // For Set<T> methods: seed T from receiver (same pattern as Vec)
                        if let (Type::Set(recv_inner), Type::Set(impl_inner)) = (
                            self.types.get(derefed).clone(),
                            self.types.get(impl_self).clone(),
                        ) {
                            if let Type::Param(p) = self.types.get(impl_inner) {
                                map.insert(*p, recv_inner);
                            }
                        }

                        // For Enum<T, ...> methods: seed generic params from receiver type_args.
                        // Safety: types_match() already ensures def_id equality,
                        // so we only reach here when receiver and impl are the same enum type.
                        if let (
                            Type::Enum {
                                def_id: _,
                                type_args: recv_args,
                            },
                            Type::Enum {
                                def_id: _,
                                type_args: impl_args,
                            },
                        ) = (
                            self.types.get(derefed).clone(),
                            self.types.get(impl_self).clone(),
                        ) {
                            for (impl_arg, recv_arg) in impl_args.iter().zip(recv_args.iter()) {
                                if let Type::Param(p) = self.types.get(*impl_arg) {
                                    map.insert(*p, *recv_arg);
                                }
                            }
                        }

                        // Method params exclude self (first param in sig is the first
                        // non-self param for our purposes — but our collect_fn_sig
                        // doesn't include self in param_types)
                        if sig.param_types.len() != args.len() {
                            self.error(
                                span,
                                TypeDiagnosticKind::WrongArgCount {
                                    expected: sig.param_types.len(),
                                    found: args.len(),
                                },
                            );
                            return self.types.error_ty;
                        }

                        for (arg, &param_ty) in args.iter().zip(sig.param_types.iter()) {
                            let arg_ty = self.infer_expr(arg);
                            let param_ty = self.substitute_ty(param_ty, &map);
                            self.unify(param_ty, arg_ty, arg.span);
                        }

                        self.check_bounds(&map, span);

                        return self.substitute_ty(sig.ret, &map);
                    }
                }
            }
        }

        // Fallback: trait method resolution on generic params
        // When x.method() is called and x: T where T: SomeTrait, look up method in trait info
        if let Type::Param(param_def_id) = self.types.get(recv_resolved).clone() {
            if let Some(bound_traits) = self.generic_bounds.get(&param_def_id).cloned() {
                for trait_id in &bound_traits {
                    if let Some(trait_info) = self.trait_infos.get(trait_id).cloned() {
                        if let Some((trait_method_def_id, sig)) =
                            trait_info.required_methods.get(&method.name)
                        {
                            let trait_method_def_id = *trait_method_def_id;
                            self.method_resolutions.insert(node_id, trait_method_def_id);

                            // Check immutability: &mut self trait methods cannot be called on immutable bindings
                            if matches!(
                                self.fn_self_params.get(&trait_method_def_id),
                                Some(SelfParam::RefMut)
                            ) {
                                if let Some(name) = self.immutable_binding_name(receiver) {
                                    self.error(
                                        span,
                                        TypeDiagnosticKind::CannotMutateImmutable { name },
                                    );
                                }
                            }

                            let sig = sig.clone();
                            let map = self.instantiate_generics(&sig.generic_params);

                            if sig.param_types.len() != args.len() {
                                self.error(
                                    span,
                                    TypeDiagnosticKind::WrongArgCount {
                                        expected: sig.param_types.len(),
                                        found: args.len(),
                                    },
                                );
                                return self.types.error_ty;
                            }
                            for (arg, &param_ty) in args.iter().zip(sig.param_types.iter()) {
                                let arg_ty = self.infer_expr(arg);
                                let param_ty = self.substitute_ty(param_ty, &map);
                                self.unify(param_ty, arg_ty, arg.span);
                            }
                            return self.substitute_ty(sig.ret, &map);
                        }
                    }
                }
            }
        }

        // If receiver is still a TypeVar, suppress the error — it may resolve after
        // other bodies are checked. Return error_ty to avoid cascading errors.
        if matches!(self.types.get(recv_resolved), Type::TypeVar(_)) {
            return self.types.error_ty;
        }

        self.error(
            span,
            TypeDiagnosticKind::NoSuchMethod {
                ty: self.display_type(recv_resolved),
                method: method.name.clone(),
            },
        );
        self.types.error_ty
    }

    fn is_numeric(&self, ty: TypeId) -> bool {
        let ty = self.resolve_ty(ty);
        matches!(
            self.types.get(ty),
            Type::I32
                | Type::I64
                | Type::F32
                | Type::F64
                | Type::IntVar(_)
                | Type::FloatVar(_)
                | Type::Error
        )
    }

    fn is_builtin_type(&self, ty: TypeId) -> bool {
        let ty = self.resolve_ty(ty);
        matches!(
            self.types.get(ty),
            Type::I32
                | Type::I64
                | Type::F32
                | Type::F64
                | Type::Bool
                | Type::Char
                | Type::Str
                | Type::Vec(_)
                | Type::Map { .. }
                | Type::Set(_)
                | Type::Range
        )
    }

    fn type_contains_ref(&self, ty: TypeId) -> bool {
        match self.types.get(ty).clone() {
            Type::Ref(_) | Type::RefMut(_) => true,
            Type::Tuple(elems) => elems.iter().any(|&e| self.type_contains_ref(e)),
            Type::Vec(inner) | Type::Set(inner) => self.type_contains_ref(inner),
            Type::Map { key, val } => self.type_contains_ref(key) || self.type_contains_ref(val),
            Type::Function { params, ret } => {
                params.iter().any(|&p| self.type_contains_ref(p)) || self.type_contains_ref(ret)
            }
            Type::Struct { type_args, .. } | Type::Enum { type_args, .. } => {
                type_args.iter().any(|&a| self.type_contains_ref(a))
            }
            _ => false,
        }
    }

    fn types_match(&self, a: TypeId, b: TypeId) -> bool {
        let a = self.resolve_ty(a);
        let b = self.resolve_ty(b);
        if a == b {
            return true;
        }
        match (self.types.get(a), self.types.get(b)) {
            (Type::Struct { def_id: d1, .. }, Type::Struct { def_id: d2, .. }) => d1 == d2,
            (Type::Enum { def_id: d1, .. }, Type::Enum { def_id: d2, .. }) => d1 == d2,
            (Type::Vec(_), Type::Vec(_)) => true,
            (Type::Map { .. }, Type::Map { .. }) => true,
            (Type::Set(_), Type::Set(_)) => true,
            (Type::Error, _) | (_, Type::Error) => true,
            (Type::TypeVar(_), _) | (_, Type::TypeVar(_)) => true,
            _ => false,
        }
    }

    fn infer_field(&mut self, object: &Spanned<Expr>, field: &Ident, span: Span) -> TypeId {
        let obj_ty = self.infer_expr(object);
        let obj_resolved = self.resolve_ty(obj_ty);

        match self.types.get(obj_resolved).clone() {
            Type::Struct { def_id, type_args } => {
                if let Some(info) = self.struct_infos.get(&def_id).cloned() {
                    let map: HashMap<DefId, TypeId> = info
                        .generic_params
                        .iter()
                        .zip(type_args.iter())
                        .map(|(&p, &a)| (p, a))
                        .collect();

                    match &info.fields {
                        StructFieldInfo::Named(fields) => {
                            for f in fields {
                                if f.name == field.name {
                                    self.check_field_visibility(def_id, &f.name, f.is_public, span);
                                    return self.substitute_ty(f.ty, &map);
                                }
                            }
                        }
                        StructFieldInfo::Positional(fields) => {
                            if let Ok(idx) = field.name.parse::<usize>() {
                                if idx < fields.len() {
                                    let (field_ty, is_pub) = fields[idx];
                                    self.check_field_visibility(def_id, &field.name, is_pub, span);
                                    return self.substitute_ty(field_ty, &map);
                                }
                            }
                        }
                        StructFieldInfo::Unit => {}
                    }
                }
                self.error(
                    span,
                    TypeDiagnosticKind::UnknownField {
                        ty: self.display_type(obj_resolved),
                        field: field.name.clone(),
                    },
                );
                self.types.error_ty
            }
            Type::Tuple(elems) => {
                if let Ok(idx) = field.name.parse::<usize>() {
                    if idx < elems.len() {
                        return elems[idx];
                    }
                }
                self.error(
                    span,
                    TypeDiagnosticKind::UnknownField {
                        ty: self.display_type(obj_resolved),
                        field: field.name.clone(),
                    },
                );
                self.types.error_ty
            }
            Type::Error => self.types.error_ty,
            Type::TypeVar(_) => {
                // Defer: the TypeVar may be resolved after other bodies are checked.
                // IntVar/FloatVar are NOT deferred — they resolve to i32/f64 (no fields).
                let result_ty = self.types.fresh_type_var();
                self.deferred_field_checks.push(DeferredFieldCheck {
                    obj_ty: obj_resolved,
                    field_name: field.name.clone(),
                    result_ty,
                    span,
                    module_id: self.current_module_id,
                });
                result_ty
            }
            // Auto-deref: &T and &mut T → access field on T
            Type::Ref(inner) | Type::RefMut(inner) => {
                let derefed = self.resolve_ty(inner);
                match self.types.get(derefed).clone() {
                    Type::Struct { def_id, type_args } => {
                        if let Some(info) = self.struct_infos.get(&def_id).cloned() {
                            let map: HashMap<DefId, TypeId> = info
                                .generic_params
                                .iter()
                                .zip(type_args.iter())
                                .map(|(&p, &a)| (p, a))
                                .collect();
                            match &info.fields {
                                StructFieldInfo::Named(fields) => {
                                    for f in fields {
                                        if f.name == field.name {
                                            self.check_field_visibility(
                                                def_id,
                                                &f.name,
                                                f.is_public,
                                                span,
                                            );
                                            return self.substitute_ty(f.ty, &map);
                                        }
                                    }
                                }
                                StructFieldInfo::Positional(fields) => {
                                    if let Ok(idx) = field.name.parse::<usize>() {
                                        if idx < fields.len() {
                                            let (field_ty, is_pub) = fields[idx];
                                            self.check_field_visibility(
                                                def_id,
                                                &field.name,
                                                is_pub,
                                                span,
                                            );
                                            return self.substitute_ty(field_ty, &map);
                                        }
                                    }
                                }
                                StructFieldInfo::Unit => {}
                            }
                        }
                        self.error(
                            span,
                            TypeDiagnosticKind::UnknownField {
                                ty: self.display_type(derefed),
                                field: field.name.clone(),
                            },
                        );
                        self.types.error_ty
                    }
                    Type::Tuple(elems) => {
                        if let Ok(idx) = field.name.parse::<usize>() {
                            if idx < elems.len() {
                                return elems[idx];
                            }
                        }
                        self.error(
                            span,
                            TypeDiagnosticKind::UnknownField {
                                ty: self.display_type(derefed),
                                field: field.name.clone(),
                            },
                        );
                        self.types.error_ty
                    }
                    _ => {
                        self.error(
                            span,
                            TypeDiagnosticKind::UnknownField {
                                ty: self.display_type(obj_resolved),
                                field: field.name.clone(),
                            },
                        );
                        self.types.error_ty
                    }
                }
            }
            _ => {
                self.error(
                    span,
                    TypeDiagnosticKind::UnknownField {
                        ty: self.display_type(obj_resolved),
                        field: field.name.clone(),
                    },
                );
                self.types.error_ty
            }
        }
    }

    fn infer_struct_literal(&mut self, path: &[Ident], fields: &[FieldInit], span: Span) -> TypeId {
        if path.is_empty() {
            return self.types.error_ty;
        }

        let name = &path[0].name;
        // Resolve "Self" to the actual struct DefId
        let struct_def_id = if name == "Self" {
            self.current_self_ty.and_then(|ty| {
                let resolved = self.resolve_ty(ty);
                match self.types.get(resolved) {
                    Type::Struct { def_id, .. } => Some(*def_id),
                    _ => None,
                }
            })
        } else {
            self.struct_infos
                .keys()
                .find(|&&did| self.def_name(did) == *name)
                .copied()
        };

        let def_id = match struct_def_id {
            Some(id) => id,
            None => return self.types.error_ty,
        };

        let info = self.struct_infos.get(&def_id).cloned().unwrap();
        let map = self.instantiate_generics(&info.generic_params);

        if let StructFieldInfo::Named(expected_fields) = &info.fields {
            let mut seen = Vec::new();
            for field_init in fields {
                let init_ty = self.infer_expr(&field_init.value);
                seen.push(field_init.name.name.clone());

                if let Some(f) = expected_fields
                    .iter()
                    .find(|f| f.name == field_init.name.name)
                {
                    self.check_field_visibility(def_id, &f.name, f.is_public, field_init.name.span);
                    let expected = self.substitute_ty(f.ty, &map);
                    self.unify(expected, init_ty, field_init.value.span);
                } else {
                    self.error(
                        field_init.name.span,
                        TypeDiagnosticKind::UnknownField {
                            ty: self.def_name(def_id),
                            field: field_init.name.name.clone(),
                        },
                    );
                }
            }

            let missing: Vec<String> = expected_fields
                .iter()
                .filter(|f| !seen.contains(&f.name))
                .map(|f| f.name.clone())
                .collect();
            if !missing.is_empty() {
                self.error(
                    span,
                    TypeDiagnosticKind::MissingFields {
                        ty: self.def_name(def_id),
                        fields: missing,
                    },
                );
            }
        }

        let param_ty_ids: Vec<TypeId> = info
            .generic_params
            .iter()
            .map(|&p| self.types.intern(Type::Param(p)))
            .collect();
        let type_args: Vec<TypeId> = param_ty_ids
            .iter()
            .map(|&tid| self.substitute_ty(tid, &map))
            .collect();
        self.types.intern(Type::Struct { def_id, type_args })
    }

    fn infer_block(&mut self, block: &Block, _span: Span) -> TypeId {
        for stmt in &block.stmts {
            self.check_stmt(stmt);
        }
        if let Some(tail) = &block.tail_expr {
            self.infer_expr(tail)
        } else {
            self.types.unit_ty
        }
    }

    fn infer_if(
        &mut self,
        condition: &Spanned<Expr>,
        then_branch: &Spanned<Expr>,
        else_branch: Option<&Spanned<Expr>>,
        span: Span,
    ) -> TypeId {
        let cond_ty = self.infer_expr(condition);
        self.unify(self.types.bool_ty, cond_ty, condition.span);

        let then_ty = self.infer_expr(then_branch);

        if let Some(else_expr) = else_branch {
            let else_ty = self.infer_expr(else_expr);
            self.unify(then_ty, else_ty, span);
            then_ty
        } else {
            self.types.unit_ty
        }
    }

    fn infer_match(&mut self, scrutinee: &Spanned<Expr>, arms: &[MatchArm], _span: Span) -> TypeId {
        let scrut_ty = self.infer_expr(scrutinee);
        let result_ty = self.types.fresh_type_var();

        for arm in arms {
            self.bind_pattern(&arm.pattern, scrut_ty);
            if let Some(guard) = &arm.guard {
                let guard_ty = self.infer_expr(guard);
                self.unify(self.types.bool_ty, guard_ty, guard.span);
            }
            let arm_ty = self.infer_expr(&arm.body);
            self.unify(result_ty, arm_ty, arm.body.span);
        }

        result_ty
    }

    fn infer_closure(
        &mut self,
        params: &[Spanned<Param>],
        return_ty: Option<&Spanned<TypeExpr>>,
        body: &Spanned<Expr>,
        _span: Span,
    ) -> TypeId {
        let param_tys: Vec<TypeId> = params
            .iter()
            .map(|p| {
                let ty = if let Some(ty_expr) = &p.node.ty {
                    self.resolve_type_expr(ty_expr)
                } else {
                    self.types.fresh_type_var()
                };
                self.bind_pattern(&p.node.pattern, ty);
                ty
            })
            .collect();

        let ret_ty = if let Some(rt) = return_ty {
            self.resolve_type_expr(rt)
        } else {
            self.types.fresh_type_var()
        };

        let prev_try_depth = self.in_try_depth;
        self.in_try_depth = 0;
        let prev_ret = self.current_return_ty.replace(ret_ty);
        let prev_throws = self.current_throws;
        self.current_throws = false;
        let body_ty = self.infer_expr(body);
        self.unify(ret_ty, body_ty, body.span);
        self.current_return_ty = prev_ret;
        self.current_throws = prev_throws;
        self.in_try_depth = prev_try_depth;

        self.types.intern(Type::Function {
            params: param_tys,
            ret: ret_ty,
        })
    }

    // ── Immutability checking ────────────────────────────────────────────

    /// If `expr` roots at an immutable binding, return its name.
    fn immutable_binding_name(&self, expr: &Spanned<Expr>) -> Option<String> {
        match &expr.node {
            Expr::Path(segs) if segs.len() == 1 => {
                let def_id = self.resolutions.get(&expr.id)?;
                match self.definitions.get(def_id)? {
                    Definition::Local {
                        mutable: false,
                        name,
                        ..
                    } => Some(name.clone()),
                    Definition::SelfParam { def_id, .. } => {
                        match self.fn_self_params.get(&def_id) {
                            Some(SelfParam::Ref) | None => Some("self".to_string()),
                            _ => None,
                        }
                    }
                    _ => None,
                }
            }
            Expr::Field { object, .. } | Expr::Index { object, .. } => {
                self.immutable_binding_name(object)
            }
            _ => None,
        }
    }

    // ── Statement checking ──────────────────────────────────────────────

    fn check_stmt(&mut self, stmt: &Spanned<Stmt>) {
        match &stmt.node {
            Stmt::Let(binding) => {
                let val_ty = self.infer_expr(&binding.value);
                let ty = if let Some(ty_expr) = &binding.ty {
                    let ann_ty = self.resolve_type_expr(ty_expr);
                    self.unify(ann_ty, val_ty, binding.value.span);
                    ann_ty
                } else {
                    val_ty
                };
                self.bind_pattern(&binding.pattern, ty);
            }
            Stmt::Var(binding) => {
                let ty = if let Some(ty_expr) = &binding.ty {
                    let ann_ty = self.resolve_type_expr(ty_expr);
                    if let Some(val) = &binding.value {
                        let val_ty = self.infer_expr(val);
                        self.unify(ann_ty, val_ty, val.span);
                    }
                    ann_ty
                } else if let Some(val) = &binding.value {
                    self.infer_expr(val)
                } else {
                    self.types.fresh_type_var()
                };
                self.bind_pattern(&binding.pattern, ty);
            }
            Stmt::Assign(assign) => {
                if let Some(name) = self.immutable_binding_name(&assign.target) {
                    self.error(
                        assign.target.span,
                        TypeDiagnosticKind::CannotMutateImmutable { name },
                    );
                }
                let target_ty = self.infer_expr(&assign.target);
                let value_ty = self.infer_expr(&assign.value);
                self.unify(target_ty, value_ty, assign.value.span);
            }
            Stmt::AssignOp(assign) => {
                if let Some(name) = self.immutable_binding_name(&assign.target) {
                    self.error(
                        assign.target.span,
                        TypeDiagnosticKind::CannotMutateImmutable { name },
                    );
                }
                let target_ty = self.infer_expr(&assign.target);
                let value_ty = self.infer_expr(&assign.value);
                self.unify(target_ty, value_ty, assign.value.span);
            }
            Stmt::Expr(expr) => {
                self.infer_expr(expr);
            }
            Stmt::Error => {}
        }
    }

    // ── Pattern binding ─────────────────────────────────────────────────

    fn bind_pattern(&mut self, pat: &Spanned<Pattern>, expected: TypeId) {
        self.record(pat.id, expected);
        match &pat.node {
            Pattern::Wildcard => {}
            Pattern::Binding { name, .. } => {
                if let Some(&def_id) = self.resolutions.get(&pat.id) {
                    if matches!(
                        self.definitions.get(&def_id),
                        Some(Definition::Variant { .. })
                    ) {
                        // Unit variant pattern — unify with parent enum type
                        if let Some(Definition::Variant { parent_def_id, .. }) =
                            self.definitions.get(&def_id).cloned()
                        {
                            if let Some(info) = self.enum_infos.get(&parent_def_id).cloned() {
                                let map = self.instantiate_generics(&info.generic_params);
                                let param_tys: Vec<TypeId> = info
                                    .generic_params
                                    .iter()
                                    .map(|p| self.types.intern(Type::Param(*p)))
                                    .collect();
                                let inst_args: Vec<TypeId> = param_tys
                                    .iter()
                                    .map(|&t| self.substitute_ty(t, &map))
                                    .collect();
                                let inst_enum_ty = self.types.intern(Type::Enum {
                                    def_id: parent_def_id,
                                    type_args: inst_args,
                                });
                                self.unify(expected, inst_enum_ty, pat.span);
                            } else if let Some(&enum_ty) = self.def_types.get(&parent_def_id) {
                                let resolved_enum = self.resolve_ty(enum_ty);
                                self.unify(expected, resolved_enum, pat.span);
                            }
                        }
                        return;
                    }
                }
                if let Some(def_id) = self.find_local_def_id(&name.name, name.span) {
                    self.def_types.insert(def_id, expected);
                }
            }
            Pattern::Literal(lit) => {
                let lit_ty = self.infer_literal(lit);
                self.unify(expected, lit_ty, pat.span);
            }
            Pattern::Tuple(elems) => {
                let resolved = self.resolve_ty(expected);
                match self.types.get(resolved).clone() {
                    Type::Tuple(elem_tys) if elem_tys.len() == elems.len() => {
                        for (sub_pat, &elem_ty) in elems.iter().zip(elem_tys.iter()) {
                            self.bind_pattern(sub_pat, elem_ty);
                        }
                    }
                    Type::Error => {
                        for sub_pat in elems {
                            self.bind_pattern(sub_pat, self.types.error_ty);
                        }
                    }
                    _ => {
                        let tys: Vec<TypeId> = (0..elems.len())
                            .map(|_| self.types.fresh_type_var())
                            .collect();
                        let tuple_ty = self.types.intern(Type::Tuple(tys.clone()));
                        self.unify(expected, tuple_ty, pat.span);
                        for (sub_pat, ty) in elems.iter().zip(tys.iter()) {
                            self.bind_pattern(sub_pat, *ty);
                        }
                    }
                }
            }
            Pattern::Struct { fields, .. } => {
                let resolved = self.resolve_ty(expected);
                if let Type::Struct { def_id, type_args } = self.types.get(resolved).clone() {
                    if let Some(info) = self.struct_infos.get(&def_id).cloned() {
                        let map: HashMap<DefId, TypeId> = info
                            .generic_params
                            .iter()
                            .zip(type_args.iter())
                            .map(|(&p, &a)| (p, a))
                            .collect();
                        if let StructFieldInfo::Named(named) = &info.fields {
                            for field_pat in fields {
                                if let Some(f) =
                                    named.iter().find(|f| f.name == field_pat.name.name)
                                {
                                    self.check_field_visibility(
                                        def_id,
                                        &f.name,
                                        f.is_public,
                                        field_pat.name.span,
                                    );
                                    let fty = self.substitute_ty(f.ty, &map);
                                    if let Some(sub_pat) = &field_pat.pattern {
                                        self.bind_pattern(sub_pat, fty);
                                    } else {
                                        // Shorthand: `{ x }` binds x to field x's type
                                        if let Some(&def_id) = self.resolutions.get(&pat.id) {
                                            self.def_types.insert(def_id, fty);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Pattern::Variant { fields, .. } => {
                if let Some(&def_id) = self.resolutions.get(&pat.id) {
                    if let Some(def) = self.definitions.get(&def_id).cloned() {
                        if let Definition::Variant { parent_def_id, .. } = def {
                            if let Some(info) = self.enum_infos.get(&parent_def_id).cloned() {
                                let map = self.instantiate_generics(&info.generic_params);

                                let param_tys: Vec<TypeId> = info
                                    .generic_params
                                    .iter()
                                    .map(|p| self.types.intern(Type::Param(*p)))
                                    .collect();
                                let inst_args: Vec<TypeId> = param_tys
                                    .iter()
                                    .map(|&t| self.substitute_ty(t, &map))
                                    .collect();
                                let inst_enum_ty = self.types.intern(Type::Enum {
                                    def_id: parent_def_id,
                                    type_args: inst_args,
                                });
                                self.unify(expected, inst_enum_ty, pat.span);

                                if let Some(variant_info) = info.variants.get(&def_id) {
                                    self.bind_variant_fields_with_map(fields, variant_info, &map);
                                }
                            } else {
                                if let Some(&enum_ty) = self.def_types.get(&parent_def_id) {
                                    let resolved_enum = self.resolve_ty(enum_ty);
                                    self.unify(expected, resolved_enum, pat.span);
                                }
                            }
                        }
                    }
                }
            }
            Pattern::Or(alternatives) => {
                for alt in alternatives {
                    self.bind_pattern(alt, expected);
                }
            }
            Pattern::Error => {}
        }
    }

    /// Bind variant pattern fields, substituting generic params through `map`.
    fn bind_variant_fields_with_map(
        &mut self,
        fields: &VariantPatternFields,
        info: &VariantInfo,
        map: &HashMap<DefId, TypeId>,
    ) {
        match (fields, &info.fields) {
            (VariantPatternFields::Positional(pats), StructFieldInfo::Positional(tys)) => {
                for (pat, &(ty, _)) in pats.iter().zip(tys.iter()) {
                    let subst_ty = self.substitute_ty(ty, map);
                    self.bind_pattern(pat, subst_ty);
                }
            }
            (VariantPatternFields::Named(field_pats), StructFieldInfo::Named(named)) => {
                for fp in field_pats {
                    if let Some(f) = named.iter().find(|f| f.name == fp.name.name) {
                        let subst_ty = self.substitute_ty(f.ty, map);
                        if let Some(sub_pat) = &fp.pattern {
                            self.bind_pattern(sub_pat, subst_ty);
                        }
                    }
                }
            }
            (VariantPatternFields::Unit, StructFieldInfo::Unit) => {}
            _ => {}
        }
    }

    // ── Deferred field resolution ────────────────────────────────────────

    fn resolve_deferred_fields(&mut self) {
        let checks = std::mem::take(&mut self.deferred_field_checks);
        for check in checks {
            // Restore the caller's module context for visibility checks
            let prev_module = self.current_module_id;
            self.current_module_id = check.module_id;

            let obj_resolved = self.resolve_ty(check.obj_ty);
            match self.types.get(obj_resolved).clone() {
                Type::Struct { def_id, type_args } => {
                    if let Some(info) = self.struct_infos.get(&def_id).cloned() {
                        let map: HashMap<DefId, TypeId> = info
                            .generic_params
                            .iter()
                            .zip(type_args.iter())
                            .map(|(&p, &a)| (p, a))
                            .collect();

                        if let StructFieldInfo::Named(fields) = &info.fields {
                            if let Some(f) = fields.iter().find(|f| f.name == check.field_name) {
                                self.check_field_visibility(
                                    def_id,
                                    &f.name,
                                    f.is_public,
                                    check.span,
                                );
                                let field_ty = self.substitute_ty(f.ty, &map);
                                self.unify(check.result_ty, field_ty, check.span);
                                self.current_module_id = prev_module;
                                continue;
                            }
                        }
                    }
                    // Field not found on the resolved struct
                    self.error(
                        check.span,
                        TypeDiagnosticKind::UnknownField {
                            ty: self.display_type(obj_resolved),
                            field: check.field_name,
                        },
                    );
                }
                Type::TypeVar(_) => {
                    // Still unresolved after all bodies — truly ambiguous
                    self.error(check.span, TypeDiagnosticKind::CannotInfer);
                }
                Type::Error => { /* absorb silently */ }
                _ => {
                    self.error(
                        check.span,
                        TypeDiagnosticKind::UnknownField {
                            ty: self.display_type(obj_resolved),
                            field: check.field_name,
                        },
                    );
                }
            }
            self.current_module_id = prev_module;
        }
    }

    // ── Defaults ────────────────────────────────────────────────────────

    fn resolve_defaults(&mut self) {
        let i32_ty = self.types.i32_ty;
        let f64_ty = self.types.f64_ty;
        for i in 0..self.types.types.len() {
            let ty_id = TypeId(i as u32);
            let resolved = self.resolve_ty(ty_id);
            match self.types.get(resolved) {
                Type::IntVar(v) => {
                    let v = *v;
                    self.subst.bind(v, i32_ty);
                }
                Type::FloatVar(v) => {
                    let v = *v;
                    self.subst.bind(v, f64_ty);
                }
                _ => {}
            }
        }
    }

    fn finish(mut self) -> TypeCheckResult {
        // Eagerly resolve all node_types through substitution so downstream
        // code never needs the Substitution — just TypeStore.get(id).
        let nids: Vec<(NodeId, TypeId)> = self.node_types.iter().map(|(&n, &t)| (n, t)).collect();
        let mut node_types = HashMap::new();
        for (nid, tid) in nids {
            node_types.insert(nid, self.subst.resolve_deep(&mut self.types, tid));
        }

        let mut non_copy_nodes = HashSet::new();
        for (&node_id, &ty_id) in &node_types {
            let is_copy = matches!(
                self.types.get(ty_id),
                Type::I32
                    | Type::I64
                    | Type::F32
                    | Type::F64
                    | Type::Bool
                    | Type::Char
                    | Type::Unit
                    | Type::Never
                    | Type::Error
                    | Type::Range
                    | Type::Ref(_)
                    | Type::RefMut(_)
                    | Type::TypeVar(_)
                    | Type::IntVar(_)
                    | Type::FloatVar(_)
            ) || self.type_implements_trait(ty_id, self.stdlib.copy_trait);
            if !is_copy {
                non_copy_nodes.insert(node_id);
            }
        }

        // Pre-compute clone data for move checker suggestions
        let mut clone_cache: HashMap<TypeId, (bool, Option<String>)> = HashMap::new();
        let mut cloneable_nodes = HashSet::new();
        let mut non_clone_notes = HashMap::new();
        for &node_id in &non_copy_nodes {
            if let Some(&ty_id) = node_types.get(&node_id) {
                let (cloneable, note) = clone_cache.get(&ty_id).cloned().unwrap_or_else(|| {
                    let result = self.type_implements_trait(ty_id, self.stdlib.clone_trait);
                    let note = if !result {
                        let base =
                            format!("`{}` does not implement `Clone`", self.display_type(ty_id));
                        let reason = self.derive_failure_reason(ty_id, self.stdlib.clone_trait);
                        Some(match reason {
                            Some(r) => format!("{}: {}", base, r),
                            None => base,
                        })
                    } else {
                        None
                    };
                    (result, note)
                });
                clone_cache.insert(ty_id, (cloneable, note.clone()));
                if cloneable {
                    cloneable_nodes.insert(node_id);
                } else if let Some(n) = note {
                    non_clone_notes.insert(node_id, n);
                }
            }
        }

        let raw_sigs: Vec<(DefId, FnSig)> = self.fn_sigs.drain().collect();
        let mut fn_sigs = HashMap::new();
        for (def_id, sig) in raw_sigs {
            let param_types: Vec<TypeId> = sig
                .param_types
                .iter()
                .map(|&t| self.subst.resolve_deep(&mut self.types, t))
                .collect();
            let ret = self.subst.resolve_deep(&mut self.types, sig.ret);
            fn_sigs.insert(
                def_id,
                FnSig {
                    generic_params: sig.generic_params,
                    param_types,
                    ret,
                    throws: sig.throws,
                },
            );
        }

        // Build dispatch table for trait methods on generic params.
        // Maps (concrete_type_def_id, trait_method_def_id) → impl_method_def_id.
        let mut impl_dispatch = HashMap::new();
        for impl_info in &self.impl_infos {
            if let Some(trait_def_id) = impl_info.trait_def_id {
                if let Some(trait_info) = self.trait_infos.get(&trait_def_id) {
                    let resolved_self_ty =
                        self.subst.resolve_deep(&mut self.types, impl_info.self_ty);
                    let type_def_id = match self.types.get(resolved_self_ty) {
                        Type::Struct { def_id, .. } => Some(*def_id),
                        Type::Enum { def_id, .. } => Some(*def_id),
                        _ => None,
                    };
                    if let Some(type_def_id) = type_def_id {
                        for (method_name, &impl_method_def_id) in &impl_info.methods {
                            if let Some((trait_method_def_id, _)) =
                                trait_info.required_methods.get(method_name)
                            {
                                impl_dispatch.insert(
                                    (type_def_id, *trait_method_def_id),
                                    impl_method_def_id,
                                );
                            }
                        }
                    }
                }
            }
        }

        TypeCheckResult {
            node_types,
            method_resolutions: self.method_resolutions,
            non_copy_nodes,
            cloneable_nodes,
            non_clone_notes,
            fn_self_params: self.fn_self_params,
            fn_sigs,
            diagnostics: self.diagnostics,
            enum_infos: self.enum_infos,
            struct_infos: self.struct_infos,
            impl_dispatch,
            derived_default_fns: self.derived_default_fns.clone(),
            types: self.types,
        }
    }
}

// ── Public API ──────────────────────────────────────────────────────────────

pub fn check(module: &Module, resolved: &ResolveResult) -> TypeCheckResult {
    let mut checker = Checker::new(module, resolved);
    checker.register_stdlib();
    checker.collect_signatures();
    checker.register_derived_defaults();
    checker.register_derived_copies();
    checker.validate_derive_attrs();
    checker.check_bodies();
    checker.resolve_deferred_fields();
    checker.resolve_defaults();
    checker.finish()
}

pub fn display_diagnostic(diag: &TypeDiagnostic) -> String {
    match &diag.kind {
        TypeDiagnosticKind::TypeMismatch { expected, found } => {
            format!("type mismatch: expected `{}`, found `{}`", expected, found)
        }
        TypeDiagnosticKind::CannotInfer => "cannot infer type".into(),
        TypeDiagnosticKind::NotCallable { ty } => {
            format!("`{}` is not callable", ty)
        }
        TypeDiagnosticKind::WrongArgCount { expected, found } => {
            format!(
                "wrong number of arguments: expected {}, found {}",
                expected, found
            )
        }
        TypeDiagnosticKind::UnknownField { ty, field } => {
            format!("`{}` has no field `{}`", ty, field)
        }
        TypeDiagnosticKind::MissingFields { ty, fields } => {
            format!("missing fields in `{}`: {}", ty, fields.join(", "))
        }
        TypeDiagnosticKind::NotNumeric { ty } => {
            format!("`{}` is not numeric", ty)
        }
        TypeDiagnosticKind::NoSuchMethod { ty, method } => {
            format!("`{}` has no method `{}`", ty, method)
        }
        TypeDiagnosticKind::MissingTraitMethod {
            trait_name,
            method_name,
        } => {
            format!("impl `{}` is missing method `{}`", trait_name, method_name)
        }
        TypeDiagnosticKind::TraitMethodMismatch {
            trait_name,
            method,
            detail,
        } => {
            format!("method `{}` in impl `{}`: {}", method, trait_name, detail)
        }
        TypeDiagnosticKind::BoundNotSatisfied {
            ty,
            trait_name,
            reason,
        } => match reason {
            Some(r) => format!("`{}` does not implement `{}`: {}", ty, trait_name, r),
            None => format!("`{}` does not implement `{}`", ty, trait_name),
        },
        TypeDiagnosticKind::DuplicateTraitImpl { trait_name, ty } => {
            format!("duplicate impl of `{}` for `{}`", trait_name, ty)
        }
        TypeDiagnosticKind::BoundIsNotATrait { name } => {
            format!("`{}` is not a trait", name)
        }
        TypeDiagnosticKind::OrphanImpl { trait_name, ty } => {
            format!(
                "orphan impl: cannot implement `{}` for `{}`",
                trait_name, ty
            )
        }
        TypeDiagnosticKind::UnknownDeriveTrait { name } => {
            format!("unknown derive trait `{}`", name)
        }
        TypeDiagnosticKind::PrivateField { ty, field } => {
            format!("field `{}` of `{}` is private", field, ty)
        }
        TypeDiagnosticKind::CannotMutateImmutable { name } => {
            format!("cannot mutate immutable binding `{}`", name)
        }
        TypeDiagnosticKind::RaiseInResultFunction => {
            "cannot use 'raise' in a function returning 'Result<T, E>'; use 'return Err(...)' instead".into()
        }
        TypeDiagnosticKind::ThrowsOnResultFunction => {
            "function returning 'Result<T, E>' cannot also declare 'throws'".into()
        }
        TypeDiagnosticKind::PropagateInNonResultFunction => {
            "the `?` operator can only be used in a function returning `Result<T, E>`; use `.throw()` to raise errors".into()
        }
        TypeDiagnosticKind::InvalidCast { from, to } => {
            // Context-sensitive: float→int gets method suggestions
            let is_float_to_int = (from == "f64" || from == "f32") && (to == "i32" || to == "i64");
            if is_float_to_int {
                format!(
                    "cannot cast `{}` to `{}`; use .floor(), .ceil(), .round(), or .trunc()",
                    from, to
                )
            } else {
                format!(
                    "cannot cast `{}` to `{}`; `as` only supports widening numeric casts",
                    from, to
                )
            }
        },
        TypeDiagnosticKind::BorrowInReturnType => {
            "functions cannot return borrowed types (`&T` / `&var T`); return an owned value instead".into()
        },
        TypeDiagnosticKind::BorrowInFieldType => {
            "struct fields cannot contain borrowed types (`&T` / `&var T`); store an owned value instead".into()
        },
    }
}

// ── Tests ───────────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser;
    use crate::resolve;

    fn check_source(src: &str) -> TypeCheckResult {
        let parsed = parser::parse(src);
        assert!(
            !parsed.has_errors(),
            "parse errors: {:?}",
            parsed.diagnostics
        );
        let resolved = resolve::resolve(&parsed.module);
        assert!(
            !resolved.has_errors(),
            "resolve errors: {:?}",
            resolved.diagnostics
        );
        check(&parsed.module, &resolved)
    }

    // ── Phase 1: Type foundation + unification ──────────────────────────

    #[test]
    fn intern_primitives() {
        let store = TypeStore::new();
        assert_eq!(store.get(store.i32_ty), &Type::I32);
        assert_eq!(store.get(store.bool_ty), &Type::Bool);
        assert_eq!(store.get(store.unit_ty), &Type::Unit);
    }

    #[test]
    fn fresh_vars_are_unique() {
        let mut store = TypeStore::new();
        let v1 = store.fresh_type_var();
        let v2 = store.fresh_type_var();
        assert_ne!(v1, v2);
    }

    #[test]
    fn substitution_resolve_chain() {
        let mut store = TypeStore::new();
        let mut subst = Substitution::new();
        let v0 = store.fresh_type_var(); // TypeVar(0)
        let v1 = store.fresh_type_var(); // TypeVar(1)

        // v0 -> v1 -> i32
        subst.bind(0, v1);
        subst.bind(1, store.i32_ty);

        let resolved = subst.resolve(&store, v0);
        assert_eq!(resolved, store.i32_ty);
    }

    #[test]
    fn unify_same_type() {
        let result = check_source("fn f() -> i32 { 42 }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn unify_var_with_concrete() {
        let result = check_source("fn f() { let x: i32 = 42; }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn unify_int_var_with_int() {
        let result = check_source("fn f() -> i32 { let x = 10; x }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn type_mismatch_bool_vs_int() {
        let result = check_source("fn f() -> bool { 42 }");
        assert!(result.has_errors());
        assert!(matches!(
            result.diagnostics[0].kind,
            TypeDiagnosticKind::TypeMismatch { .. }
        ));
    }

    #[test]
    fn error_type_is_poison() {
        // An undefined name (resolver error) shouldn't cascade in the type checker
        // This test just verifies the type checker doesn't panic
        let parsed = parser::parse("fn f() { let x = unknown_var; }");
        let resolved = resolve::resolve(&parsed.module);
        // Resolver will report an error, but we still run the type checker
        let _result = check(&parsed.module, &resolved);
    }

    // ── Phase 2: TypeExpr + literals ────────────────────────────────────

    #[test]
    fn string_literal_type() {
        let result = check_source("fn f() -> String { \"hello\" }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn bool_literal_type() {
        let result = check_source("fn f() -> bool { true }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn char_literal_type() {
        let result = check_source("fn f() -> char { 'a' }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    // ── Phase 3: Signatures ─────────────────────────────────────────────

    #[test]
    fn fn_with_explicit_types() {
        let result = check_source("fn add(x: i32, y: i32) -> i32 { x }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn wrong_arg_count() {
        let result = check_source("fn f(x: i32) -> i32 { x }\nfn g() { f(1, 2) }");
        assert!(result.has_errors());
        assert!(matches!(
            result.diagnostics[0].kind,
            TypeDiagnosticKind::WrongArgCount {
                expected: 1,
                found: 2
            }
        ));
    }

    // ── Phase 4: Inference + checking ───────────────────────────────────

    #[test]
    fn struct_literal_and_field() {
        let result = check_source(
            "struct Point { x: i32, y: i32 }\n\
             fn f() -> i32 { let p = Point { x: 1, y: 2 }; p.x }",
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn unknown_field_error() {
        let result = check_source(
            "struct Point { x: i32 }\n\
             fn f() { let p = Point { x: 1 }; p.z }",
        );
        assert!(result.has_errors());
        assert!(matches!(
            result.diagnostics[0].kind,
            TypeDiagnosticKind::UnknownField { .. }
        ));
    }

    #[test]
    fn missing_fields_error() {
        let result = check_source(
            "struct Point { x: i32, y: i32 }\n\
             fn f() { let p = Point { x: 1 }; }",
        );
        assert!(result.has_errors());
        assert!(matches!(
            result.diagnostics[0].kind,
            TypeDiagnosticKind::MissingFields { .. }
        ));
    }

    #[test]
    fn enum_variant_in_match() {
        let result = check_source(
            "enum Color { Red, Green, Blue }\n\
             fn f(c: Color) -> i32 {\n\
                 match c {\n\
                     Color::Red => 1,\n\
                     Color::Green => 2,\n\
                     Color::Blue => 3,\n\
                 }\n\
             }",
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn if_else_type_unification() {
        let result = check_source("fn f(b: bool) -> i32 { if b { 1 } else { 2 } }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn if_else_mismatch() {
        let result = check_source("fn f(b: bool) { if b { 1 } else { true } }");
        assert!(result.has_errors());
    }

    #[test]
    fn forward_reference_fn_call() {
        let result = check_source(
            "fn caller() -> i32 { callee(10) }\n\
             fn callee(x: i32) -> i32 { x }",
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn while_loop_condition() {
        let result = check_source("fn f() { var x: i32 = 0; while true { x = x; } }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn loop_break_infers_type() {
        // loop { break 42; } should infer i32, not Never
        let result = check_source("fn f() -> i32 { loop { break 42; } }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn loop_break_unifies_branches() {
        // Multiple breaks in the same loop unify their types
        let result =
            check_source("fn f(b: bool) -> i32 { loop { if b { break 1; } else { break 2; } } }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn closure_infers_types() {
        let result = check_source("fn f() { let add = |x: i32, y: i32| -> i32 { x }; }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn let_with_annotation() {
        let result = check_source("fn f() { let x: i32 = 42; let y: bool = true; }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn let_annotation_mismatch() {
        let result = check_source("fn f() { let x: bool = 42; }");
        assert!(result.has_errors());
    }

    // ── Unit variant pattern fix ───────────────────────────────────────

    #[test]
    fn option_none_is_variant_pattern() {
        // `None` in match should be treated as a variant, not a catch-all binding
        let result =
            check_source("fn f(o: Option<i32>) -> i32 { match o { Some(v) => v, None => 0 } }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    // ── Result/Option combinator type checking ──────────────────────────

    #[test]
    fn result_is_ok_type() {
        let result = check_source("fn main() -> bool { Ok(1).is_ok() }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn result_is_err_type() {
        let result = check_source("fn main() -> bool { Err(\"bad\").is_err() }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn option_is_some_type() {
        let result = check_source("fn main() -> bool { Some(1).is_some() }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn option_is_none_type() {
        let result = check_source("fn main() -> bool { let x: Option<i32> = None; x.is_none() }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn result_unwrap_or_type() {
        let result = check_source("fn main() -> i32 { Ok(1).unwrap_or(0) }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn result_unwrap_or_else_type() {
        let result = check_source(
            "fn main() -> i32 { let r: Result<i32, String> = Ok(1); r.unwrap_or_else(|e| 0) }",
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn result_ok_returns_option() {
        // Ok(1).ok() should type as Option<i32> — match it to verify
        let result = check_source(
            "fn main() -> i32 { let o = Ok(1).ok(); match o { Some(v) => v, None => 0 } }",
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn result_err_returns_option() {
        let result = check_source(
            "fn main() -> String { let o = Err(\"bad\").err(); match o { Some(v) => v, None => \"\" } }",
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn result_map_type() {
        let result = check_source("fn main() -> i32 { Ok(1).map(|x| x + 1).unwrap() }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn result_and_then_type() {
        let result = check_source("fn main() -> i32 { Ok(1).and_then(|x| Ok(x + 1)).unwrap() }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn result_map_err_type() {
        let result = check_source(
            "fn main() -> String { let r: Result<i32, i32> = Err(1); r.map_err(|e| e.to_string()).unwrap_or(0).to_string() }",
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn option_map_type() {
        let result = check_source("fn main() -> i32 { Some(1).map(|x| x + 1).unwrap() }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn option_and_then_type() {
        let result =
            check_source("fn main() -> i32 { Some(1).and_then(|x| Some(x + 1)).unwrap() }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn option_unwrap_or_else_type() {
        let result =
            check_source("fn main() -> i32 { let o: Option<i32> = None; o.unwrap_or_else(|| 42) }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn option_throw_method_in_throws_fn_ok() {
        let result =
            check_source("fn main() -> i32 throws { let o: Option<i32> = Some(42); o.throw() }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn i32_parse_type() {
        let result = check_source(r#"fn main() -> i32 { i32::parse("42").unwrap() }"#);
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn string_split_type() {
        let result = check_source(r#"fn main() -> i32 { "a,b".split(",").len() }"#);
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn string_chars_type() {
        let result = check_source(r#"fn main() -> i32 { "hi".chars().len() }"#);
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    // ── Trait tests ─────────────────────────────────────────────────────

    #[test]
    fn trait_basic_collects_ok() {
        let result = check_source(
            r#"
            trait Greet { fn greet(&self) -> String; }
            struct Dog { name: String }
            impl Greet for Dog {
                fn greet(&self) -> String { self.name }
            }
            fn main() {}
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn trait_with_multiple_methods() {
        let result = check_source(
            r#"
            trait Shape {
                fn area(&self) -> f64;
                fn perimeter(&self) -> f64;
            }
            struct Circle { radius: f64 }
            impl Shape for Circle {
                fn area(&self) -> f64 { 3.14 }
                fn perimeter(&self) -> f64 { 6.28 }
            }
            fn main() {}
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn impl_trait_all_methods_present() {
        let result = check_source(
            r#"
            trait Greet { fn greet(&self) -> String; }
            struct Cat { name: String }
            impl Greet for Cat {
                fn greet(&self) -> String { self.name }
            }
            fn main() {}
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn impl_trait_missing_method() {
        let result = check_source(
            r#"
            trait Greet { fn greet(&self) -> String; }
            struct Cat { name: String }
            impl Greet for Cat {}
            fn main() {}
        "#,
        );
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("missing method"), "got: {}", msg);
    }

    #[test]
    fn impl_trait_wrong_param_count() {
        let result = check_source(
            r#"
            trait Greet { fn greet(&self) -> String; }
            struct Cat { name: String }
            impl Greet for Cat {
                fn greet(&self, extra: i32) -> String { self.name }
            }
            fn main() {}
        "#,
        );
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("params"), "got: {}", msg);
    }

    #[test]
    fn impl_trait_extra_methods_ok() {
        let result = check_source(
            r#"
            trait Greet { fn greet(&self) -> String; }
            struct Dog { name: String }
            impl Greet for Dog {
                fn greet(&self) -> String { self.name }
                fn bark(&self) -> String { self.name }
            }
            fn main() {}
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn inherent_impl_still_works() {
        let result = check_source(
            r#"
            struct Point { x: i32, y: i32 }
            impl Point {
                fn sum(&self) -> i32 { self.x + self.y }
            }
            fn main() {
                let p = Point { x: 1, y: 2 };
                p.sum();
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn bound_satisfied_at_call() {
        let result = check_source(
            r#"
            trait Greet { fn greet(&self) -> String; }
            struct Dog { name: String }
            impl Greet for Dog {
                fn greet(&self) -> String { self.name }
            }
            fn say<T: Greet>(x: T) {}
            fn main() {
                say(Dog { name: "Rex" });
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn bound_not_satisfied_at_call() {
        let result = check_source(
            r#"
            trait Greet { fn greet(&self) -> String; }
            struct Cat { name: String }
            fn say<T: Greet>(x: T) {}
            fn main() {
                say(Cat { name: "Mimi" });
            }
        "#,
        );
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("does not implement"), "got: {}", msg);
    }

    #[test]
    fn multiple_bounds_satisfied() {
        let result = check_source(
            r#"
            trait A {}
            trait B {}
            struct X {}
            impl A for X {}
            impl B for X {}
            fn needs_both<T: A + B>(x: T) {}
            fn main() { needs_both(X {}); }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn multiple_bounds_one_missing() {
        let result = check_source(
            r#"
            trait A {}
            trait B {}
            struct X {}
            impl A for X {}
            fn needs_both<T: A + B>(x: T) {}
            fn main() { needs_both(X {}); }
        "#,
        );
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("does not implement"), "got: {}", msg);
    }

    #[test]
    fn no_bound_accepts_anything() {
        let result = check_source(
            r#"
            fn identity<T>(x: T) -> T { x }
            fn main() {
                identity(42);
                identity("hello");
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn duplicate_trait_impl_error() {
        let result = check_source(
            r#"
            trait Greet {}
            struct Dog {}
            impl Greet for Dog {}
            impl Greet for Dog {}
            fn main() {}
        "#,
        );
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("duplicate impl"), "got: {}", msg);
    }

    #[test]
    fn different_types_no_conflict() {
        let result = check_source(
            r#"
            trait Greet {}
            struct Dog {}
            struct Cat {}
            impl Greet for Dog {}
            impl Greet for Cat {}
            fn main() {}
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn different_traits_no_conflict() {
        let result = check_source(
            r#"
            trait A {}
            trait B {}
            struct X {}
            impl A for X {}
            impl B for X {}
            fn main() {}
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn bound_is_not_a_trait() {
        let result = check_source(
            r#"
            struct Foo {}
            fn bar<T: Foo>(x: T) {}
            fn main() {}
        "#,
        );
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("is not a trait"), "got: {}", msg);
    }

    #[test]
    fn trait_method_on_generic_param() {
        let result = check_source(
            r#"
            trait Greet { fn greet(&self) -> String; }
            fn say<T: Greet>(x: T) -> String { x.greet() }
            fn main() {}
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn marker_trait_empty() {
        let result = check_source(
            r#"
            trait Marker {}
            struct X {}
            impl Marker for X {}
            fn main() {}
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn bound_forwarding() {
        let result = check_source(
            r#"
            trait A {}
            fn inner<T: A>(x: T) {}
            fn outer<T: A>(x: T) { inner(x); }
            fn main() {}
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn builtin_eq_bound_i32() {
        let result = check_source(
            r#"
            fn foo<T: Eq>(x: T) {}
            fn main() { foo(42); }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn builtin_eq_bound_string() {
        let result = check_source(
            r#"
            fn foo<T: Eq>(x: T) {}
            fn main() { foo("hello"); }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn builtin_hash_bound_i32() {
        let result = check_source(
            r#"
            fn foo<T: Hash>(x: T) {}
            fn main() { foo(42); }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn builtin_hash_rejects_f64() {
        let result = check_source(
            r#"
            fn foo<T: Hash>(x: T) {}
            fn main() { foo(3.14); }
        "#,
        );
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("does not implement"), "got: {}", msg);
    }

    #[test]
    fn builtin_eq_hash_combined() {
        let result = check_source(
            r#"
            fn foo<T: Eq + Hash>(x: T) {}
            fn main() { foo(42); }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn orphan_rule_builtin_both() {
        let result = check_source(
            r#"
            impl Eq for i32 {}
            fn main() {}
        "#,
        );
        assert!(result.has_errors());
        // Both coherence (duplicate impl) and orphan errors are valid here
        let msgs: Vec<String> = result
            .diagnostics
            .iter()
            .map(|d| super::display_diagnostic(d))
            .collect();
        assert!(
            msgs.iter()
                .any(|m| m.contains("orphan impl") || m.contains("duplicate impl")),
            "expected orphan or duplicate impl error, got: {:?}",
            msgs
        );
    }

    #[test]
    fn trait_method_dispatch_concrete() {
        // Define trait, impl, call method on concrete type
        let result = check_source(
            r#"
            trait Greet { fn greet(&self) -> String; }
            struct Dog { name: String }
            impl Greet for Dog {
                fn greet(&self) -> String { self.name }
            }
            fn main() {
                let d = Dog { name: "Rex" };
                d.greet();
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn trait_bound_generic_fn() {
        let result = check_source(
            r#"
            trait Greet { fn greet(&self) -> String; }
            struct Dog { name: String }
            impl Greet for Dog {
                fn greet(&self) -> String { self.name }
            }
            fn say<T: Greet>(x: T) -> String { x.greet() }
            fn main() {
                say(Dog { name: "Rex" });
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn effects_mismatch_direction() {
        let result = check_source(
            r#"
            trait Safe { fn act(&self); }
            struct X {}
            impl Safe for X {
                fn act(&self) throws {}
            }
            fn main() {}
        "#,
        );
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("effects mismatch"), "got: {}", msg);
    }

    // ── Map<K,V> type checking ─────────────────────────────────────────

    #[test]
    fn map_new_and_insert() {
        let result = check_source(
            r#"
            fn main() {
                var m = Map::new();
                m.insert("key", 42);
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn map_get_returns_option() {
        let result = check_source(
            r#"
            fn main() {
                var m = Map::new();
                m.insert("key", 42);
                let v = m.get("key");
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn map_contains_key_returns_bool() {
        let result = check_source(
            r#"
            fn main() -> bool {
                var m = Map::new();
                m.insert("key", 42);
                m.contains_key("key")
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    // ── Set<T> type checking ───────────────────────────────────────────

    #[test]
    fn set_new_and_insert() {
        let result = check_source(
            r#"
            fn main() -> bool {
                var s = Set::new();
                s.insert(1);
                s.contains(1)
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn set_contains_returns_bool() {
        let result = check_source(
            r#"
            fn main() -> bool {
                var s = Set::new();
                s.insert("hello");
                s.contains("hello")
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    // ── Bound enforcement ──────────────────────────────────────────────

    #[test]
    fn map_rejects_f64_key() {
        let result = check_source(
            r#"
            fn main() {
                var m = Map::new();
                m.insert(3.14, "x");
            }
        "#,
        );
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("does not implement"), "got: {}", msg);
    }

    #[test]
    fn map_accepts_string_key() {
        let result = check_source(
            r#"
            fn main() {
                var m = Map::new();
                m.insert("hi", 42);
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn set_rejects_f64() {
        let result = check_source(
            r#"
            fn main() {
                var s = Set::new();
                s.insert(3.14);
            }
        "#,
        );
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("does not implement"), "got: {}", msg);
    }

    // ── For-in typing ──────────────────────────────────────────────────

    #[test]
    fn for_in_set_element_type() {
        let result = check_source(
            r#"
            fn main() -> i32 {
                var s = Set::new();
                s.insert(10);
                var sum = 0;
                for x in s {
                    sum = sum + x;
                }
                sum
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    // ── Edge cases ─────────────────────────────────────────────────────

    #[test]
    fn map_type_inference_from_insert() {
        // Inserting String key and i32 value should infer Map<String, i32>
        let result = check_source(
            r#"
            fn main() {
                var m = Map::new();
                m.insert("k", 42);
                let v = m.get("k");
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn map_nested_collection() {
        let result = check_source(
            r#"
            fn main() {
                var m = Map::new();
                var v = Vec::new();
                v.push(1);
                m.insert("nums", v);
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    // ── Ord trait tests ─────────────────────────────────────────────

    #[test]
    fn ord_bound_i32() {
        let result = check_source(
            r#"
            fn sorted<T: Ord>(x: T) {}
            fn main() { sorted(42); }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn ord_bound_string() {
        let result = check_source(
            r#"
            fn sorted<T: Ord>(x: T) {}
            fn main() { sorted("hello"); }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn ord_rejects_bool() {
        let result = check_source(
            r#"
            fn sorted<T: Ord>(x: T) {}
            fn main() { sorted(true); }
        "#,
        );
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("does not implement"), "got: {}", msg);
    }

    #[test]
    fn orphan_rule_ord() {
        let result = check_source(
            r#"
            impl Ord for i32 {}
            fn main() {}
        "#,
        );
        assert!(result.has_errors());
        let msgs: Vec<String> = result
            .diagnostics
            .iter()
            .map(|d| super::display_diagnostic(d))
            .collect();
        assert!(
            msgs.iter()
                .any(|m| m.contains("orphan impl") || m.contains("duplicate impl")),
            "expected orphan or duplicate impl error, got: {:?}",
            msgs
        );
    }

    // ── Default trait tests ─────────────────────────────────────────

    #[test]
    fn default_bound_i32() {
        // Test Default bound via argument inference (turbofish not supported)
        let result = check_source(
            r#"
            fn make<T: Default>(x: T) {}
            fn main() { make(42); }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn orphan_rule_default() {
        let result = check_source(
            r#"
            impl Default for i32 { fn default() -> i32 { 0 } }
            fn main() {}
        "#,
        );
        assert!(result.has_errors());
        let msgs: Vec<String> = result
            .diagnostics
            .iter()
            .map(|d| super::display_diagnostic(d))
            .collect();
        assert!(
            msgs.iter()
                .any(|m| m.contains("orphan impl") || m.contains("duplicate impl")),
            "expected orphan or duplicate impl error, got: {:?}",
            msgs
        );
    }

    #[test]
    fn default_static_call_type_checks() {
        let result = check_source(
            r#"
            fn main() {
                let x: i32 = i32::default();
                let y: bool = bool::default();
                let s: String = String::default();
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    // ── Derive system tests ──────────────────────────────────────────────

    #[test]
    fn clone_on_primitives() {
        let result = check_source(
            r#"
            fn main() {
                let x: i32 = 42;
                let y = x.clone();
                let s: String = "hello";
                let s2 = s.clone();
                let b: bool = true;
                let b2 = b.clone();
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn clone_on_struct_l0() {
        let result = check_source(
            r#"
            struct Point { x: i32, y: i32 }
            fn main() {
                let p = Point { x: 1, y: 2 };
                let p2 = p.clone();
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn clone_returns_same_type() {
        // .clone() should return the same type as the receiver
        let result = check_source(
            r#"
            struct Point { x: i32, y: i32 }
            fn take_point(p: Point) {}
            fn main() {
                let p = Point { x: 1, y: 2 };
                take_point(p.clone());
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn clone_no_args() {
        // .clone() should not accept arguments
        let result = check_source(
            r#"
            fn main() {
                let x: i32 = 42;
                let y = x.clone(1);
            }
        "#,
        );
        // clone with args should fall through to normal method resolution and fail
        assert!(result.has_errors());
    }

    #[test]
    fn struct_all_primitive_as_eq_hash() {
        // Struct with all-primitive fields satisfies Eq+Hash via auto-derive
        let result = check_source(
            r#"
            struct Key { a: i32, b: String }
            fn needs_eq_hash<T: Eq + Hash>(x: T) {}
            fn main() {
                needs_eq_hash(Key { a: 1, b: "hi" });
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn struct_f64_field_not_hashable() {
        // Use a function with explicit Hash bound to force the check
        let result = check_source(
            r#"
            struct BadKey { x: f64 }
            fn needs_hash<T: Hash>(x: T) {}
            fn main() {
                needs_hash(BadKey { x: 1.0 });
            }
        "#,
        );
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("does not implement"), "got: {}", msg);
        assert!(msg.contains("Hash"), "got: {}", msg);
    }

    #[test]
    fn struct_f64_field_hash_reason() {
        let result = check_source(
            r#"
            struct BadKey { score: f64 }
            fn needs_hash<T: Hash>(x: T) {}
            fn main() {
                needs_hash(BadKey { score: 1.0 });
            }
        "#,
        );
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(
            msg.contains("field `score`") && msg.contains("f64"),
            "expected field-level reason, got: {}",
            msg
        );
    }

    #[test]
    fn nested_struct_derives_eq() {
        let result = check_source(
            r#"
            struct Inner { val: i32 }
            struct Outer { inner: Inner }
            fn needs_eq<T: Eq>(x: T) {}
            fn main() {
                needs_eq(Outer { inner: Inner { val: 1 } });
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn enum_derives_eq() {
        let result = check_source(
            r#"
            enum Color { Red, Green, Blue }
            fn needs_eq<T: Eq>(x: T) {}
            fn main() {
                needs_eq(Color::Red);
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn enum_no_default() {
        let result = check_source(
            r#"
            enum Dir { Up, Down }
            fn needs_default<T: Default>(x: T) {}
            fn main() {
                needs_default(Dir::Up);
            }
        "#,
        );
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("Default"), "got: {}", msg);
    }

    #[test]
    fn generic_struct_eq_hash() {
        let result = check_source(
            r#"
            struct Wrapper<T> { inner: T }
            fn needs_eq_hash<T: Eq + Hash>(x: T) {}
            fn main() {
                needs_eq_hash(Wrapper { inner: 42 });
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn vec_of_struct_derives() {
        let result = check_source(
            r#"
            struct Item { id: i32 }
            fn needs_eq<T: Eq>(x: T) {}
            fn main() {
                let v: Vec<Item> = Vec::new();
                needs_eq(v);
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn clone_on_collections() {
        let result = check_source(
            r#"
            fn main() {
                let v: Vec<i32> = Vec::new();
                let v2 = v.clone();
                let m: Map<String, i32> = Map::new();
                let m2 = m.clone();
                let s: Set<i32> = Set::new();
                let s2 = s.clone();
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn closure_not_cloneable() {
        let result = check_source(
            r#"
            fn needs_clone<T: Clone>(x: T) {}
            fn main() {
                let f = || 42;
                needs_clone(f);
            }
        "#,
        );
        assert!(result.has_errors());
    }

    #[test]
    fn unknown_derive_trait() {
        let result = check_source(
            r#"
            #[derive(Foo)]
            struct X { val: i32 }
            fn main() {}
        "#,
        );
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(
            msg.contains("unknown derive trait") && msg.contains("Foo"),
            "got: {}",
            msg
        );
    }

    #[test]
    fn unit_struct_derives_everything() {
        let result = check_source(
            r#"
            struct Unit {}
            fn needs_eq<T: Eq>(x: T) {}
            fn needs_hash<T: Hash>(x: T) {}
            fn needs_clone<T: Clone>(x: T) {}
            fn main() {
                needs_eq(Unit {});
                needs_hash(Unit {});
                needs_clone(Unit {});
            }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn enum_default_reason() {
        let result = check_source(
            r#"
            enum Dir { Up, Down }
            fn needs_default<T: Default>(x: T) {}
            fn main() { needs_default(Dir::Up); }
        "#,
        );
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(
            msg.contains("enums cannot derive `Default`"),
            "got: {}",
            msg
        );
    }

    // ── Derived Default synthesis tests ────────────────────────────────

    #[test]
    fn struct_default_fn_sig_registered() {
        let result = check_source(
            r#"
            #[derive(Default)]
            struct Point { x: i32, y: i32 }
            fn main() { let _p = Point::default(); }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn struct_default_l1_with_derive_works() {
        let result = check_source(
            r#"
            level L1;
            #[derive(Default)]
            pub struct Config { count: i32, name: String }
            pub fn main() -> i32 { let c = Config::default(); c.count }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn struct_default_field_no_default() {
        // Enums cannot derive Default, so a struct containing one also can't
        let result = check_source(
            r#"
            enum Dir { Up, Down }
            #[derive(Default)]
            struct Bad { dir: Dir }
            fn main() {}
        "#,
        );
        assert!(result.has_errors());
    }

    // ── Field visibility tests ──────────────────────────────────────────

    mod field_visibility {
        use std::fs;
        use std::path::PathBuf;

        fn setup_temp_dir(name: &str) -> PathBuf {
            let dir = std::env::temp_dir().join(format!("alloy_field_vis_{}", name));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).unwrap();
            dir
        }

        fn check_tree(dir: &PathBuf) -> super::TypeCheckResult {
            let main_path = dir.join("main.aly");
            let tree = crate::driver::ModuleTree::build(&main_path).unwrap();
            let module = crate::driver::flatten_modules(&tree);
            let resolved = crate::resolve::resolve_tree(&tree);
            assert!(
                !resolved.has_errors(),
                "resolve errors: {:?}",
                resolved.diagnostics
            );
            super::check(&module, &resolved)
        }

        fn has_private_field_error(result: &super::TypeCheckResult) -> bool {
            result
                .diagnostics
                .iter()
                .any(|d| matches!(&d.kind, super::TypeDiagnosticKind::PrivateField { .. }))
        }

        #[test]
        fn l0_all_fields_accessible_cross_module() {
            let dir = setup_temp_dir("l0_cross_module");
            fs::write(
                dir.join("main.aly"),
                "use geom::Point;\nfn main() { let p = Point { x: 1, y: 2 }; let _ = p.x; }",
            )
            .unwrap();
            fs::write(dir.join("geom.aly"), "pub struct Point { x: i32, y: i32 }").unwrap();
            let result = check_tree(&dir);
            assert!(
                !has_private_field_error(&result),
                "L0 should allow all field access, errors: {:?}",
                result.diagnostics
            );
            let _ = fs::remove_dir_all(&dir);
        }

        #[test]
        fn l1_private_field_read_rejected_cross_module() {
            let dir = setup_temp_dir("l1_private_read");
            fs::write(
                dir.join("main.aly"),
                "use geom::Point;\nfn main() -> i32 { let p = Point { x: 1 }; p.x }",
            )
            .unwrap();
            fs::write(
                dir.join("geom.aly"),
                "level L1;\npub struct Point { x: i32 }",
            )
            .unwrap();
            let result = check_tree(&dir);
            assert!(
                has_private_field_error(&result),
                "L1 should reject private field access, errors: {:?}",
                result.diagnostics
            );
            let _ = fs::remove_dir_all(&dir);
        }

        #[test]
        fn l1_pub_field_read_allowed_cross_module() {
            let dir = setup_temp_dir("l1_pub_read");
            fs::write(
                dir.join("main.aly"),
                "use geom::Point;\nfn main() -> i32 { let p = Point { x: 1 }; p.x }",
            )
            .unwrap();
            fs::write(
                dir.join("geom.aly"),
                "level L1;\npub struct Point { pub x: i32 }",
            )
            .unwrap();
            let result = check_tree(&dir);
            assert!(
                !has_private_field_error(&result),
                "L1 pub field should be accessible, errors: {:?}",
                result.diagnostics
            );
            let _ = fs::remove_dir_all(&dir);
        }

        #[test]
        fn l1_same_module_private_field_accessible() {
            let dir = setup_temp_dir("l1_same_module");
            fs::write(
                dir.join("main.aly"),
                "level L1;\npub struct Point { x: i32 }\npub fn f() -> i32 { let p = Point { x: 1 }; p.x }",
            )
            .unwrap();
            let result = check_tree(&dir);
            assert!(
                !has_private_field_error(&result),
                "same-module access should always work, errors: {:?}",
                result.diagnostics
            );
            let _ = fs::remove_dir_all(&dir);
        }

        #[test]
        fn l1_struct_literal_private_field_rejected() {
            let dir = setup_temp_dir("l1_literal_private");
            fs::write(
                dir.join("main.aly"),
                "use geom::Point;\nfn main() { let _ = Point { x: 1 }; }",
            )
            .unwrap();
            fs::write(
                dir.join("geom.aly"),
                "level L1;\npub struct Point { x: i32 }",
            )
            .unwrap();
            let result = check_tree(&dir);
            assert!(
                has_private_field_error(&result),
                "L1 struct literal with private field should be rejected, errors: {:?}",
                result.diagnostics
            );
            let _ = fs::remove_dir_all(&dir);
        }

        #[test]
        fn l1_mixed_visibility() {
            let dir = setup_temp_dir("l1_mixed_vis");
            fs::write(
                dir.join("main.aly"),
                "use geom::Point;\nfn main() -> i32 { let p = Point { x: 1, y: 2 }; p.x }",
            )
            .unwrap();
            fs::write(
                dir.join("geom.aly"),
                "level L1;\npub struct Point { pub x: i32, y: i32 }",
            )
            .unwrap();
            let result = check_tree(&dir);
            // Should get PrivateField for y (in literal) but x should be fine
            let private_errors: Vec<_> = result
                .diagnostics
                .iter()
                .filter(|d| matches!(&d.kind, super::TypeDiagnosticKind::PrivateField { .. }))
                .collect();
            assert_eq!(
                private_errors.len(),
                1,
                "should have exactly 1 PrivateField error for y, got: {:?}",
                private_errors
            );
            let msg = super::display_diagnostic(private_errors[0]);
            assert!(
                msg.contains("y"),
                "error should be about field y, got: {}",
                msg
            );
            let _ = fs::remove_dir_all(&dir);
        }

        #[test]
        fn l1_pattern_match_private_field_rejected() {
            let dir = setup_temp_dir("l1_pattern_private");
            fs::write(
                dir.join("main.aly"),
                "use geom::Point;\nfn f(p: Point) { let Point { x } = p; }",
            )
            .unwrap();
            fs::write(
                dir.join("geom.aly"),
                "level L1;\npub struct Point { x: i32 }",
            )
            .unwrap();
            let result = check_tree(&dir);
            assert!(
                has_private_field_error(&result),
                "L1 pattern match on private field should be rejected, errors: {:?}",
                result.diagnostics
            );
            let _ = fs::remove_dir_all(&dir);
        }

        #[test]
        fn l1_impl_method_accesses_own_private_fields() {
            // Test that impl methods in the same module can access private fields
            let dir = setup_temp_dir("l1_impl_self");
            fs::write(
                dir.join("main.aly"),
                r#"level L1;
pub struct Point { x: i32 }
impl Point {
    pub fn get_x(self) -> i32 { self.x }
}
pub fn main() -> i32 {
    let p = Point { x: 42 };
    p.get_x()
}"#,
            )
            .unwrap();
            let result = check_tree(&dir);
            assert!(
                !has_private_field_error(&result),
                "impl methods should access own private fields, errors: {:?}",
                result.diagnostics
            );
            let _ = fs::remove_dir_all(&dir);
        }
    }

    // ── Deferred field inference ────────────────────────────────────────

    #[test]
    fn deferred_field_access_single_call() {
        let result = check_source(
            "struct User { name: String, age: String }\n\
             fn f(x) { x.age }\n\
             fn main() { f(User { name: \"a\", age: \"30\" }) }",
        );
        assert!(
            !result.has_errors(),
            "deferred field should resolve after call-site unification, errors: {:?}",
            result.diagnostics
        );
    }

    #[test]
    fn deferred_field_unknown_field() {
        let result = check_source(
            "struct User { age: String }\n\
             fn f(x) { x.nonexistent }\n\
             fn main() { f(User { age: \"30\" }) }",
        );
        assert!(result.has_errors());
        assert!(
            result.diagnostics.iter().any(|d| matches!(
                &d.kind,
                TypeDiagnosticKind::UnknownField { ty, field }
                    if ty == "User" && field == "nonexistent"
            )),
            "should emit UnknownField with concrete type User, got: {:?}",
            result.diagnostics
        );
    }

    #[test]
    fn deferred_field_still_ambiguous() {
        let result = check_source(
            "fn f(x) { x.age }\n\
             fn main() { }",
        );
        assert!(result.has_errors());
        assert!(
            result
                .diagnostics
                .iter()
                .any(|d| matches!(d.kind, TypeDiagnosticKind::CannotInfer)),
            "uncalled fn with field access on TypeVar should emit CannotInfer, got: {:?}",
            result.diagnostics
        );
    }

    #[test]
    fn deferred_field_chain() {
        // x.age is deferred, then i32::parse takes it (unifies with String)
        let result = check_source(
            "struct User { name: String, age: String }\n\
             fn parse(u) { let age = i32::parse(u.age); }\n\
             fn main() { parse(User { name: \"John\", age: \"12\" }) }",
        );
        assert!(
            !result.has_errors(),
            "deferred field chain should work, errors: {:?}",
            result.diagnostics
        );
    }

    #[test]
    fn deferred_field_nested() {
        // x resolves to Outer, x.inner is Inner, x.inner.value is i32
        let result = check_source(
            "struct Inner { value: i32 }\n\
             struct Outer { inner: Inner }\n\
             fn f(x) { x.inner.value }\n\
             fn main() { f(Outer { inner: Inner { value: 42 } }) }",
        );
        assert!(
            !result.has_errors(),
            "nested deferred field access should resolve, errors: {:?}",
            result.diagnostics
        );
    }

    #[test]
    fn deferred_field_generic_struct() {
        let result = check_source(
            "struct Wrapper<T> { inner: T }\n\
             fn f(w) { w.inner }\n\
             fn main() { f(Wrapper { inner: 42 }) }",
        );
        assert!(
            !result.has_errors(),
            "deferred field on generic struct should resolve, errors: {:?}",
            result.diagnostics
        );
    }

    #[test]
    fn deferred_field_multiple_fields_same_param() {
        let result = check_source(
            "struct User { name: String, age: String }\n\
             fn f(u) { u.name; u.age }\n\
             fn main() { f(User { name: \"a\", age: \"b\" }) }",
        );
        assert!(
            !result.has_errors(),
            "multiple fields on same deferred param should resolve, errors: {:?}",
            result.diagnostics
        );
    }

    // ── Immutability enforcement tests ──────────────────────────────

    #[test]
    fn let_reassign_rejected() {
        let result = check_source("fn f() { let x = 1; x = 2; }");
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(
            msg.contains("cannot mutate immutable binding `x`"),
            "got: {}",
            msg
        );
    }

    #[test]
    fn let_field_assign_rejected() {
        let result = check_source(
            "struct S { x: i32 }\n\
             fn f() { let s = S { x: 1 }; s.x = 2; }",
        );
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(
            msg.contains("cannot mutate immutable binding `s`"),
            "got: {}",
            msg
        );
    }

    #[test]
    fn let_vec_push_rejected() {
        let result = check_source("fn f() { let v = Vec::new(); v.push(1); }");
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(
            msg.contains("cannot mutate immutable binding `v`"),
            "got: {}",
            msg
        );
    }

    #[test]
    fn let_chained_field_method_rejected() {
        let result = check_source(
            "struct S { f: Vec<i32> }\n\
             fn f() { let s = S { f: Vec::new() }; s.f.push(1); }",
        );
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(
            msg.contains("cannot mutate immutable binding `s`"),
            "got: {}",
            msg
        );
    }

    #[test]
    fn var_reassign_ok() {
        let result = check_source("fn f() { var x = 1; x = 2; }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn var_vec_push_ok() {
        let result = check_source("fn f() { var v = Vec::new(); v.push(1); }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn let_vec_len_ok() {
        let result = check_source("fn f() -> i32 { let v = Vec::new(); v.len() }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn param_reassign_rejected() {
        let result = check_source("fn f(x: i32) { x = 2; }");
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(
            msg.contains("cannot mutate immutable binding `x`"),
            "got: {}",
            msg
        );
    }

    #[test]
    fn let_assign_op_rejected() {
        let result = check_source("fn f() { let x = 1; x += 2; }");
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(
            msg.contains("cannot mutate immutable binding `x`"),
            "got: {}",
            msg
        );
    }

    #[test]
    fn let_index_assign_rejected() {
        let result = check_source("fn f() { let v = Vec::new(); v.push(1); }");
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(
            msg.contains("cannot mutate immutable binding `v`"),
            "got: {}",
            msg
        );
    }

    // ── Parse function type tests ──────────────────────────────────

    #[test]
    fn i64_parse_type() {
        let result = check_source(r#"fn main() -> bool { i64::parse("1").is_ok() }"#);
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn f64_parse_type() {
        let result = check_source(r#"fn main() -> bool { f64::parse("1.0").is_ok() }"#);
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn f32_parse_type() {
        let result = check_source(r#"fn main() -> bool { f32::parse("1.0").is_ok() }"#);
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn bool_parse_type() {
        let result = check_source(r#"fn main() -> bool { bool::parse("true").is_ok() }"#);
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn parse_error_type_annotation() {
        let result =
            check_source(r#"fn main() { let e: ParseError = ParseError::InvalidInteger("x"); }"#);
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    // ── Result + throws mixing forbidden ───────────────────────────

    #[test]
    fn raise_in_result_fn_error() {
        let result = check_source(r#"fn f() -> Result<i32, String> { raise "bad" }"#);
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("cannot use 'raise'"), "got: {}", msg);
    }

    #[test]
    fn throws_on_result_fn_error() {
        let result = check_source("fn f() -> Result<i32, String> throws { Ok(1) }");
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("cannot also declare 'throws'"), "got: {}", msg);
    }

    #[test]
    fn raise_in_non_result_fn_ok() {
        let result = check_source("fn f() { raise 42 }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn raise_in_try_in_result_fn_ok() {
        let result =
            check_source("fn f() -> Result<i32, String> { let r = try { raise \"bad\" }; r }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn question_mark_in_result_fn_types_ok() {
        let result = check_source(
            "fn f() -> Result<i32, String> { let r: Result<i32, String> = Ok(1); Ok(r?) }",
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn question_mark_in_throws_fn_error() {
        let result = check_source("fn f() throws { let r: Result<i32, String> = Ok(1); r? }");
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(
            msg.contains("can only be used in a function returning"),
            "got: {}",
            msg
        );
    }

    #[test]
    fn question_mark_in_plain_fn_error() {
        let result = check_source("fn f() -> i32 { let r: Result<i32, String> = Ok(1); r? }");
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(
            msg.contains("can only be used in a function returning"),
            "got: {}",
            msg
        );
    }

    #[test]
    fn throw_method_in_throws_fn_ok() {
        let result =
            check_source("fn f() throws { let r: Result<i32, String> = Err(\"bad\"); r.throw() }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    // ── IntVar → float promotion ────────────────────────────────────────

    #[test]
    fn intvar_promoted_to_f64_via_compound_assign() {
        let result = check_source("fn f() { var x = 1; x *= 2.0; }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn intvar_bound_to_f64_annotation() {
        let result = check_source("fn f() { let x: f64 = 1; }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn intvar_from_argument_to_f64_param() {
        let result = check_source("fn g(x: f64) -> f64 { x } fn f() -> f64 { g(1) }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    // ── Cast validation ────────────────────────────────────────────────

    #[test]
    fn cast_i32_to_i64_ok() {
        let result = check_source("fn f() -> i64 { let x: i32 = 5; x as i64 }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn cast_i32_to_f64_ok() {
        let result = check_source("fn f() -> f64 { let x: i32 = 5; x as f64 }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn cast_f32_to_f64_ok() {
        let result = check_source("fn f() -> f64 { let x: f32 = 1.0; x as f64 }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn cast_intvar_literal_ok() {
        let result = check_source("fn f() -> f64 { 5 as f64 }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn cast_same_type_noop() {
        let result = check_source("fn f() -> i32 { let x: i32 = 5; x as i32 }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn cast_f64_to_i32_rejected() {
        let result = check_source("fn f() { let x: f64 = 1.0; x as i32; }");
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("use .floor()"), "got: {}", msg);
    }

    #[test]
    fn cast_f64_to_i64_rejected() {
        let result = check_source("fn f() { let x: f64 = 1.0; x as i64; }");
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("use .floor()"), "got: {}", msg);
    }

    #[test]
    fn cast_i64_to_i32_rejected() {
        let result = check_source("fn f() { let x: i64 = 5; x as i32; }");
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("widening numeric casts"), "got: {}", msg);
    }

    #[test]
    fn cast_f64_to_f32_rejected() {
        let result = check_source("fn f() { let x: f64 = 1.0; x as f32; }");
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("widening numeric casts"), "got: {}", msg);
    }

    #[test]
    fn cast_bool_to_i32_rejected() {
        let result = check_source("fn f() { true as i32; }");
        assert!(result.has_errors());
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("widening numeric casts"), "got: {}", msg);
    }

    // ── Eq/Ord trait bound checking on comparison operators ──────────

    #[test]
    fn eq_on_struct_without_derive_l1_rejected() {
        let result = check_source(
            r#"
            level L1;
            pub struct Point { pub x: i32, pub y: i32 }
            pub fn f(a: Point, b: Point) -> bool { a == b }
        "#,
        );
        assert!(result.has_errors(), "expected error for == without Eq");
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("Eq"), "got: {}", msg);
    }

    #[test]
    fn eq_on_struct_with_derive_l1_ok() {
        let result = check_source(
            r#"
            level L1;
            #[derive(Eq)]
            pub struct Point { pub x: i32, pub y: i32 }
            pub fn f(a: Point, b: Point) -> bool { a == b }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn eq_on_struct_l0_auto_derives() {
        let result = check_source(
            r#"
            struct Point { x: i32, y: i32 }
            fn f(a: Point, b: Point) -> bool { a == b }
        "#,
        );
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }

    #[test]
    fn ord_on_struct_without_derive_rejected() {
        let result = check_source(
            r#"
            level L1;
            #[derive(Eq)]
            pub struct Point { pub x: i32, pub y: i32 }
            pub fn f(a: Point, b: Point) -> bool { a < b }
        "#,
        );
        assert!(result.has_errors(), "expected error for < without Ord");
        let msg = super::display_diagnostic(&result.diagnostics[0]);
        assert!(msg.contains("Ord"), "got: {}", msg);
    }

    #[test]
    fn ne_on_primitives_ok() {
        let result = check_source("fn f() -> bool { 1 != 2 }");
        assert!(!result.has_errors(), "errors: {:?}", result.diagnostics);
    }
}
