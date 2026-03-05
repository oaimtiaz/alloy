use std::collections::HashMap;

use crate::resolve::DefId;

/// Central registry for all stdlib functions and methods.
/// Constructed once in the resolver, shared with type checker and interpreter.
pub struct BuiltinRegistry {
    /// Free functions: "print" → DefId, "println" → DefId, "Vec::new" → DefId
    pub functions: HashMap<&'static str, DefId>,
    /// Methods keyed by (type_name, method_name) → DefId
    pub methods: HashMap<(&'static str, &'static str), DefId>,
    /// Generic param DefId for Vec<T>'s T
    pub vec_t_param: DefId,
    /// DefId for the Vec type name (for resolve_named_type)
    pub vec_type: DefId,
    /// Reverse map: DefId → (type_name, method_name) for interpreter dispatch
    pub method_names: HashMap<DefId, (&'static str, &'static str)>,

    // ── Result<T, E> ──
    pub result_type: DefId,
    pub result_ok: DefId,
    pub result_err: DefId,
    pub result_t_param: DefId,
    pub result_e_param: DefId,

    // ── Option<T> ──
    pub option_type: DefId,
    pub option_some: DefId,
    pub option_none: DefId,
    pub option_t_param: DefId,

    // ── Shared generic param for combinator output types ──
    pub combinator_u_param: DefId,

    // ── Map<K, V> ──
    pub map_type: DefId,
    pub map_k_param: DefId,
    pub map_v_param: DefId,

    // ── Range ──
    pub range_type: DefId,

    // ── Set<T> ──
    pub set_type: DefId,
    pub set_t_param: DefId,

    // ── Builtin traits ──
    pub eq_trait: DefId,
    pub hash_trait: DefId,
    pub ord_trait: DefId,
    pub default_trait: DefId,
    pub clone_trait: DefId,
    pub copy_trait: DefId,

    // ── Default / Clone methods (dispatched by DefId, not method_names) ──
    pub default_method: DefId,
    pub clone_method: DefId,

    // ── ParseError ──
    pub parse_error_type: DefId,
    pub parse_error_invalid_integer: DefId,
    pub parse_error_invalid_float: DefId,
    pub parse_error_invalid_bool: DefId,

    // ── IoError ──
    pub io_error_type: DefId,
    pub io_error_stdin_read_failed: DefId,
}

impl BuiltinRegistry {
    pub fn new(mut alloc: impl FnMut() -> DefId) -> Self {
        let mut functions = HashMap::new();
        let mut methods = HashMap::new();
        let mut method_names = HashMap::new();

        functions.insert("print", alloc());
        functions.insert("println", alloc());
        functions.insert("panic", alloc());
        functions.insert("input", alloc());

        let vec_type = alloc();
        let vec_t_param = alloc();
        functions.insert("Vec::new", alloc());
        functions.insert("i32::parse", alloc());

        let parse_error_type = alloc();
        let parse_error_invalid_integer = alloc();
        let parse_error_invalid_float = alloc();
        let parse_error_invalid_bool = alloc();

        let io_error_type = alloc();
        let io_error_stdin_read_failed = alloc();

        functions.insert("i64::parse", alloc());
        functions.insert("f32::parse", alloc());
        functions.insert("f64::parse", alloc());
        functions.insert("bool::parse", alloc());

        let result_type = alloc();
        let result_ok = alloc();
        let result_err = alloc();
        let result_t_param = alloc();
        let result_e_param = alloc();

        let option_type = alloc();
        let option_some = alloc();
        let option_none = alloc();
        let option_t_param = alloc();

        let combinator_u_param = alloc();

        let range_type = alloc();

        let map_type = alloc();
        let map_k_param = alloc();
        let map_v_param = alloc();
        functions.insert("Map::new", alloc());

        let set_type = alloc();
        let set_t_param = alloc();
        functions.insert("Set::new", alloc());

        let eq_trait = alloc();
        let hash_trait = alloc();
        let ord_trait = alloc();
        let default_trait = alloc();
        let default_method = alloc();
        let clone_trait = alloc();
        let clone_method = alloc();
        let copy_trait = alloc();

        functions.insert("i32::default", alloc());
        functions.insert("i64::default", alloc());
        functions.insert("f32::default", alloc());
        functions.insert("f64::default", alloc());
        functions.insert("bool::default", alloc());
        functions.insert("char::default", alloc());
        functions.insert("String::default", alloc());

        let str_methods: &[(&str, &str)] = &[
            ("String", "len"),
            ("String", "is_empty"),
            ("String", "contains"),
            ("String", "to_uppercase"),
            ("String", "to_lowercase"),
            ("String", "trim"),
            ("String", "to_string"),
            ("String", "split"),
            ("String", "chars"),
        ];

        let i32_methods: &[(&str, &str)] = &[
            ("i32", "to_string"),
            ("i32", "abs"),
            ("i32", "min"),
            ("i32", "max"),
        ];

        let i64_methods: &[(&str, &str)] = &[("i64", "to_string"), ("i64", "abs")];

        let f64_methods: &[(&str, &str)] = &[
            ("f64", "to_string"),
            ("f64", "abs"),
            ("f64", "min"),
            ("f64", "max"),
            ("f64", "exact_eq"),
            ("f64", "approx_eq"),
            ("f64", "floor"),
            ("f64", "ceil"),
            ("f64", "round"),
            ("f64", "trunc"),
        ];

        let f32_methods: &[(&str, &str)] = &[
            ("f32", "to_string"),
            ("f32", "abs"),
            ("f32", "min"),
            ("f32", "max"),
            ("f32", "exact_eq"),
            ("f32", "approx_eq"),
            ("f32", "floor"),
            ("f32", "ceil"),
            ("f32", "round"),
            ("f32", "trunc"),
        ];

        let bool_methods: &[(&str, &str)] = &[("bool", "to_string")];

        let char_methods: &[(&str, &str)] = &[("char", "to_string")];

        let vec_methods: &[(&str, &str)] = &[
            ("Vec", "push"),
            ("Vec", "pop"),
            ("Vec", "len"),
            ("Vec", "is_empty"),
            ("Vec", "get"),
        ];

        let result_methods: &[(&str, &str)] = &[
            ("Result", "unwrap"),
            ("Result", "is_ok"),
            ("Result", "is_err"),
            ("Result", "unwrap_or"),
            ("Result", "ok"),
            ("Result", "err"),
            ("Result", "map"),
            ("Result", "and_then"),
            ("Result", "unwrap_or_else"),
            ("Result", "map_err"),
            ("Result", "throw"),
        ];

        let option_methods: &[(&str, &str)] = &[
            ("Option", "unwrap"),
            ("Option", "is_some"),
            ("Option", "is_none"),
            ("Option", "unwrap_or"),
            ("Option", "ok_or"),
            ("Option", "map"),
            ("Option", "and_then"),
            ("Option", "unwrap_or_else"),
            ("Option", "ok_or_else"),
            ("Option", "throw"),
        ];

        let map_methods: &[(&str, &str)] = &[
            ("Map", "insert"),
            ("Map", "get"),
            ("Map", "contains_key"),
            ("Map", "remove"),
            ("Map", "len"),
            ("Map", "is_empty"),
        ];

        let set_methods: &[(&str, &str)] = &[
            ("Set", "insert"),
            ("Set", "remove"),
            ("Set", "contains"),
            ("Set", "len"),
            ("Set", "is_empty"),
        ];

        let parse_error_methods: &[(&str, &str)] = &[("ParseError", "to_string")];

        let io_error_methods: &[(&str, &str)] = &[("IoError", "to_string")];

        let all_methods: &[&[(&str, &str)]] = &[
            str_methods,
            i32_methods,
            i64_methods,
            f64_methods,
            f32_methods,
            bool_methods,
            char_methods,
            vec_methods,
            result_methods,
            option_methods,
            map_methods,
            set_methods,
            parse_error_methods,
            io_error_methods,
        ];
        for group in all_methods {
            for &(type_name, method_name) in *group {
                let def_id = alloc();
                methods.insert((type_name, method_name), def_id);
                method_names.insert(def_id, (type_name, method_name));
            }
        }

        BuiltinRegistry {
            functions,
            methods,
            vec_t_param,
            vec_type,
            method_names,
            result_type,
            result_ok,
            result_err,
            result_t_param,
            result_e_param,
            option_type,
            option_some,
            option_none,
            option_t_param,
            combinator_u_param,
            range_type,
            map_type,
            map_k_param,
            map_v_param,
            set_type,
            set_t_param,
            eq_trait,
            hash_trait,
            ord_trait,
            default_trait,
            default_method,
            clone_trait,
            clone_method,
            copy_trait,
            parse_error_type,
            parse_error_invalid_integer,
            parse_error_invalid_float,
            parse_error_invalid_bool,
            io_error_type,
            io_error_stdin_read_failed,
        }
    }

    /// Check if a DefId is a stdlib function or method.
    pub fn is_builtin(&self, def_id: DefId) -> bool {
        self.functions.values().any(|&d| d == def_id) || self.method_names.contains_key(&def_id)
    }
}
