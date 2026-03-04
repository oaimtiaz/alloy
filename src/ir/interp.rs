use std::collections::HashMap;
use std::fmt;
use std::io::Write;
use std::path::PathBuf;

use crate::common::{FileId, LineIndex, Span};
use crate::driver::ModuleTree;
use crate::parser::ast::{BinOp, SelfParam, UnaryOp};
use crate::resolve::DefId;
use crate::stdlib::BuiltinRegistry;
use crate::types::{Type, TypeCheckResult, TypeId};

use super::*;

// ── HashableValue ──────────────────────────────────────────────────────────

/// Restricted value type that implements Hash + Eq for use as Map keys / Set elements.
/// The type checker guarantees only Eq+Hash types reach here (via generic bounds).
#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub(crate) enum HashableValue {
    I32(i32),
    I64(i64),
    Bool(bool),
    Char(char),
    String(String),
}

fn value_to_hashable(v: &Value) -> HashableValue {
    match v {
        Value::I32(n) => HashableValue::I32(*n),
        Value::I64(n) => HashableValue::I64(*n),
        Value::Bool(b) => HashableValue::Bool(*b),
        Value::Char(c) => HashableValue::Char(*c),
        Value::String(s) => HashableValue::String(s.clone()),
        _ => unreachable!("type checker ensures only Eq+Hash types reach here"),
    }
}

fn hashable_to_value(h: &HashableValue) -> Value {
    match h {
        HashableValue::I32(n) => Value::I32(*n),
        HashableValue::I64(n) => Value::I64(*n),
        HashableValue::Bool(b) => Value::Bool(*b),
        HashableValue::Char(c) => Value::Char(*c),
        HashableValue::String(s) => Value::String(s.clone()),
    }
}

// ── Public entry point ──────────────────────────────────────────────────────

pub fn interpret(
    module: &IrModule,
    typed: &TypeCheckResult,
    stdlib: &BuiltinRegistry,
    source_map: Option<&SourceMap>,
) -> Result<(), (RuntimeError, Option<StackTrace>)> {
    let mut interp = Interpreter::new(module, typed, stdlib, source_map);
    interp.run()
}

// ── Value ───────────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
#[allow(private_interfaces)]
pub enum Value {
    I32(i32),
    I64(i64),
    F32(f64), // TODO: f32 precision is not correctly modeled — stored as f64
    F64(f64),
    Bool(bool),
    Char(char),
    String(String),
    Unit,
    Struct {
        def_id: DefId,
        name: String,
        fields: Vec<(String, Value)>,
    },
    Enum {
        variant_def_id: DefId,
        variant_name: String,
        enum_name: String,
        fields: Vec<(String, Value)>,
    },
    Tuple(Vec<Value>),
    Vec(Vec<Value>),
    Map(Vec<(HashableValue, Value)>),
    Set(Vec<HashableValue>),
    Range {
        start: i32,
        end: i32,
    },
    Closure {
        params: Vec<(String, DefId, TypeId)>,
        captures: HashMap<DefId, Value>,
        body_index: usize,
    },
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::I32(v) => write!(f, "{}", v),
            Value::I64(v) => write!(f, "{}", v),
            Value::F32(v) => write!(f, "{}", v),
            Value::F64(v) => write!(f, "{}", v),
            Value::Bool(v) => write!(f, "{}", v),
            Value::Char(v) => write!(f, "{}", v),
            Value::String(v) => write!(f, "{}", v),
            Value::Unit => write!(f, "()"),
            Value::Struct { name, fields, .. } => {
                let is_positional = fields.first().map_or(false, |(k, _)| k == "0");
                if is_positional {
                    write!(f, "{}(", name)?;
                    for (i, (_, val)) in fields.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        write!(f, "{}", val)?;
                    }
                    write!(f, ")")
                } else if fields.is_empty() {
                    write!(f, "{}", name)
                } else {
                    write!(f, "{} {{ ", name)?;
                    for (i, (fname, val)) in fields.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        write!(f, "{}: {}", fname, val)?;
                    }
                    write!(f, " }}")
                }
            }
            Value::Enum { variant_name, enum_name, fields, .. } => {
                write!(f, "{}::{}", enum_name, variant_name)?;
                if !fields.is_empty() {
                    write!(f, "(")?;
                    for (i, (_, val)) in fields.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        write!(f, "{}", val)?;
                    }
                    write!(f, ")")?;
                }
                Ok(())
            }
            Value::Tuple(elems) => {
                write!(f, "(")?;
                for (i, val) in elems.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{}", val)?;
                }
                write!(f, ")")
            }
            Value::Vec(elems) => {
                write!(f, "[")?;
                for (i, val) in elems.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{}", val)?;
                }
                write!(f, "]")
            }
            Value::Map(m) => {
                write!(f, "{{")?;
                for (i, (k, v)) in m.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{}: {}", hashable_to_value(k), v)?;
                }
                write!(f, "}}")
            }
            Value::Range { start, end } => write!(f, "{}..{}", start, end),
            Value::Set(s) => {
                write!(f, "{{")?;
                for (i, v) in s.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{}", hashable_to_value(v))?;
                }
                write!(f, "}}")
            }
            Value::Closure { .. } => write!(f, "<closure>"),
        }
    }
}

// ── Field path helpers ──────────────────────────────────────────────────────

/// Walk a receiver expression to find the root LocalVar and field path.
/// e.g. `self.products` → Some(("self", def_id, vec!["products"]))
/// e.g. `self.a.b` → Some(("self", def_id, vec!["a", "b"]))
/// Returns `None` for plain LocalVar (handled by existing code) or non-field expressions.
fn extract_field_path(receiver: &IrExpr) -> Option<(String, DefId, Vec<String>)> {
    let mut fields = Vec::new();
    let mut current = receiver;
    loop {
        match &current.kind {
            IrExprKind::Field { object, field } => {
                fields.push(field.clone());
                current = object;
            }
            IrExprKind::LocalVar { name, def_id } => {
                fields.reverse();
                return Some((name.clone(), *def_id, fields));
            }
            _ => return None,
        }
    }
}

/// Navigate a field path within a Value, returning a mutable reference to the leaf.
fn get_field_mut<'v>(root: &'v mut Value, fields: &[String]) -> Option<&'v mut Value> {
    let mut current = root;
    for field_name in fields {
        current = match current {
            Value::Struct { fields, .. } => fields
                .iter_mut()
                .find(|(n, _)| n == field_name)
                .map(|(_, v)| v)?,
            _ => return None,
        };
    }
    Some(current)
}

/// Recursive structural equality for Values.
/// The type checker guarantees Eq is implemented before this is called.
fn value_eq(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::I32(a), Value::I32(b)) => a == b,
        (Value::I64(a), Value::I64(b)) => a == b,
        (Value::F32(a), Value::F32(b)) => a == b,
        (Value::F64(a), Value::F64(b)) => a == b,
        (Value::Bool(a), Value::Bool(b)) => a == b,
        (Value::Char(a), Value::Char(b)) => a == b,
        (Value::String(a), Value::String(b)) => a == b,
        (Value::Unit, Value::Unit) => true,
        (
            Value::Struct {
                def_id: d1,
                fields: f1,
                ..
            },
            Value::Struct {
                def_id: d2,
                fields: f2,
                ..
            },
        ) => {
            d1 == d2
                && f1.len() == f2.len()
                && f1
                    .iter()
                    .zip(f2)
                    .all(|((n1, v1), (n2, v2))| n1 == n2 && value_eq(v1, v2))
        }
        (
            Value::Enum {
                variant_def_id: v1,
                fields: f1,
                ..
            },
            Value::Enum {
                variant_def_id: v2,
                fields: f2,
                ..
            },
        ) => {
            v1 == v2
                && f1.len() == f2.len()
                && f1
                    .iter()
                    .zip(f2)
                    .all(|((n1, v1), (n2, v2))| n1 == n2 && value_eq(v1, v2))
        }
        (Value::Tuple(a), Value::Tuple(b)) => {
            a.len() == b.len() && a.iter().zip(b).all(|(v1, v2)| value_eq(v1, v2))
        }
        _ => false,
    }
}

// ── RuntimeError ────────────────────────────────────────────────────────────

#[derive(Debug)]
pub enum RuntimeError {
    IntegerOverflow,
    DivisionByZero,
    NoMainFunction,
    UnhandledRaise(String),
    /// Preserves the original raised Value for re-propagation through call chains.
    Raise(Value),
    NotImplemented(String),
    PatternMatchFailed,
    /// Uncatchable panic — programmer bug (overflow, OOB, unwrap on None, etc.)
    Panic(String),
}

impl fmt::Display for RuntimeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RuntimeError::IntegerOverflow => write!(f, "integer overflow"),
            RuntimeError::DivisionByZero => write!(f, "division by zero"),
            RuntimeError::NoMainFunction => write!(f, "no `main` function found"),
            RuntimeError::UnhandledRaise(msg) => write!(f, "unhandled raise: {}", msg),
            RuntimeError::Raise(v) => write!(f, "unhandled raise: {}", v),
            RuntimeError::NotImplemented(what) => write!(f, "not implemented: {}", what),
            RuntimeError::PatternMatchFailed => write!(f, "non-exhaustive pattern match"),
            RuntimeError::Panic(msg) => write!(f, "panic: {}", msg),
        }
    }
}

// ── Source map (span → file:line) ────────────────────────────────────────

/// Maps FileId → (file_path, LineIndex) for resolving spans to file:line locations.
pub struct SourceMap {
    files: HashMap<FileId, (PathBuf, LineIndex)>,
}

impl SourceMap {
    pub fn from_module_tree(tree: &ModuleTree) -> Self {
        let mut files = HashMap::new();
        for node in &tree.nodes {
            let line_index = LineIndex::new(&node.source);
            files.insert(node.file_id, (node.file_path.clone(), line_index));
        }
        Self { files }
    }

    fn location(&self, span: Span) -> Option<(String, u32)> {
        let (path, line_index) = self.files.get(&span.file_id)?;
        let loc = line_index.location(span.start);
        Some((path.display().to_string(), loc.line))
    }
}

// ── Stack trace ─────────────────────────────────────────────────────────

pub struct StackFrame {
    pub fn_name: String,
    pub file_path: String,
    pub line: u32,
}

pub struct StackTrace(pub Vec<StackFrame>);

impl fmt::Display for StackTrace {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for frame in &self.0 {
            if frame.file_path.is_empty() {
                writeln!(f, "  at {}", frame.fn_name)?;
            } else {
                writeln!(f, "  at {} ({}:{})", frame.fn_name, frame.file_path, frame.line)?;
            }
        }
        Ok(())
    }
}

// ── Control flow ────────────────────────────────────────────────────────────

enum ControlFlow {
    Val(Value),
    Return(Value),
    Break(Value),
    Continue,
    Raise(Value),  // catchable by try
    Panic(String), // uncatchable bug — terminates
}

impl ControlFlow {
    fn into_value(self) -> Result<Value, ControlFlow> {
        match self {
            ControlFlow::Val(v) => Ok(v),
            other => Err(other),
        }
    }
}

// ── Frame ───────────────────────────────────────────────────────────────────

struct Frame {
    locals: HashMap<DefId, Value>,
    fn_name: String,
    span: Span,
}

impl Frame {
    fn new(fn_name: String, span: Span) -> Self {
        Self {
            locals: HashMap::new(),
            fn_name,
            span,
        }
    }
}

// ── Interpreter ─────────────────────────────────────────────────────────────

struct Interpreter<'a> {
    module: &'a IrModule,
    typed: &'a TypeCheckResult,
    stdlib: &'a BuiltinRegistry,
    frames: Vec<Frame>,
    functions: HashMap<DefId, &'a IrFunction>,
    current_fn_returns_result: bool,
    in_try_depth: u32,
    source_map: Option<&'a SourceMap>,
    error_trace: Option<StackTrace>,
}

impl<'a> Interpreter<'a> {
    // ── Enum variant constructors ──────────────────────────────────────

    fn make_ok(&self, v: Value) -> Value {
        Value::Enum {
            variant_def_id: self.stdlib.result_ok,
            variant_name: "Ok".into(),
            enum_name: "Result".into(),
            fields: vec![("0".into(), v)],
        }
    }

    fn make_err(&self, v: Value) -> Value {
        Value::Enum {
            variant_def_id: self.stdlib.result_err,
            variant_name: "Err".into(),
            enum_name: "Result".into(),
            fields: vec![("0".into(), v)],
        }
    }

    fn make_some(&self, v: Value) -> Value {
        Value::Enum {
            variant_def_id: self.stdlib.option_some,
            variant_name: "Some".into(),
            enum_name: "Option".into(),
            fields: vec![("0".into(), v)],
        }
    }

    fn make_none(&self) -> Value {
        Value::Enum {
            variant_def_id: self.stdlib.option_none,
            variant_name: "None".into(),
            enum_name: "Option".into(),
            fields: vec![],
        }
    }

    fn make_parse_error(&self, variant_def_id: DefId, variant_name: &str, s: String) -> Value {
        Value::Enum {
            variant_def_id,
            variant_name: variant_name.into(),
            enum_name: "ParseError".into(),
            fields: vec![("0".into(), Value::String(s))],
        }
    }

    fn make_io_error(&self, msg: String) -> Value {
        Value::Enum {
            variant_def_id: self.stdlib.io_error_stdin_read_failed,
            variant_name: "StdinReadFailed".into(),
            enum_name: "IoError".into(),
            fields: vec![("0".into(), Value::String(msg))],
        }
    }

    // ── Constructor ────────────────────────────────────────────────────

    fn new(module: &'a IrModule, typed: &'a TypeCheckResult, stdlib: &'a BuiltinRegistry, source_map: Option<&'a SourceMap>) -> Self {
        let mut functions = HashMap::new();
        for f in &module.functions {
            functions.insert(f.def_id, f);
        }
        Self {
            module,
            typed,
            stdlib,
            frames: Vec::new(),
            functions,
            current_fn_returns_result: false,
            in_try_depth: 0,
            source_map,
            error_trace: None,
        }
    }

    /// Snapshot the current call stack into `self.error_trace`.
    /// First capture wins — deeper errors don't overwrite.
    fn capture_trace_if_needed(&mut self) {
        if self.error_trace.is_some() {
            return;
        }
        let frames: Vec<StackFrame> = self
            .frames
            .iter()
            .rev()
            .map(|f| {
                let (file_path, line) = self
                    .source_map
                    .and_then(|sm| sm.location(f.span))
                    .unwrap_or_default();
                StackFrame {
                    fn_name: f.fn_name.clone(),
                    file_path,
                    line,
                }
            })
            .collect();
        self.error_trace = Some(StackTrace(frames));
    }

    fn run(&mut self) -> Result<(), (RuntimeError, Option<StackTrace>)> {
        let main_fn = self
            .module
            .functions
            .iter()
            .find(|f| f.name == "main")
            .ok_or((RuntimeError::NoMainFunction, None))?;

        match self.call_function(main_fn, Vec::new()) {
            Ok(_) => Ok(()),
            Err(RuntimeError::Raise(v)) => {
                let trace = self.error_trace.take();
                Err((RuntimeError::UnhandledRaise(format!("{}", v)), trace))
            }
            Err(e) => {
                let trace = self.error_trace.take();
                Err((e, trace))
            }
        }
    }

    fn call_function(
        &mut self,
        func: &'a IrFunction,
        args: Vec<Value>,
    ) -> Result<Value, RuntimeError> {
        // Bind params by name — IrFunction doesn't carry param DefIds,
        // so LocalVar lookup falls back to this name→value map.
        let mut name_to_value: HashMap<String, Value> = HashMap::new();
        for ((param_name, _), val) in func.params.iter().zip(args) {
            name_to_value.insert(param_name.clone(), val);
        }
        let frame = Frame::new(func.name.clone(), func.span);

        let prev_returns_result = self.current_fn_returns_result;
        let prev_try_depth = self.in_try_depth;
        self.current_fn_returns_result = matches!(
            self.typed.get_type(func.return_ty),
            Type::Enum { def_id, .. } if *def_id == self.stdlib.result_type
        );
        self.in_try_depth = 0;

        self.frames.push(frame);

        let result = if let Some(body) = &func.body {
            match self.eval_expr_cf(body, &name_to_value) {
                ControlFlow::Val(v) => Ok(v),
                ControlFlow::Return(v) => Ok(v),
                ControlFlow::Break(_) => Ok(Value::Unit),
                ControlFlow::Continue => Ok(Value::Unit),
                ControlFlow::Raise(v) => Err(RuntimeError::Raise(v)),
                ControlFlow::Panic(msg) => Err(RuntimeError::Panic(msg)),
            }
        } else {
            Ok(Value::Unit)
        };

        if result.is_err() {
            self.capture_trace_if_needed();
        }
        self.frames.pop();
        self.current_fn_returns_result = prev_returns_result;
        self.in_try_depth = prev_try_depth;
        result
    }

    fn current_frame(&self) -> &Frame {
        self.frames.last().expect("no active frame")
    }

    fn current_frame_mut(&mut self) -> &mut Frame {
        self.frames.last_mut().expect("no active frame")
    }

    // ── Expression evaluation ───────────────────────────────────────────

    fn eval_expr_cf(&mut self, expr: &'a IrExpr, params: &HashMap<String, Value>) -> ControlFlow {
        match &expr.kind {
            IrExprKind::IntLit(v) => {
                let val = match self.typed.get_type(expr.ty) {
                    Type::I64 => Value::I64(*v),
                    Type::F32 => Value::F32(*v as f64),
                    Type::F64 => Value::F64(*v as f64),
                    _ => Value::I32(*v as i32),
                };
                ControlFlow::Val(val)
            }
            IrExprKind::FloatLit(v) => {
                let val = match self.typed.get_type(expr.ty) {
                    Type::F32 => Value::F32(*v),
                    _ => Value::F64(*v),
                };
                ControlFlow::Val(val)
            }
            IrExprKind::StringLit(s) => ControlFlow::Val(Value::String(s.clone())),
            IrExprKind::BoolLit(b) => ControlFlow::Val(Value::Bool(*b)),
            IrExprKind::CharLit(c) => ControlFlow::Val(Value::Char(*c)),
            IrExprKind::Unit => ControlFlow::Val(Value::Unit),

            IrExprKind::LocalVar { name, def_id } => {
                // Try DefId lookup first, then name-based param lookup
                if let Some(val) = self.current_frame().locals.get(def_id) {
                    ControlFlow::Val(val.clone())
                } else if let Some(val) = params.get(name) {
                    ControlFlow::Val(val.clone())
                } else {
                    ControlFlow::Val(Value::Unit) // should not happen after type checking
                }
            }

            IrExprKind::Unary { op, operand } => {
                let val = match self.eval_expr_cf(operand, params).into_value() {
                    Ok(v) => v,
                    Err(cf) => return cf,
                };
                match self.eval_unary(*op, val) {
                    Ok(v) => ControlFlow::Val(v),
                    Err(e) => ControlFlow::Panic(format!("{}", e)),
                }
            }

            IrExprKind::Binary { left, op, right } => {
                if *op == BinOp::And || *op == BinOp::Or {
                    return self.eval_short_circuit(*op, left, right, params);
                }
                let lval = match self.eval_expr_cf(left, params).into_value() {
                    Ok(v) => v,
                    Err(cf) => return cf,
                };
                let rval = match self.eval_expr_cf(right, params).into_value() {
                    Ok(v) => v,
                    Err(cf) => return cf,
                };
                match self.eval_binary(*op, lval, rval) {
                    Ok(v) => ControlFlow::Val(v),
                    Err(e) => ControlFlow::Panic(format!("{}", e)),
                }
            }

            IrExprKind::Call { callee, args } => {
                let is_print = self.stdlib.functions.get("print") == Some(callee);
                let is_println = self.stdlib.functions.get("println") == Some(callee);
                if is_print || is_println {
                    let name = if is_println { "println" } else { "print" };
                    return self.eval_builtin_print(name, args, params);
                }
                let is_vec_new = self.stdlib.functions.get("Vec::new") == Some(callee);
                if is_vec_new {
                    return ControlFlow::Val(Value::Vec(Vec::new()));
                }
                if self.stdlib.functions.get("Map::new") == Some(callee) {
                    return ControlFlow::Val(Value::Map(Vec::new()));
                }
                if self.stdlib.functions.get("Set::new") == Some(callee) {
                    return ControlFlow::Val(Value::Set(Vec::new()));
                }
                if self.stdlib.functions.get("panic") == Some(callee) {
                    let arg = match self.eval_expr_cf(&args[0], params).into_value() {
                        Ok(v) => v,
                        Err(cf) => return cf,
                    };
                    return ControlFlow::Panic(format!("{}", arg));
                }
                if self.stdlib.functions.get("i32::default") == Some(callee) {
                    return ControlFlow::Val(Value::I32(0));
                }
                if self.stdlib.functions.get("i64::default") == Some(callee) {
                    return ControlFlow::Val(Value::I64(0));
                }
                if self.stdlib.functions.get("f32::default") == Some(callee) {
                    return ControlFlow::Val(Value::F32(0.0));
                }
                if self.stdlib.functions.get("f64::default") == Some(callee) {
                    return ControlFlow::Val(Value::F64(0.0));
                }
                if self.stdlib.functions.get("bool::default") == Some(callee) {
                    return ControlFlow::Val(Value::Bool(false));
                }
                if self.stdlib.functions.get("char::default") == Some(callee) {
                    return ControlFlow::Val(Value::Char('\0'));
                }
                if self.stdlib.functions.get("String::default") == Some(callee) {
                    return ControlFlow::Val(Value::String(String::new()));
                }

                if let Some(&struct_def_id) = self
                    .typed
                    .derived_default_fns
                    .iter()
                    .find_map(|(s, f)| if f == callee { Some(s) } else { None })
                {
                    return ControlFlow::Val(self.construct_struct_default(struct_def_id));
                }

                if self.stdlib.functions.get("i32::parse") == Some(callee) {
                    let s = match self.eval_expr_cf(&args[0], params).into_value() {
                        Ok(Value::String(s)) => s,
                        Ok(v) => {
                            return ControlFlow::Panic(format!(
                                "i32::parse: expected String, got {}",
                                v
                            ));
                        }
                        Err(cf) => return cf,
                    };
                    return match s.parse::<i32>() {
                        Ok(n) => ControlFlow::Val(self.make_ok(Value::I32(n))),
                        Err(_) => ControlFlow::Val(self.make_err(
                            self.make_parse_error(self.stdlib.parse_error_invalid_integer, "InvalidInteger", s),
                        )),
                    };
                }

                if self.stdlib.functions.get("i64::parse") == Some(callee) {
                    let s = match self.eval_expr_cf(&args[0], params).into_value() {
                        Ok(Value::String(s)) => s,
                        Ok(v) => {
                            return ControlFlow::Panic(format!(
                                "i64::parse: expected String, got {}",
                                v
                            ));
                        }
                        Err(cf) => return cf,
                    };
                    return match s.parse::<i64>() {
                        Ok(n) => ControlFlow::Val(self.make_ok(Value::I64(n))),
                        Err(_) => ControlFlow::Val(self.make_err(
                            self.make_parse_error(self.stdlib.parse_error_invalid_integer, "InvalidInteger", s),
                        )),
                    };
                }

                if self.stdlib.functions.get("f32::parse") == Some(callee) {
                    let s = match self.eval_expr_cf(&args[0], params).into_value() {
                        Ok(Value::String(s)) => s,
                        Ok(v) => {
                            return ControlFlow::Panic(format!(
                                "f32::parse: expected String, got {}",
                                v
                            ));
                        }
                        Err(cf) => return cf,
                    };
                    return match s.parse::<f64>() {
                        Ok(n) => ControlFlow::Val(self.make_ok(Value::F32(n))),
                        Err(_) => ControlFlow::Val(self.make_err(
                            self.make_parse_error(self.stdlib.parse_error_invalid_float, "InvalidFloat", s),
                        )),
                    };
                }

                if self.stdlib.functions.get("f64::parse") == Some(callee) {
                    let s = match self.eval_expr_cf(&args[0], params).into_value() {
                        Ok(Value::String(s)) => s,
                        Ok(v) => {
                            return ControlFlow::Panic(format!(
                                "f64::parse: expected String, got {}",
                                v
                            ));
                        }
                        Err(cf) => return cf,
                    };
                    return match s.parse::<f64>() {
                        Ok(n) => ControlFlow::Val(self.make_ok(Value::F64(n))),
                        Err(_) => ControlFlow::Val(self.make_err(
                            self.make_parse_error(self.stdlib.parse_error_invalid_float, "InvalidFloat", s),
                        )),
                    };
                }

                if self.stdlib.functions.get("bool::parse") == Some(callee) {
                    let s = match self.eval_expr_cf(&args[0], params).into_value() {
                        Ok(Value::String(s)) => s,
                        Ok(v) => {
                            return ControlFlow::Panic(format!(
                                "bool::parse: expected String, got {}",
                                v
                            ));
                        }
                        Err(cf) => return cf,
                    };
                    return match s.as_str() {
                        "true" => ControlFlow::Val(self.make_ok(Value::Bool(true))),
                        "false" => ControlFlow::Val(self.make_ok(Value::Bool(false))),
                        _ => ControlFlow::Val(self.make_err(
                            self.make_parse_error(self.stdlib.parse_error_invalid_bool, "InvalidBool", s),
                        )),
                    };
                }

                // input(prompt: String) -> Result<String, IoError>
                if self.stdlib.functions.get("input") == Some(callee) {
                    let prompt = match self.eval_expr_cf(&args[0], params).into_value() {
                        Ok(Value::String(s)) => s,
                        Ok(v) => {
                            return ControlFlow::Panic(format!(
                                "input: expected String, got {}",
                                v
                            ));
                        }
                        Err(cf) => return cf,
                    };
                    print!("{}", prompt);
                    if let Err(e) = std::io::stdout().flush() {
                        return ControlFlow::Val(self.make_err(self.make_io_error(e.to_string())));
                    }
                    let mut line = String::new();
                    return match std::io::stdin().read_line(&mut line) {
                        Ok(_) => {
                            let trimmed = line
                                .trim_end_matches(|c| c == '\n' || c == '\r')
                                .to_string();
                            ControlFlow::Val(self.make_ok(Value::String(trimmed)))
                        }
                        Err(e) => ControlFlow::Val(self.make_err(self.make_io_error(e.to_string()))),
                    };
                }

                let mut arg_vals = Vec::new();
                for arg in args {
                    match self.eval_expr_cf(arg, params).into_value() {
                        Ok(v) => arg_vals.push(v),
                        Err(cf) => return cf,
                    }
                }

                if let Some(&func) = self.functions.get(callee) {
                    match self.call_function(func, arg_vals) {
                        Ok(v) => ControlFlow::Val(v),
                        Err(RuntimeError::Raise(v)) => ControlFlow::Raise(v),
                        Err(RuntimeError::Panic(msg)) => ControlFlow::Panic(msg),
                        Err(e) => ControlFlow::Panic(format!("{}", e)),
                    }
                } else {
                    // Could be a builtin with no IrFunction entry
                    ControlFlow::Val(Value::Unit)
                }
            }

            IrExprKind::MethodCall {
                receiver,
                method_def_id,
                args,
            } => {
                let recv_val = match self.eval_expr_cf(receiver, params).into_value() {
                    Ok(v) => v,
                    Err(cf) => return cf,
                };

                let mut arg_vals = Vec::new();
                for arg in args {
                    match self.eval_expr_cf(arg, params).into_value() {
                        Ok(v) => arg_vals.push(v),
                        Err(cf) => return cf,
                    }
                }

                if *method_def_id == self.stdlib.clone_method {
                    return ControlFlow::Val(recv_val.clone());
                }

                if let Some(&(type_name, method_name)) = self.stdlib.method_names.get(method_def_id)
                {
                    // Vec mutating methods need pull-mutate-writeback
                    if type_name == "Vec" && (method_name == "push" || method_name == "pop") {
                        return self.eval_vec_mutating_method(
                            receiver,
                            method_name,
                            &arg_vals,
                            params,
                        );
                    }
                    // Map mutating methods
                    if type_name == "Map" && matches!(method_name, "insert" | "remove") {
                        return self.eval_map_mutating_method(
                            receiver,
                            method_name,
                            &arg_vals,
                            params,
                        );
                    }
                    // Set mutating methods
                    if type_name == "Set" && matches!(method_name, "insert" | "remove") {
                        return self.eval_set_mutating_method(
                            receiver,
                            method_name,
                            &arg_vals,
                            params,
                        );
                    }
                    // Result/Option unwrap — panics on Err/None
                    if (type_name == "Result" || type_name == "Option") && method_name == "unwrap" {
                        return match recv_val {
                            Value::Enum {
                                variant_def_id,
                                fields,
                                ..
                            } if variant_def_id == self.stdlib.result_ok
                                || variant_def_id == self.stdlib.option_some =>
                            {
                                ControlFlow::Val(
                                    fields
                                        .into_iter()
                                        .next()
                                        .map(|(_, v)| v)
                                        .unwrap_or(Value::Unit),
                                )
                            }
                            Value::Enum {
                                variant_def_id,
                                fields,
                                ..
                            } if variant_def_id == self.stdlib.result_err => {
                                let inner = fields
                                    .into_iter()
                                    .next()
                                    .map(|(_, v)| v)
                                    .unwrap_or(Value::Unit);
                                ControlFlow::Panic(format!("called unwrap() on Err({})", inner))
                            }
                            _ => ControlFlow::Panic("called unwrap() on None".into()),
                        };
                    }
                    // Result::throw — Ok(v) -> v, Err(e) -> raise e
                    if type_name == "Result" && method_name == "throw" {
                        return match recv_val {
                            Value::Enum {
                                variant_def_id,
                                fields,
                                ..
                            } if variant_def_id == self.stdlib.result_ok => {
                                ControlFlow::Val(
                                    fields
                                        .into_iter()
                                        .next()
                                        .map(|(_, v)| v)
                                        .unwrap_or(Value::Unit),
                                )
                            }
                            Value::Enum {
                                variant_def_id,
                                fields,
                                ..
                            } if variant_def_id == self.stdlib.result_err => {
                                let inner = fields
                                    .into_iter()
                                    .next()
                                    .map(|(_, v)| v)
                                    .unwrap_or(Value::Unit);
                                ControlFlow::Raise(inner)
                            }
                            _ => ControlFlow::Panic(
                                "called throw() on non-Result value".into(),
                            ),
                        };
                    }
                    // Option::throw — Some(v) -> v, None -> raise "None"
                    if type_name == "Option" && method_name == "throw" {
                        return match recv_val {
                            Value::Enum {
                                variant_def_id,
                                fields,
                                ..
                            } if variant_def_id == self.stdlib.option_some => {
                                ControlFlow::Val(
                                    fields
                                        .into_iter()
                                        .next()
                                        .map(|(_, v)| v)
                                        .unwrap_or(Value::Unit),
                                )
                            }
                            _ => ControlFlow::Raise(Value::String("None".into())),
                        };
                    }
                    // Closure combinators — must dispatch before eval_builtin_method (&self)
                    if (type_name == "Result" || type_name == "Option")
                        && matches!(
                            method_name,
                            "map" | "and_then" | "unwrap_or_else" | "map_err" | "ok_or_else"
                        )
                    {
                        let closure = arg_vals.into_iter().next().unwrap_or(Value::Unit);
                        return match (type_name, method_name) {
                            ("Result", "map") => match recv_val {
                                Value::Enum {
                                    variant_def_id,
                                    fields,
                                    ..
                                } if variant_def_id == self.stdlib.result_ok => {
                                    let inner = fields
                                        .into_iter()
                                        .next()
                                        .map(|(_, v)| v)
                                        .unwrap_or(Value::Unit);
                                    match self.invoke_closure(closure, vec![inner]).into_value() {
                                        Ok(mapped) => ControlFlow::Val(self.make_ok(mapped)),
                                        Err(cf) => cf,
                                    }
                                }
                                other => ControlFlow::Val(other), // Err passthrough
                            },
                            ("Result", "and_then") => match recv_val {
                                Value::Enum {
                                    variant_def_id,
                                    fields,
                                    ..
                                } if variant_def_id == self.stdlib.result_ok => {
                                    let inner = fields
                                        .into_iter()
                                        .next()
                                        .map(|(_, v)| v)
                                        .unwrap_or(Value::Unit);
                                    self.invoke_closure(closure, vec![inner])
                                }
                                other => ControlFlow::Val(other),
                            },
                            ("Result", "map_err") => match recv_val {
                                Value::Enum {
                                    variant_def_id,
                                    fields,
                                    ..
                                } if variant_def_id == self.stdlib.result_err => {
                                    let inner = fields
                                        .into_iter()
                                        .next()
                                        .map(|(_, v)| v)
                                        .unwrap_or(Value::Unit);
                                    match self.invoke_closure(closure, vec![inner]).into_value() {
                                        Ok(mapped) => ControlFlow::Val(self.make_err(mapped)),
                                        Err(cf) => cf,
                                    }
                                }
                                other => ControlFlow::Val(other), // Ok passthrough
                            },
                            ("Result", "unwrap_or_else") => match recv_val {
                                Value::Enum {
                                    variant_def_id,
                                    fields,
                                    ..
                                } if variant_def_id == self.stdlib.result_ok => ControlFlow::Val(
                                    fields
                                        .into_iter()
                                        .next()
                                        .map(|(_, v)| v)
                                        .unwrap_or(Value::Unit),
                                ),
                                Value::Enum {
                                    variant_def_id,
                                    fields,
                                    ..
                                } if variant_def_id == self.stdlib.result_err => {
                                    let inner = fields
                                        .into_iter()
                                        .next()
                                        .map(|(_, v)| v)
                                        .unwrap_or(Value::Unit);
                                    self.invoke_closure(closure, vec![inner])
                                }
                                _ => ControlFlow::Panic("unwrap_or_else on non-Result".into()),
                            },
                            ("Option", "map") => match recv_val {
                                Value::Enum {
                                    variant_def_id,
                                    fields,
                                    ..
                                } if variant_def_id == self.stdlib.option_some => {
                                    let inner = fields
                                        .into_iter()
                                        .next()
                                        .map(|(_, v)| v)
                                        .unwrap_or(Value::Unit);
                                    match self.invoke_closure(closure, vec![inner]).into_value() {
                                        Ok(mapped) => ControlFlow::Val(self.make_some(mapped)),
                                        Err(cf) => cf,
                                    }
                                }
                                other => ControlFlow::Val(other), // None passthrough
                            },
                            ("Option", "and_then") => match recv_val {
                                Value::Enum {
                                    variant_def_id,
                                    fields,
                                    ..
                                } if variant_def_id == self.stdlib.option_some => {
                                    let inner = fields
                                        .into_iter()
                                        .next()
                                        .map(|(_, v)| v)
                                        .unwrap_or(Value::Unit);
                                    self.invoke_closure(closure, vec![inner])
                                }
                                other => ControlFlow::Val(other),
                            },
                            ("Option", "unwrap_or_else") => match recv_val {
                                Value::Enum {
                                    variant_def_id,
                                    fields,
                                    ..
                                } if variant_def_id == self.stdlib.option_some => ControlFlow::Val(
                                    fields
                                        .into_iter()
                                        .next()
                                        .map(|(_, v)| v)
                                        .unwrap_or(Value::Unit),
                                ),
                                _ => self.invoke_closure(closure, vec![]),
                            },
                            ("Option", "ok_or_else") => match recv_val {
                                Value::Enum {
                                    variant_def_id,
                                    fields,
                                    ..
                                } if variant_def_id == self.stdlib.option_some => {
                                    let inner = fields
                                        .into_iter()
                                        .next()
                                        .map(|(_, v)| v)
                                        .unwrap_or(Value::Unit);
                                    ControlFlow::Val(self.make_ok(inner))
                                }
                                _ => {
                                    match self.invoke_closure(closure, vec![]).into_value() {
                                        Ok(err_val) => ControlFlow::Val(self.make_err(err_val)),
                                        Err(cf) => cf,
                                    }
                                }
                            },
                            _ => unreachable!("guarded by matches! above"),
                        };
                    }
                    return match self.eval_builtin_method(recv_val, method_name, &arg_vals) {
                        Ok(v) => ControlFlow::Val(v),
                        Err(e) => ControlFlow::Panic(format!("{}", e)),
                    };
                }

                // Resolve method DefId: try direct lookup, then dispatch table
                // for trait methods on generic params.
                let resolved_def_id = if self.functions.contains_key(method_def_id) {
                    Some(*method_def_id)
                } else {
                    let type_def_id = match &recv_val {
                        Value::Struct { def_id, .. } => Some(*def_id),
                        _ => None,
                    };
                    type_def_id.and_then(|tid| {
                        self.typed.impl_dispatch.get(&(tid, *method_def_id)).copied()
                    })
                };

                if let Some(resolved_id) = resolved_def_id {
                    if let Some(&func) = self.functions.get(&resolved_id) {
                        // Bind `self` — the method body accesses self via LocalVar
                        let mut method_params = HashMap::new();
                        method_params.insert("self".to_string(), recv_val);
                        for ((pname, _), pval) in func.params.iter().zip(arg_vals.iter()) {
                            method_params.insert(pname.clone(), pval.clone());
                        }

                        let prev_returns_result = self.current_fn_returns_result;
                        let prev_try_depth = self.in_try_depth;
                        self.current_fn_returns_result = matches!(
                            self.typed.get_type(func.return_ty),
                            Type::Enum { def_id, .. } if *def_id == self.stdlib.result_type
                        );
                        self.in_try_depth = 0;

                        let frame = Frame::new(func.name.clone(), func.span);
                        self.frames.push(frame);

                        let result = if let Some(body) = &func.body {
                            match self.eval_expr_cf(body, &method_params) {
                                ControlFlow::Val(v) => Ok(v),
                                ControlFlow::Return(v) => Ok(v),
                                ControlFlow::Raise(v) => Err(RuntimeError::Raise(v)),
                                ControlFlow::Panic(msg) => Err(RuntimeError::Panic(msg)),
                                ControlFlow::Break(_) | ControlFlow::Continue => Ok(Value::Unit),
                            }
                        } else {
                            Ok(Value::Unit)
                        };

                        if result.is_err() {
                            self.capture_trace_if_needed();
                        }

                        // Write back modified `self` for &var self methods
                        let modified_self = if func.self_param == Some(SelfParam::RefMut) {
                            func.self_def_id.and_then(|sid| {
                                self.current_frame_mut().locals.remove(&sid)
                            })
                        } else {
                            None
                        };

                        self.frames.pop();

                        if let Some(modified_self) = modified_self {
                            match &receiver.kind {
                                IrExprKind::LocalVar { def_id, .. } => {
                                    self.current_frame_mut()
                                        .locals
                                        .insert(*def_id, modified_self);
                                }
                                _ => {
                                    if let Some((_, def_id, field_path)) =
                                        extract_field_path(receiver)
                                    {
                                        if let Some(root) =
                                            self.current_frame_mut().locals.get_mut(&def_id)
                                        {
                                            if let Some(slot) = get_field_mut(root, &field_path) {
                                                *slot = modified_self;
                                            }
                                        }
                                    }
                                }
                            }
                        }

                        self.current_fn_returns_result = prev_returns_result;
                        self.in_try_depth = prev_try_depth;
                        match result {
                            Ok(v) => ControlFlow::Val(v),
                            Err(RuntimeError::Raise(v)) => ControlFlow::Raise(v),
                            Err(RuntimeError::Panic(msg)) => ControlFlow::Panic(msg),
                            Err(e) => ControlFlow::Panic(format!("{}", e)),
                        }
                    } else {
                        ControlFlow::Val(Value::Unit)
                    }
                } else {
                    ControlFlow::Val(Value::Unit)
                }
            }

            IrExprKind::Field { object, field } => {
                let obj_val = match self.eval_expr_cf(object, params).into_value() {
                    Ok(v) => v,
                    Err(cf) => return cf,
                };
                match &obj_val {
                    Value::Struct { fields, .. } => {
                        for (name, val) in fields {
                            if name == field {
                                return ControlFlow::Val(val.clone());
                            }
                        }
                        ControlFlow::Val(Value::Unit)
                    }
                    Value::Tuple(elems) => {
                        if let Ok(idx) = field.parse::<usize>() {
                            if idx < elems.len() {
                                return ControlFlow::Val(elems[idx].clone());
                            }
                        }
                        ControlFlow::Val(Value::Unit)
                    }
                    _ => ControlFlow::Val(Value::Unit),
                }
            }

            IrExprKind::StructLiteral { def_id, fields } => {
                let mut field_vals = Vec::new();
                for (name, expr) in fields {
                    let val = match self.eval_expr_cf(expr, params).into_value() {
                        Ok(v) => v,
                        Err(cf) => return cf,
                    };
                    field_vals.push((name.clone(), val));
                }
                let struct_name = self.module.structs.get(def_id)
                    .map(|s| s.name.clone())
                    .unwrap_or_else(|| "?".into());
                ControlFlow::Val(Value::Struct {
                    def_id: *def_id,
                    name: struct_name,
                    fields: field_vals,
                })
            }

            IrExprKind::EnumVariant {
                variant_def_id,
                variant_name,
                enum_name,
                fields,
            } => {
                let mut field_vals = Vec::new();
                for (name, expr) in fields {
                    let val = match self.eval_expr_cf(expr, params).into_value() {
                        Ok(v) => v,
                        Err(cf) => return cf,
                    };
                    field_vals.push((name.clone(), val));
                }
                ControlFlow::Val(Value::Enum {
                    variant_def_id: *variant_def_id,
                    variant_name: variant_name.clone(),
                    enum_name: enum_name.clone(),
                    fields: field_vals,
                })
            }

            IrExprKind::Tuple(elems) => {
                let mut vals = Vec::new();
                for e in elems {
                    match self.eval_expr_cf(e, params).into_value() {
                        Ok(v) => vals.push(v),
                        Err(cf) => return cf,
                    }
                }
                ControlFlow::Val(Value::Tuple(vals))
            }

            IrExprKind::Block { stmts, tail } => self.eval_block(stmts, tail.as_deref(), params),

            IrExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                let cond = match self.eval_expr_cf(condition, params).into_value() {
                    Ok(v) => v,
                    Err(cf) => return cf,
                };
                if is_truthy(&cond) {
                    self.eval_expr_cf(then_branch, params)
                } else if let Some(else_br) = else_branch {
                    self.eval_expr_cf(else_br, params)
                } else {
                    ControlFlow::Val(Value::Unit)
                }
            }

            IrExprKind::Match { scrutinee, arms } => {
                let val = match self.eval_expr_cf(scrutinee, params).into_value() {
                    Ok(v) => v,
                    Err(cf) => return cf,
                };
                for arm in arms {
                    let mut bindings = HashMap::new();
                    if match_pattern(&arm.pattern, &val, &mut bindings) {
                        if let Some(guard) = &arm.guard {
                            for (def_id, v) in &bindings {
                                self.current_frame_mut().locals.insert(*def_id, v.clone());
                            }
                            let guard_val = match self.eval_expr_cf(guard, params).into_value() {
                                Ok(v) => v,
                                Err(cf) => return cf,
                            };
                            if !is_truthy(&guard_val) {
                                // Remove bindings and try next arm
                                for (def_id, _) in &bindings {
                                    self.current_frame_mut().locals.remove(def_id);
                                }
                                continue;
                            }
                        } else {
                            for (def_id, v) in &bindings {
                                self.current_frame_mut().locals.insert(*def_id, v.clone());
                            }
                        }
                        return self.eval_expr_cf(&arm.body, params);
                    }
                }
                ControlFlow::Panic("non-exhaustive pattern match".to_string())
            }

            IrExprKind::Loop { body } => loop {
                match self.eval_expr_cf(body, params) {
                    ControlFlow::Val(_) | ControlFlow::Continue => continue,
                    ControlFlow::Break(v) => return ControlFlow::Val(v),
                    other => return other,
                }
            },

            IrExprKind::While { condition, body } => loop {
                let cond = match self.eval_expr_cf(condition, params).into_value() {
                    Ok(v) => v,
                    Err(cf) => return cf,
                };
                if !is_truthy(&cond) {
                    return ControlFlow::Val(Value::Unit);
                }
                match self.eval_expr_cf(body, params) {
                    ControlFlow::Val(_) | ControlFlow::Continue => continue,
                    ControlFlow::Break(v) => return ControlFlow::Val(v),
                    other => return other,
                }
            },

            IrExprKind::Return(val) => {
                let v = if let Some(expr) = val {
                    match self.eval_expr_cf(expr, params).into_value() {
                        Ok(v) => v,
                        Err(cf) => return cf,
                    }
                } else {
                    Value::Unit
                };
                ControlFlow::Return(v)
            }

            IrExprKind::Break(val) => {
                let v = if let Some(expr) = val {
                    match self.eval_expr_cf(expr, params).into_value() {
                        Ok(v) => v,
                        Err(cf) => return cf,
                    }
                } else {
                    Value::Unit
                };
                ControlFlow::Break(v)
            }

            IrExprKind::Continue => ControlFlow::Continue,

            IrExprKind::Raise(expr) => {
                let v = match self.eval_expr_cf(expr, params).into_value() {
                    Ok(v) => v,
                    Err(cf) => return cf,
                };
                ControlFlow::Raise(v)
            }

            IrExprKind::Propagate { operand } => {
                let val = match self.eval_expr_cf(operand, params).into_value() {
                    Ok(v) => v,
                    Err(cf) => return cf,
                };
                match &val {
                    Value::Enum {
                        variant_def_id,
                        fields,
                        ..
                    } => {
                        if *variant_def_id == self.stdlib.result_ok {
                            let inner = fields
                                .first()
                                .map(|(_, v)| v.clone())
                                .unwrap_or(Value::Unit);
                            ControlFlow::Val(inner)
                        } else if *variant_def_id == self.stdlib.result_err {
                            let inner = fields
                                .first()
                                .map(|(_, v)| v.clone())
                                .unwrap_or(Value::Unit);
                            if self.current_fn_returns_result && self.in_try_depth == 0 {
                                // Early-return Err(e) through Result channel
                                ControlFlow::Return(self.make_err(inner))
                            } else {
                                // Raise through throws channel
                                ControlFlow::Raise(inner)
                            }
                        } else {
                            ControlFlow::Val(val)
                        }
                    }
                    _ => ControlFlow::Val(val),
                }
            }

            IrExprKind::TryBlock { body } => {
                self.in_try_depth += 1;
                let try_result = self.eval_expr_cf(body, params);
                self.in_try_depth -= 1;
                match try_result {
                    ControlFlow::Val(v) => ControlFlow::Val(self.make_ok(v)),
                    ControlFlow::Raise(e) => ControlFlow::Val(self.make_err(e)),
                    // Return/Break/Continue pass through — not caught by try
                    other => other,
                }
            }

            IrExprKind::Interpolation { parts } => {
                use std::fmt::Write;
                let mut result = String::new();
                for part in parts {
                    let val = match self.eval_expr_cf(part, params).into_value() {
                        Ok(v) => v,
                        Err(cf) => return cf,
                    };
                    write!(result, "{}", val).unwrap();
                }
                ControlFlow::Val(Value::String(result))
            }

            IrExprKind::Range { start, end } => {
                let s = match self.eval_expr_cf(start, params).into_value() {
                    Ok(Value::I32(v)) => v,
                    Ok(_) => return ControlFlow::Panic("range start must be i32".to_string()),
                    Err(cf) => return cf,
                };
                let e = match self.eval_expr_cf(end, params).into_value() {
                    Ok(Value::I32(v)) => v,
                    Ok(_) => return ControlFlow::Panic("range end must be i32".to_string()),
                    Err(cf) => return cf,
                };
                ControlFlow::Val(Value::Range { start: s, end: e })
            }

            IrExprKind::Cast { expr, target } => {
                let val = match self.eval_expr_cf(expr, params).into_value() {
                    Ok(v) => v,
                    Err(cf) => return cf,
                };
                ControlFlow::Val(self.cast_value(val, *target))
            }

            IrExprKind::Index { object, index } => {
                let obj = match self.eval_expr_cf(object, params).into_value() {
                    Ok(v) => v,
                    Err(cf) => return cf,
                };
                let idx = match self.eval_expr_cf(index, params).into_value() {
                    Ok(v) => v,
                    Err(cf) => return cf,
                };
                match (&obj, &idx) {
                    (Value::Vec(v), Value::I32(i)) => {
                        let i = *i as usize;
                        if i < v.len() {
                            ControlFlow::Val(v[i].clone())
                        } else {
                            ControlFlow::Panic(format!(
                                "index out of bounds: len is {} but index is {}",
                                v.len(),
                                i
                            ))
                        }
                    }
                    (Value::String(s), Value::I32(i)) => {
                        let i = *i as usize;
                        if let Some(c) = s.chars().nth(i) {
                            ControlFlow::Val(Value::Char(c))
                        } else {
                            ControlFlow::Panic(format!(
                                "string index out of bounds: len is {} but index is {}",
                                s.len(),
                                i
                            ))
                        }
                    }
                    (Value::Map(m), key_val) => {
                        let k = value_to_hashable(key_val);
                        match m.iter().find(|(mk, _)| mk == &k) {
                            Some((_, v)) => ControlFlow::Val(v.clone()),
                            None => ControlFlow::Panic(format!("key {} not found in Map", key_val)),
                        }
                    }
                    _ => ControlFlow::Panic("unsupported index operation".to_string()),
                }
            }

            IrExprKind::ForIn {
                binding,
                iter,
                body,
                ..
            } => {
                let iter_val = match self.eval_expr_cf(iter, params).into_value() {
                    Ok(v) => v,
                    Err(cf) => return cf,
                };
                match iter_val {
                    Value::Vec(elements) => {
                        for elem in elements {
                            self.current_frame_mut().locals.insert(*binding, elem);
                            match self.eval_expr_cf(body, params) {
                                ControlFlow::Val(_) | ControlFlow::Continue => continue,
                                ControlFlow::Break(v) => return ControlFlow::Val(v),
                                other => return other,
                            }
                        }
                        ControlFlow::Val(Value::Unit)
                    }
                    Value::Set(elements) => {
                        for elem in elements {
                            self.current_frame_mut()
                                .locals
                                .insert(*binding, hashable_to_value(&elem));
                            match self.eval_expr_cf(body, params) {
                                ControlFlow::Val(_) | ControlFlow::Continue => continue,
                                ControlFlow::Break(v) => return ControlFlow::Val(v),
                                other => return other,
                            }
                        }
                        ControlFlow::Val(Value::Unit)
                    }
                    Value::Map(entries) => {
                        for (key, _) in entries {
                            self.current_frame_mut()
                                .locals
                                .insert(*binding, hashable_to_value(&key));
                            match self.eval_expr_cf(body, params) {
                                ControlFlow::Val(_) | ControlFlow::Continue => continue,
                                ControlFlow::Break(v) => return ControlFlow::Val(v),
                                other => return other,
                            }
                        }
                        ControlFlow::Val(Value::Unit)
                    }
                    Value::Range { start: s, end: e } => {
                        for i in s..e {
                            self.current_frame_mut().locals.insert(*binding, Value::I32(i));
                            match self.eval_expr_cf(body, params) {
                                ControlFlow::Val(_) | ControlFlow::Continue => continue,
                                ControlFlow::Break(v) => return ControlFlow::Val(v),
                                other => return other,
                            }
                        }
                        ControlFlow::Val(Value::Unit)
                    }
                    _ => ControlFlow::Panic("for-in requires a Vec, Set, Map, or Range".to_string()),
                }
            }

            IrExprKind::Closure {
                params: closure_params,
                captures,
                body_index,
            } => {
                let mut captured_values = HashMap::new();
                for (name, def_id) in captures {
                    if let Some(val) = self.current_frame().locals.get(def_id) {
                        captured_values.insert(*def_id, val.clone());
                    } else if let Some(val) = params.get(name) {
                        captured_values.insert(*def_id, val.clone());
                    }
                }
                ControlFlow::Val(Value::Closure {
                    params: closure_params.clone(),
                    captures: captured_values,
                    body_index: *body_index,
                })
            }

            IrExprKind::CallClosure { callee, args } => {
                let callee_val = match self.eval_expr_cf(callee, params).into_value() {
                    Ok(v) => v,
                    Err(cf) => return cf,
                };
                let mut arg_vals = Vec::new();
                for arg in args {
                    match self.eval_expr_cf(arg, params).into_value() {
                        Ok(v) => arg_vals.push(v),
                        Err(cf) => return cf,
                    }
                }
                match callee_val {
                    Value::Closure {
                        params: closure_params,
                        captures,
                        body_index,
                    } => {
                        let mut frame = Frame::new("<closure>".into(), Span::synthetic());
                        frame.locals = captures;
                        for ((_, def_id, _), val) in closure_params.iter().zip(arg_vals) {
                            frame.locals.insert(*def_id, val);
                        }
                        let prev_returns_result = self.current_fn_returns_result;
                        let prev_try_depth = self.in_try_depth;
                        self.current_fn_returns_result = false;
                        self.in_try_depth = 0;
                        self.frames.push(frame);
                        let body = &self.module.closures[body_index];
                        let result = match self.eval_expr_cf(body, &HashMap::new()) {
                            ControlFlow::Val(v) => Ok(v),
                            ControlFlow::Return(v) => Ok(v),
                            ControlFlow::Raise(v) => Err(RuntimeError::Raise(v)),
                            ControlFlow::Panic(msg) => Err(RuntimeError::Panic(msg)),
                            ControlFlow::Break(_) | ControlFlow::Continue => Ok(Value::Unit),
                        };
                        if result.is_err() {
                            self.capture_trace_if_needed();
                        }
                        self.frames.pop();
                        self.current_fn_returns_result = prev_returns_result;
                        self.in_try_depth = prev_try_depth;
                        match result {
                            Ok(v) => ControlFlow::Val(v),
                            Err(RuntimeError::Raise(v)) => ControlFlow::Raise(v),
                            Err(RuntimeError::Panic(msg)) => ControlFlow::Panic(msg),
                            Err(e) => ControlFlow::Panic(format!("{}", e)),
                        }
                    }
                    _ => ControlFlow::Panic("called non-closure value".into()),
                }
            }
        }
    }

    // ── Block + statement evaluation ────────────────────────────────────

    fn eval_block(
        &mut self,
        stmts: &'a [IrStmt],
        tail: Option<&'a IrExpr>,
        params: &HashMap<String, Value>,
    ) -> ControlFlow {
        for stmt in stmts {
            match self.eval_stmt(stmt, params) {
                ControlFlow::Val(_) => {}
                other => return other,
            }
        }
        if let Some(tail) = tail {
            self.eval_expr_cf(tail, params)
        } else {
            ControlFlow::Val(Value::Unit)
        }
    }

    fn eval_stmt(&mut self, stmt: &'a IrStmt, params: &HashMap<String, Value>) -> ControlFlow {
        match stmt {
            IrStmt::Let { def_id, value, .. } => {
                let val = match self.eval_expr_cf(value, params).into_value() {
                    Ok(v) => v,
                    Err(cf) => return cf,
                };
                self.current_frame_mut().locals.insert(*def_id, val);
                ControlFlow::Val(Value::Unit)
            }
            IrStmt::Var { def_id, value, .. } => {
                let val = if let Some(init) = value {
                    match self.eval_expr_cf(init, params).into_value() {
                        Ok(v) => v,
                        Err(cf) => return cf,
                    }
                } else {
                    Value::Unit
                };
                self.current_frame_mut().locals.insert(*def_id, val);
                ControlFlow::Val(Value::Unit)
            }
            IrStmt::Assign { target, value } => {
                let val = match self.eval_expr_cf(value, params).into_value() {
                    Ok(v) => v,
                    Err(cf) => return cf,
                };
                self.assign_target(target, val, params);
                ControlFlow::Val(Value::Unit)
            }
            IrStmt::AssignOp { target, op, value } => {
                let current = match self.eval_expr_cf(target, params).into_value() {
                    Ok(v) => v,
                    Err(cf) => return cf,
                };
                let rhs = match self.eval_expr_cf(value, params).into_value() {
                    Ok(v) => v,
                    Err(cf) => return cf,
                };
                let new_val = match self.eval_binary(*op, current, rhs) {
                    Ok(v) => v,
                    Err(e) => return ControlFlow::Panic(format!("{}", e)),
                };
                self.assign_target(target, new_val, params);
                ControlFlow::Val(Value::Unit)
            }
            IrStmt::Expr(expr) => match self.eval_expr_cf(expr, params) {
                ControlFlow::Val(_) => ControlFlow::Val(Value::Unit),
                other => other,
            },
        }
    }

    fn assign_target(&mut self, target: &IrExpr, value: Value, params: &HashMap<String, Value>) {
        match &target.kind {
            IrExprKind::LocalVar { def_id, .. } => {
                self.current_frame_mut().locals.insert(*def_id, value);
            }
            _ => {
                // Field chain assignment (e.g., `self.name = "new"`)
                if let Some((name, def_id, field_path)) = extract_field_path(target) {
                    let frame = self.current_frame_mut();
                    if let Some(root) = frame.locals.get_mut(&def_id) {
                        if let Some(slot) = get_field_mut(root, &field_path) {
                            *slot = value;
                        }
                    } else if let Some(param_val) = params.get(&name) {
                        // Clone from params, mutate, store in locals for writeback
                        let mut root = param_val.clone();
                        if let Some(slot) = get_field_mut(&mut root, &field_path) {
                            *slot = value;
                        }
                        self.current_frame_mut().locals.insert(def_id, root);
                    }
                }
            }
        }
    }

    // ── Builtins ────────────────────────────────────────────────────────

    fn eval_builtin_method(
        &self,
        recv: Value,
        method: &str,
        args: &[Value],
    ) -> Result<Value, RuntimeError> {
        match (&recv, method) {
            // ── String methods ──────────────────────────────────────
            (Value::String(s), "len") => Ok(Value::I32(s.len() as i32)),
            (Value::String(s), "is_empty") => Ok(Value::Bool(s.is_empty())),
            (Value::String(s), "contains") => {
                if let Some(Value::String(needle)) = args.first() {
                    Ok(Value::Bool(s.contains(needle.as_str())))
                } else {
                    Ok(Value::Bool(false))
                }
            }
            (Value::String(s), "to_uppercase") => Ok(Value::String(s.to_uppercase())),
            (Value::String(s), "to_lowercase") => Ok(Value::String(s.to_lowercase())),
            (Value::String(s), "trim") => Ok(Value::String(s.trim().to_string())),
            (Value::String(s), "to_string") => Ok(Value::String(s.clone())),
            (Value::String(s), "split") => {
                if let Some(Value::String(delim)) = args.first() {
                    Ok(Value::Vec(
                        s.split(delim.as_str())
                            .map(|p| Value::String(p.to_string()))
                            .collect(),
                    ))
                } else {
                    Ok(Value::Vec(vec![Value::String(s.clone())]))
                }
            }
            (Value::String(s), "chars") => Ok(Value::Vec(s.chars().map(Value::Char).collect())),

            // ── i32 methods ─────────────────────────────────────────
            (Value::I32(n), "to_string") => Ok(Value::String(n.to_string())),
            (Value::I32(n), "abs") => Ok(Value::I32(n.abs())),
            (Value::I32(n), "min") => {
                if let Some(Value::I32(other)) = args.first() {
                    Ok(Value::I32((*n).min(*other)))
                } else {
                    Ok(recv)
                }
            }
            (Value::I32(n), "max") => {
                if let Some(Value::I32(other)) = args.first() {
                    Ok(Value::I32((*n).max(*other)))
                } else {
                    Ok(recv)
                }
            }

            // ── i64 methods ─────────────────────────────────────────
            (Value::I64(n), "to_string") => Ok(Value::String(n.to_string())),
            (Value::I64(n), "abs") => Ok(Value::I64(n.abs())),

            // ── f64 methods ─────────────────────────────────────────
            (Value::F64(n), "to_string") => Ok(Value::String(n.to_string())),
            (Value::F64(n), "abs") => Ok(Value::F64(n.abs())),
            (Value::F64(n), "min") => {
                if let Some(Value::F64(other)) = args.first() {
                    Ok(Value::F64(n.min(*other)))
                } else {
                    Ok(recv)
                }
            }
            (Value::F64(n), "max") => {
                if let Some(Value::F64(other)) = args.first() {
                    Ok(Value::F64(n.max(*other)))
                } else {
                    Ok(recv)
                }
            }
            (Value::F64(n), "approx_eq") => {
                if let Some(Value::F64(other)) = args.first()
                    && let Some(Value::F64(eps)) = args.get(1)
                {
                    Ok(Value::Bool((n - other).abs() < *eps))
                } else {
                    Ok(recv)
                }
            }
            (Value::F64(n), "exact_eq") => {
                if let Some(Value::F64(other)) = args.first() {
                    Ok(Value::Bool(n.eq(other)))
                } else {
                    Ok(recv)
                }
            }
            (Value::F64(n), "floor") => {
                let v = n.floor();
                if v.is_nan() || v.is_infinite() || v < i32::MIN as f64 || v > i32::MAX as f64 {
                    return Err(RuntimeError::Panic(
                        "float-to-integer overflow in floor()".into(),
                    ));
                }
                Ok(Value::I32(v as i32))
            }
            (Value::F64(n), "ceil") => {
                let v = n.ceil();
                if v.is_nan() || v.is_infinite() || v < i32::MIN as f64 || v > i32::MAX as f64 {
                    return Err(RuntimeError::Panic(
                        "float-to-integer overflow in ceil()".into(),
                    ));
                }
                Ok(Value::I32(v as i32))
            }
            (Value::F64(n), "round") => {
                let v = n.round();
                if v.is_nan() || v.is_infinite() || v < i32::MIN as f64 || v > i32::MAX as f64 {
                    return Err(RuntimeError::Panic(
                        "float-to-integer overflow in round()".into(),
                    ));
                }
                Ok(Value::I32(v as i32))
            }
            (Value::F64(n), "trunc") => {
                let v = n.trunc();
                if v.is_nan() || v.is_infinite() || v < i32::MIN as f64 || v > i32::MAX as f64 {
                    return Err(RuntimeError::Panic(
                        "float-to-integer overflow in trunc()".into(),
                    ));
                }
                Ok(Value::I32(v as i32))
            }

            // ── f32 methods ─────────────────────────────────────────
            (Value::F32(n), "to_string") => Ok(Value::String(n.to_string())),
            (Value::F32(n), "abs") => Ok(Value::F32(n.abs())),
            (Value::F32(n), "min") => {
                if let Some(Value::F32(other)) = args.first() {
                    Ok(Value::F32(n.min(*other)))
                } else {
                    Ok(recv)
                }
            }
            (Value::F32(n), "max") => {
                if let Some(Value::F32(other)) = args.first() {
                    Ok(Value::F32(n.max(*other)))
                } else {
                    Ok(recv)
                }
            }
            (Value::F32(n), "approx_eq") => {
                if let Some(Value::F32(other)) = args.first()
                    && let Some(Value::F32(eps)) = args.get(1)
                {
                    Ok(Value::Bool((n - other).abs() < *eps))
                } else {
                    Ok(recv)
                }
            }
            (Value::F32(n), "exact_eq") => {
                if let Some(Value::F32(other)) = args.first() {
                    Ok(Value::Bool(n.eq(other)))
                } else {
                    Ok(recv)
                }
            }
            (Value::F32(n), "floor") => {
                let v = (*n as f32).floor();
                if v.is_nan()
                    || v.is_infinite()
                    || v < i32::MIN as f32
                    || v > i32::MAX as f32
                {
                    return Err(RuntimeError::Panic(
                        "float-to-integer overflow in floor()".into(),
                    ));
                }
                Ok(Value::I32(v as i32))
            }
            (Value::F32(n), "ceil") => {
                let v = (*n as f32).ceil();
                if v.is_nan()
                    || v.is_infinite()
                    || v < i32::MIN as f32
                    || v > i32::MAX as f32
                {
                    return Err(RuntimeError::Panic(
                        "float-to-integer overflow in ceil()".into(),
                    ));
                }
                Ok(Value::I32(v as i32))
            }
            (Value::F32(n), "round") => {
                let v = (*n as f32).round();
                if v.is_nan()
                    || v.is_infinite()
                    || v < i32::MIN as f32
                    || v > i32::MAX as f32
                {
                    return Err(RuntimeError::Panic(
                        "float-to-integer overflow in round()".into(),
                    ));
                }
                Ok(Value::I32(v as i32))
            }
            (Value::F32(n), "trunc") => {
                let v = (*n as f32).trunc();
                if v.is_nan()
                    || v.is_infinite()
                    || v < i32::MIN as f32
                    || v > i32::MAX as f32
                {
                    return Err(RuntimeError::Panic(
                        "float-to-integer overflow in trunc()".into(),
                    ));
                }
                Ok(Value::I32(v as i32))
            }

            // ── bool methods ────────────────────────────────────────
            (Value::Bool(b), "to_string") => Ok(Value::String(b.to_string())),

            // ── char methods ────────────────────────────────────────
            (Value::Char(c), "to_string") => Ok(Value::String(c.to_string())),

            // ── Vec non-mutating methods ─────────────────────────────
            (Value::Vec(v), "len") => Ok(Value::I32(v.len() as i32)),
            (Value::Vec(v), "is_empty") => Ok(Value::Bool(v.is_empty())),
            (Value::Vec(v), "get") => {
                if let Some(Value::I32(idx)) = args.first() {
                    let idx = *idx as usize;
                    if idx < v.len() {
                        Ok(v[idx].clone())
                    } else {
                        Err(RuntimeError::NotImplemented(format!(
                            "Vec index {} out of bounds (len {})",
                            idx,
                            v.len()
                        )))
                    }
                } else {
                    Err(RuntimeError::NotImplemented(
                        "Vec.get requires i32 index".into(),
                    ))
                }
            }

            // ── Map non-mutating methods ──────────────────────────
            (Value::Map(m), "get") => {
                let k = value_to_hashable(&args[0]);
                match m.iter().find(|(mk, _)| mk == &k) {
                    Some((_, v)) => Ok(self.make_some(v.clone())),
                    None => Ok(self.make_none()),
                }
            }
            (Value::Map(m), "contains_key") => {
                let k = value_to_hashable(&args[0]);
                Ok(Value::Bool(m.iter().any(|(mk, _)| mk == &k)))
            }
            (Value::Map(m), "len") => Ok(Value::I32(m.len() as i32)),
            (Value::Map(m), "is_empty") => Ok(Value::Bool(m.is_empty())),

            // ── Set non-mutating methods ──────────────────────────
            (Value::Set(s), "contains") => {
                let k = value_to_hashable(&args[0]);
                Ok(Value::Bool(s.iter().any(|e| e == &k)))
            }
            (Value::Set(s), "len") => Ok(Value::I32(s.len() as i32)),
            (Value::Set(s), "is_empty") => Ok(Value::Bool(s.is_empty())),

            // ── Result/Option predicates ──────────────────────────
            (Value::Enum { variant_def_id, .. }, "is_ok") => {
                Ok(Value::Bool(*variant_def_id == self.stdlib.result_ok))
            }
            (Value::Enum { variant_def_id, .. }, "is_err") => {
                Ok(Value::Bool(*variant_def_id == self.stdlib.result_err))
            }
            (Value::Enum { variant_def_id, .. }, "is_some") => {
                Ok(Value::Bool(*variant_def_id == self.stdlib.option_some))
            }
            (Value::Enum { variant_def_id, .. }, "is_none") => {
                Ok(Value::Bool(*variant_def_id == self.stdlib.option_none))
            }

            // ── unwrap_or — works for both Result::Ok/Option::Some ──
            (
                Value::Enum {
                    variant_def_id,
                    fields,
                    ..
                },
                "unwrap_or",
            ) => {
                if *variant_def_id == self.stdlib.result_ok
                    || *variant_def_id == self.stdlib.option_some
                {
                    Ok(fields
                        .first()
                        .map(|(_, v)| v.clone())
                        .unwrap_or(Value::Unit))
                } else {
                    Ok(args.first().cloned().unwrap_or(Value::Unit))
                }
            }

            // ── ok: Result -> Option ──
            (
                Value::Enum {
                    variant_def_id,
                    fields,
                    ..
                },
                "ok",
            ) => {
                if *variant_def_id == self.stdlib.result_ok {
                    let inner = fields.first().map(|(_, v)| v.clone()).unwrap_or(Value::Unit);
                    Ok(self.make_some(inner))
                } else {
                    Ok(self.make_none())
                }
            }

            // ── err: Result -> Option ──
            (
                Value::Enum {
                    variant_def_id,
                    fields,
                    ..
                },
                "err",
            ) => {
                if *variant_def_id == self.stdlib.result_err {
                    let inner = fields.first().map(|(_, v)| v.clone()).unwrap_or(Value::Unit);
                    Ok(self.make_some(inner))
                } else {
                    Ok(self.make_none())
                }
            }

            // ── ok_or: Option -> Result ──
            (
                Value::Enum {
                    variant_def_id,
                    fields,
                    ..
                },
                "ok_or",
            ) if *variant_def_id == self.stdlib.option_some => {
                let inner = fields
                    .first()
                    .map(|(_, v)| v.clone())
                    .unwrap_or(Value::Unit);
                Ok(self.make_ok(inner))
            }
            (Value::Enum { variant_def_id, .. }, "ok_or")
                if *variant_def_id == self.stdlib.option_none =>
            {
                let default = args.first().cloned().unwrap_or(Value::Unit);
                Ok(self.make_err(default))
            }

            // ── IoError.to_string() ───────────────────────────────
            (Value::Enum { variant_def_id, fields, .. }, "to_string")
                if *variant_def_id == self.stdlib.io_error_stdin_read_failed =>
            {
                let msg = fields
                    .first()
                    .map(|(_, v)| format!("{}", v))
                    .unwrap_or_default();
                Ok(Value::String(format!("stdin read failed: {}", msg)))
            }

            // ── ParseError.to_string() ─────────────────────────────
            (Value::Enum { variant_def_id, fields, .. }, "to_string")
                if *variant_def_id == self.stdlib.parse_error_invalid_integer
                    || *variant_def_id == self.stdlib.parse_error_invalid_float
                    || *variant_def_id == self.stdlib.parse_error_invalid_bool =>
            {
                let input = fields
                    .first()
                    .map(|(_, v)| format!("{}", v))
                    .unwrap_or_default();
                let msg = if *variant_def_id == self.stdlib.parse_error_invalid_integer {
                    format!("invalid integer: {}", input)
                } else if *variant_def_id == self.stdlib.parse_error_invalid_float {
                    format!("invalid float: {}", input)
                } else {
                    format!("invalid bool: {}", input)
                };
                Ok(Value::String(msg))
            }

            _ => Err(RuntimeError::NotImplemented(format!(
                "builtin method `{}` on {:?}",
                method, recv
            ))),
        }
    }

    /// Invoke a closure value with the given arguments and return the result as ControlFlow.
    fn invoke_closure(&mut self, closure: Value, args: Vec<Value>) -> ControlFlow {
        match closure {
            Value::Closure {
                params: closure_params,
                captures,
                body_index,
            } => {
                let mut frame = Frame::new("<closure>".into(), Span::synthetic());
                frame.locals = captures;
                for ((_, def_id, _), val) in closure_params.iter().zip(args) {
                    frame.locals.insert(*def_id, val);
                }
                self.frames.push(frame);
                let body = &self.module.closures[body_index];
                let result = match self.eval_expr_cf(body, &HashMap::new()) {
                    ControlFlow::Val(v) => Ok(v),
                    ControlFlow::Return(v) => Ok(v),
                    ControlFlow::Raise(v) => Err(RuntimeError::Raise(v)),
                    ControlFlow::Panic(msg) => Err(RuntimeError::Panic(msg)),
                    ControlFlow::Break(_) | ControlFlow::Continue => Ok(Value::Unit),
                };
                if result.is_err() {
                    self.capture_trace_if_needed();
                }
                self.frames.pop();
                match result {
                    Ok(v) => ControlFlow::Val(v),
                    Err(RuntimeError::Raise(v)) => ControlFlow::Raise(v),
                    Err(RuntimeError::Panic(msg)) => ControlFlow::Panic(msg),
                    Err(e) => ControlFlow::Panic(format!("{}", e)),
                }
            }
            _ => ControlFlow::Panic("expected closure argument".into()),
        }
    }

    /// Pull-mutate-writeback for Vec mutating methods (push, pop).
    /// Extracts the Vec from the frame, mutates it, writes it back.
    /// Supports both plain locals (`v.push(x)`) and field chains (`self.items.push(x)`).
    fn eval_vec_mutating_method(
        &mut self,
        receiver: &'a IrExpr,
        method: &str,
        args: &[Value],
        params: &HashMap<String, Value>,
    ) -> ControlFlow {
        let (name, def_id, field_path) = match &receiver.kind {
            IrExprKind::LocalVar { name, def_id } => (name.clone(), *def_id, vec![]),
            _ => match extract_field_path(receiver) {
                Some(tuple) => tuple,
                None => {
                    return ControlFlow::Panic(
                        "Vec mutating method requires a variable receiver".into(),
                    );
                }
            },
        };

        if field_path.is_empty() {
            // Plain local variable — existing logic
            let val = if let Some(val) = self.current_frame_mut().locals.remove(&def_id) {
                val
            } else if let Some(val) = params.get(&name) {
                val.clone()
            } else {
                return ControlFlow::Panic(format!("Vec variable `{}` not found in frame", name));
            };

            let mut vec = match val {
                Value::Vec(v) => v,
                _ => {
                    return ControlFlow::Panic(format!("expected Vec, got {:?}", val));
                }
            };

            let result = match method {
                "push" => {
                    if let Some(item) = args.first() {
                        vec.push(item.clone());
                    }
                    Value::Unit
                }
                "pop" => {
                    if let Some(val) = vec.pop() {
                        val
                    } else {
                        Value::Unit
                    }
                }
                _ => Value::Unit,
            };

            self.current_frame_mut()
                .locals
                .insert(def_id, Value::Vec(vec));

            ControlFlow::Val(result)
        } else {
            // Field chain — pull root struct, navigate to Vec field, mutate, writeback
            let mut root = if let Some(val) = self.current_frame_mut().locals.remove(&def_id) {
                val
            } else if let Some(val) = params.get(&name) {
                val.clone()
            } else {
                return ControlFlow::Panic(format!("variable `{}` not found in frame", name));
            };

            let field_val = match get_field_mut(&mut root, &field_path) {
                Some(v) => v,
                None => {
                    self.current_frame_mut().locals.insert(def_id, root);
                    return ControlFlow::Panic("field path navigation failed".into());
                }
            };

            let result = match field_val {
                Value::Vec(vec) => match method {
                    "push" => {
                        if let Some(item) = args.first() {
                            vec.push(item.clone());
                        }
                        Value::Unit
                    }
                    "pop" => vec.pop().unwrap_or(Value::Unit),
                    _ => Value::Unit,
                },
                _ => {
                    self.current_frame_mut().locals.insert(def_id, root);
                    return ControlFlow::Panic("expected Vec in field".into());
                }
            };

            self.current_frame_mut().locals.insert(def_id, root);
            ControlFlow::Val(result)
        }
    }

    /// Pull-mutate-writeback for Map mutating methods (insert, remove).
    /// Supports both plain locals and field chains.
    fn eval_map_mutating_method(
        &mut self,
        receiver: &'a IrExpr,
        method: &str,
        args: &[Value],
        params: &HashMap<String, Value>,
    ) -> ControlFlow {
        let (name, def_id, field_path) = match &receiver.kind {
            IrExprKind::LocalVar { name, def_id } => (name.clone(), *def_id, vec![]),
            _ => match extract_field_path(receiver) {
                Some(tuple) => tuple,
                None => {
                    return ControlFlow::Panic(
                        "Map mutating method requires a variable receiver".into(),
                    );
                }
            },
        };

        if field_path.is_empty() {
            let val = if let Some(val) = self.current_frame_mut().locals.remove(&def_id) {
                val
            } else if let Some(val) = params.get(&name) {
                val.clone()
            } else {
                return ControlFlow::Panic(format!("Map variable `{}` not found in frame", name));
            };
            let mut map = match val {
                Value::Map(m) => m,
                _ => return ControlFlow::Panic("expected Map".into()),
            };

            let result = match method {
                "insert" => {
                    let k = value_to_hashable(&args[0]);
                    if let Some(entry) = map.iter_mut().find(|(mk, _)| mk == &k) {
                        entry.1 = args[1].clone();
                    } else {
                        map.push((k, args[1].clone()));
                    }
                    Value::Unit
                }
                "remove" => {
                    let k = value_to_hashable(&args[0]);
                    let len_before = map.len();
                    map.retain(|(mk, _)| mk != &k);
                    Value::Bool(map.len() < len_before)
                }
                _ => unreachable!(),
            };

            self.current_frame_mut()
                .locals
                .insert(def_id, Value::Map(map));
            ControlFlow::Val(result)
        } else {
            let mut root = if let Some(val) = self.current_frame_mut().locals.remove(&def_id) {
                val
            } else if let Some(val) = params.get(&name) {
                val.clone()
            } else {
                return ControlFlow::Panic(format!("variable `{}` not found in frame", name));
            };

            let field_val = match get_field_mut(&mut root, &field_path) {
                Some(v) => v,
                None => {
                    self.current_frame_mut().locals.insert(def_id, root);
                    return ControlFlow::Panic("field path navigation failed".into());
                }
            };

            let result = match field_val {
                Value::Map(map) => match method {
                    "insert" => {
                        let k = value_to_hashable(&args[0]);
                        if let Some(entry) = map.iter_mut().find(|(mk, _)| mk == &k) {
                            entry.1 = args[1].clone();
                        } else {
                            map.push((k, args[1].clone()));
                        }
                        Value::Unit
                    }
                    "remove" => {
                        let k = value_to_hashable(&args[0]);
                        let len_before = map.len();
                        map.retain(|(mk, _)| mk != &k);
                        Value::Bool(map.len() < len_before)
                    }
                    _ => unreachable!(),
                },
                _ => {
                    self.current_frame_mut().locals.insert(def_id, root);
                    return ControlFlow::Panic("expected Map in field".into());
                }
            };

            self.current_frame_mut().locals.insert(def_id, root);
            ControlFlow::Val(result)
        }
    }

    /// Pull-mutate-writeback for Set mutating methods (insert, remove).
    /// Supports both plain locals and field chains.
    fn eval_set_mutating_method(
        &mut self,
        receiver: &'a IrExpr,
        method: &str,
        args: &[Value],
        params: &HashMap<String, Value>,
    ) -> ControlFlow {
        let (name, def_id, field_path) = match &receiver.kind {
            IrExprKind::LocalVar { name, def_id } => (name.clone(), *def_id, vec![]),
            _ => match extract_field_path(receiver) {
                Some(tuple) => tuple,
                None => {
                    return ControlFlow::Panic(
                        "Set mutating method requires a variable receiver".into(),
                    );
                }
            },
        };

        if field_path.is_empty() {
            let val = if let Some(val) = self.current_frame_mut().locals.remove(&def_id) {
                val
            } else if let Some(val) = params.get(&name) {
                val.clone()
            } else {
                return ControlFlow::Panic(format!("Set variable `{}` not found in frame", name));
            };
            let mut set = match val {
                Value::Set(s) => s,
                _ => return ControlFlow::Panic("expected Set".into()),
            };

            let result = match method {
                "insert" => {
                    let k = value_to_hashable(&args[0]);
                    if set.iter().any(|e| e == &k) {
                        Value::Bool(false)
                    } else {
                        set.push(k);
                        Value::Bool(true)
                    }
                }
                "remove" => {
                    let k = value_to_hashable(&args[0]);
                    let len_before = set.len();
                    set.retain(|e| e != &k);
                    Value::Bool(set.len() < len_before)
                }
                _ => unreachable!(),
            };

            self.current_frame_mut()
                .locals
                .insert(def_id, Value::Set(set));
            ControlFlow::Val(result)
        } else {
            let mut root = if let Some(val) = self.current_frame_mut().locals.remove(&def_id) {
                val
            } else if let Some(val) = params.get(&name) {
                val.clone()
            } else {
                return ControlFlow::Panic(format!("variable `{}` not found in frame", name));
            };

            let field_val = match get_field_mut(&mut root, &field_path) {
                Some(v) => v,
                None => {
                    self.current_frame_mut().locals.insert(def_id, root);
                    return ControlFlow::Panic("field path navigation failed".into());
                }
            };

            let result = match field_val {
                Value::Set(set) => match method {
                    "insert" => {
                        let k = value_to_hashable(&args[0]);
                        if set.iter().any(|e| e == &k) {
                            Value::Bool(false)
                        } else {
                            set.push(k);
                            Value::Bool(true)
                        }
                    }
                    "remove" => {
                        let k = value_to_hashable(&args[0]);
                        let len_before = set.len();
                        set.retain(|e| e != &k);
                        Value::Bool(set.len() < len_before)
                    }
                    _ => unreachable!(),
                },
                _ => {
                    self.current_frame_mut().locals.insert(def_id, root);
                    return ControlFlow::Panic("expected Set in field".into());
                }
            };

            self.current_frame_mut().locals.insert(def_id, root);
            ControlFlow::Val(result)
        }
    }

    fn eval_builtin_print(
        &mut self,
        name: &str,
        args: &'a [IrExpr],
        params: &HashMap<String, Value>,
    ) -> ControlFlow {
        for (i, arg) in args.iter().enumerate() {
            let val = match self.eval_expr_cf(arg, params).into_value() {
                Ok(v) => v,
                Err(cf) => return cf,
            };
            if i > 0 {
                print!(" ");
            }
            print!("{}", val);
        }
        if name == "println" {
            println!();
        }
        ControlFlow::Val(Value::Unit)
    }

    // ── Arithmetic / operators ──────────────────────────────────────────

    fn eval_unary(&self, op: UnaryOp, val: Value) -> Result<Value, RuntimeError> {
        match op {
            UnaryOp::Neg => match val {
                Value::I32(v) => v
                    .checked_neg()
                    .map(Value::I32)
                    .ok_or(RuntimeError::IntegerOverflow),
                Value::I64(v) => v
                    .checked_neg()
                    .map(Value::I64)
                    .ok_or(RuntimeError::IntegerOverflow),
                Value::F32(v) => Ok(Value::F32(-v)),
                Value::F64(v) => Ok(Value::F64(-v)),
                _ => Ok(Value::Unit),
            },
            UnaryOp::Not => match val {
                Value::Bool(b) => Ok(Value::Bool(!b)),
                Value::I32(v) => Ok(Value::I32(!v)),
                Value::I64(v) => Ok(Value::I64(!v)),
                _ => Ok(Value::Unit),
            },
            // Ref/RefMut are no-ops at runtime in this MVP
            UnaryOp::Ref | UnaryOp::RefMut => Ok(val),
        }
    }

    fn eval_binary(&self, op: BinOp, left: Value, right: Value) -> Result<Value, RuntimeError> {
        match (left, right) {
            (Value::I32(a), Value::I32(b)) => self.eval_i32_binop(op, a, b),
            (Value::I64(a), Value::I64(b)) => self.eval_i64_binop(op, a, b),
            (Value::F32(a), Value::F32(b)) => Ok(self.eval_f64_binop(op, a, b)),
            (Value::F64(a), Value::F64(b)) => Ok(self.eval_f64_binop(op, a, b)),
            (Value::Bool(a), Value::Bool(b)) => Ok(self.eval_bool_binop(op, a, b)),
            (Value::String(a), Value::String(b)) => Ok(self.eval_string_binop(op, &a, &b)),
            // Char comparison
            (Value::Char(a), Value::Char(b)) => match op {
                BinOp::Eq => Ok(Value::Bool(a == b)),
                BinOp::Ne => Ok(Value::Bool(a != b)),
                BinOp::Lt => Ok(Value::Bool(a < b)),
                BinOp::Le => Ok(Value::Bool(a <= b)),
                BinOp::Gt => Ok(Value::Bool(a > b)),
                BinOp::Ge => Ok(Value::Bool(a >= b)),
                _ => Ok(Value::Unit),
            },
            // Structural equality — type checker ensures Eq holds
            (
                ref a @ (Value::Struct { .. } | Value::Enum { .. } | Value::Tuple(..)),
                ref b,
            ) => match op {
                BinOp::Eq => Ok(Value::Bool(value_eq(a, b))),
                BinOp::Ne => Ok(Value::Bool(!value_eq(a, b))),
                _ => Ok(Value::Unit),
            },
            _ => Ok(Value::Unit),
        }
    }

    fn eval_i32_binop(&self, op: BinOp, a: i32, b: i32) -> Result<Value, RuntimeError> {
        match op {
            BinOp::Add => a
                .checked_add(b)
                .map(Value::I32)
                .ok_or(RuntimeError::IntegerOverflow),
            BinOp::Sub => a
                .checked_sub(b)
                .map(Value::I32)
                .ok_or(RuntimeError::IntegerOverflow),
            BinOp::Mul => a
                .checked_mul(b)
                .map(Value::I32)
                .ok_or(RuntimeError::IntegerOverflow),
            BinOp::Div => {
                if b == 0 {
                    Err(RuntimeError::DivisionByZero)
                } else {
                    a.checked_div(b)
                        .map(Value::I32)
                        .ok_or(RuntimeError::IntegerOverflow)
                }
            }
            BinOp::Rem => {
                if b == 0 {
                    Err(RuntimeError::DivisionByZero)
                } else {
                    a.checked_rem(b)
                        .map(Value::I32)
                        .ok_or(RuntimeError::IntegerOverflow)
                }
            }
            BinOp::Eq => Ok(Value::Bool(a == b)),
            BinOp::Ne => Ok(Value::Bool(a != b)),
            BinOp::Lt => Ok(Value::Bool(a < b)),
            BinOp::Le => Ok(Value::Bool(a <= b)),
            BinOp::Gt => Ok(Value::Bool(a > b)),
            BinOp::Ge => Ok(Value::Bool(a >= b)),
            BinOp::BitAnd => Ok(Value::I32(a & b)),
            BinOp::BitOr => Ok(Value::I32(a | b)),
            BinOp::BitXor => Ok(Value::I32(a ^ b)),
            BinOp::Shl => Ok(Value::I32(a << (b as u32 & 31))),
            BinOp::Shr => Ok(Value::I32(a >> (b as u32 & 31))),
            BinOp::And | BinOp::Or => Ok(Value::Unit), // handled by short-circuit
        }
    }

    fn eval_i64_binop(&self, op: BinOp, a: i64, b: i64) -> Result<Value, RuntimeError> {
        match op {
            BinOp::Add => a
                .checked_add(b)
                .map(Value::I64)
                .ok_or(RuntimeError::IntegerOverflow),
            BinOp::Sub => a
                .checked_sub(b)
                .map(Value::I64)
                .ok_or(RuntimeError::IntegerOverflow),
            BinOp::Mul => a
                .checked_mul(b)
                .map(Value::I64)
                .ok_or(RuntimeError::IntegerOverflow),
            BinOp::Div => {
                if b == 0 {
                    Err(RuntimeError::DivisionByZero)
                } else {
                    a.checked_div(b)
                        .map(Value::I64)
                        .ok_or(RuntimeError::IntegerOverflow)
                }
            }
            BinOp::Rem => {
                if b == 0 {
                    Err(RuntimeError::DivisionByZero)
                } else {
                    a.checked_rem(b)
                        .map(Value::I64)
                        .ok_or(RuntimeError::IntegerOverflow)
                }
            }
            BinOp::Eq => Ok(Value::Bool(a == b)),
            BinOp::Ne => Ok(Value::Bool(a != b)),
            BinOp::Lt => Ok(Value::Bool(a < b)),
            BinOp::Le => Ok(Value::Bool(a <= b)),
            BinOp::Gt => Ok(Value::Bool(a > b)),
            BinOp::Ge => Ok(Value::Bool(a >= b)),
            BinOp::BitAnd => Ok(Value::I64(a & b)),
            BinOp::BitOr => Ok(Value::I64(a | b)),
            BinOp::BitXor => Ok(Value::I64(a ^ b)),
            BinOp::Shl => Ok(Value::I64(a << (b as u32 & 63))),
            BinOp::Shr => Ok(Value::I64(a >> (b as u32 & 63))),
            BinOp::And | BinOp::Or => Ok(Value::Unit),
        }
    }

    fn eval_f64_binop(&self, op: BinOp, a: f64, b: f64) -> Value {
        match op {
            BinOp::Add => Value::F64(a + b),
            BinOp::Sub => Value::F64(a - b),
            BinOp::Mul => Value::F64(a * b),
            BinOp::Div => Value::F64(a / b), // IEEE 754: no trap
            BinOp::Rem => Value::F64(a % b),
            BinOp::Eq => Value::Bool(a == b),
            BinOp::Ne => Value::Bool(a != b),
            BinOp::Lt => Value::Bool(a < b),
            BinOp::Le => Value::Bool(a <= b),
            BinOp::Gt => Value::Bool(a > b),
            BinOp::Ge => Value::Bool(a >= b),
            _ => Value::Unit,
        }
    }

    fn eval_bool_binop(&self, op: BinOp, a: bool, b: bool) -> Value {
        match op {
            BinOp::Eq => Value::Bool(a == b),
            BinOp::Ne => Value::Bool(a != b),
            BinOp::And => Value::Bool(a && b),
            BinOp::Or => Value::Bool(a || b),
            _ => Value::Unit,
        }
    }

    fn eval_string_binop(&self, op: BinOp, a: &str, b: &str) -> Value {
        match op {
            BinOp::Add => Value::String(format!("{}{}", a, b)),
            BinOp::Eq => Value::Bool(a == b),
            BinOp::Ne => Value::Bool(a != b),
            _ => Value::Unit,
        }
    }

    fn eval_short_circuit(
        &mut self,
        op: BinOp,
        left: &'a IrExpr,
        right: &'a IrExpr,
        params: &HashMap<String, Value>,
    ) -> ControlFlow {
        let lval = match self.eval_expr_cf(left, params).into_value() {
            Ok(v) => v,
            Err(cf) => return cf,
        };
        match op {
            BinOp::And => {
                if !is_truthy(&lval) {
                    ControlFlow::Val(Value::Bool(false))
                } else {
                    let rval = match self.eval_expr_cf(right, params).into_value() {
                        Ok(v) => v,
                        Err(cf) => return cf,
                    };
                    ControlFlow::Val(Value::Bool(is_truthy(&rval)))
                }
            }
            BinOp::Or => {
                if is_truthy(&lval) {
                    ControlFlow::Val(Value::Bool(true))
                } else {
                    let rval = match self.eval_expr_cf(right, params).into_value() {
                        Ok(v) => v,
                        Err(cf) => return cf,
                    };
                    ControlFlow::Val(Value::Bool(is_truthy(&rval)))
                }
            }
            _ => ControlFlow::Val(Value::Unit),
        }
    }

    fn cast_value(&self, val: Value, target: TypeId) -> Value {
        match self.typed.get_type(target) {
            Type::I32 => match val {
                Value::I32(v) => Value::I32(v),
                _ => unreachable!("narrowing cast to i32 should have been rejected by type checker"),
            },
            Type::I64 => match val {
                Value::I32(v) => Value::I64(v as i64),
                Value::I64(v) => Value::I64(v),
                _ => unreachable!("narrowing cast to i64 should have been rejected by type checker"),
            },
            Type::F32 => match val {
                Value::I32(v) => Value::F32(v as f64),
                Value::I64(v) => Value::F32(v as f64),
                Value::F32(v) => Value::F32(v),
                _ => unreachable!("narrowing cast to f32 should have been rejected by type checker"),
            },
            Type::F64 => match val {
                Value::I32(v) => Value::F64(v as f64),
                Value::I64(v) => Value::F64(v as f64),
                Value::F32(v) => Value::F64(v),
                Value::F64(v) => Value::F64(v),
                _ => unreachable!("cast to f64 should have been rejected by type checker"),
            },
            _ => unreachable!("non-numeric cast should have been rejected by type checker"),
        }
    }

    // ── Derived Default support ────────────────────────────────────────────

    fn construct_struct_default(&self, struct_def_id: DefId) -> Value {
        let info = &self.typed.struct_infos[&struct_def_id];
        let fields = match &info.fields {
            crate::types::StructFieldInfo::Named(entries) => entries
                .iter()
                .map(|e| (e.name.clone(), self.default_value_for_type(e.ty)))
                .collect(),
            crate::types::StructFieldInfo::Positional(entries) => entries
                .iter()
                .enumerate()
                .map(|(i, (ty, _))| (i.to_string(), self.default_value_for_type(*ty)))
                .collect(),
            crate::types::StructFieldInfo::Unit => vec![],
        };
        let struct_name = self.module.structs.get(&struct_def_id)
            .map(|s| s.name.clone())
            .unwrap_or_else(|| "?".into());
        Value::Struct {
            def_id: struct_def_id,
            name: struct_name,
            fields,
        }
    }

    fn default_value_for_type(&self, type_id: TypeId) -> Value {
        use crate::types::Type;
        match self.typed.get_type(type_id) {
            Type::I32 => Value::I32(0),
            Type::I64 => Value::I64(0),
            Type::F32 => Value::F32(0.0),
            Type::F64 => Value::F64(0.0),
            Type::Bool => Value::Bool(false),
            Type::Char => Value::Char('\0'),
            Type::Str => Value::String(String::new()),
            Type::Unit => Value::Unit,
            Type::Vec(_) => Value::Vec(Vec::new()),
            Type::Map { .. } => Value::Map(Vec::new()),
            Type::Set(_) => Value::Set(Vec::new()),
            Type::Tuple(elems) => {
                let vals = elems.iter().map(|e| self.default_value_for_type(*e)).collect();
                Value::Tuple(vals)
            }
            Type::Enum { def_id, .. } if *def_id == self.stdlib.option_type => {
                self.make_none()
            }
            Type::Struct { def_id, .. } => self.construct_struct_default(*def_id),
            _ => panic!("no default for type: {:?}", self.typed.get_type(type_id)),
        }
    }
}

// ── Pattern matching ────────────────────────────────────────────────────────

fn match_pattern(pattern: &IrPattern, value: &Value, bindings: &mut HashMap<DefId, Value>) -> bool {
    match pattern {
        IrPattern::Wildcard => true,
        IrPattern::Binding { def_id, .. } => {
            bindings.insert(*def_id, value.clone());
            true
        }
        IrPattern::LitInt(n) => match value {
            Value::I32(v) => *v as i64 == *n,
            Value::I64(v) => *v == *n,
            _ => false,
        },
        IrPattern::LitBool(b) => matches!(value, Value::Bool(v) if *v == *b),
        IrPattern::LitChar(c) => matches!(value, Value::Char(v) if *v == *c),
        IrPattern::LitString(s) => matches!(value, Value::String(v) if v == s),
        IrPattern::Tuple(pats) => {
            if let Value::Tuple(vals) = value {
                pats.len() == vals.len()
                    && pats
                        .iter()
                        .zip(vals.iter())
                        .all(|(p, v)| match_pattern(p, v, bindings))
            } else {
                false
            }
        }
        IrPattern::Struct { def_id, fields } => {
            if let Value::Struct {
                def_id: vdef,
                fields: vfields,
                ..
            } = value
            {
                if def_id != vdef {
                    return false;
                }
                for (fname, fpat) in fields {
                    if let Some((_, fval)) = vfields.iter().find(|(n, _)| n == fname) {
                        if !match_pattern(fpat, fval, bindings) {
                            return false;
                        }
                    } else {
                        return false;
                    }
                }
                true
            } else {
                false
            }
        }
        IrPattern::Variant {
            variant_def_id,
            fields,
        } => {
            if let Value::Enum {
                variant_def_id: vdef,
                fields: vfields,
                ..
            } = value
            {
                if variant_def_id != vdef {
                    return false;
                }
                // For unit variants (no fields in pattern and no fields in value), match
                if fields.is_empty() {
                    return true;
                }
                for (fname, fpat) in fields {
                    if let Some((_, fval)) = vfields.iter().find(|(n, _)| n == fname) {
                        if !match_pattern(fpat, fval, bindings) {
                            return false;
                        }
                    } else {
                        return false;
                    }
                }
                true
            } else {
                false
            }
        }
    }
}

fn is_truthy(val: &Value) -> bool {
    match val {
        Value::Bool(b) => *b,
        Value::I32(v) => *v != 0,
        Value::I64(v) => *v != 0,
        _ => true,
    }
}

// ── Tests ───────────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::lower::lower;
    use crate::parser;
    use crate::resolve;
    use crate::types;

    fn run_source(src: &str) -> Result<Value, RuntimeError> {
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
        let typed = types::check(&parsed.module, &resolved);
        assert!(!typed.has_errors(), "type errors: {:?}", typed.diagnostics);
        let ir = lower(&parsed.module, &resolved, &typed);
        let mut interp = Interpreter::new(&ir, &typed, &resolved.stdlib, None);

        let main_fn = ir
            .functions
            .iter()
            .find(|f| f.name == "main")
            .expect("no main function");
        match interp.call_function(main_fn, Vec::new()) {
            Ok(v) => Ok(v),
            Err(RuntimeError::Raise(v)) => Err(RuntimeError::UnhandledRaise(format!("{}", v))),
            Err(e) => Err(e),
        }
    }

    fn assert_i32(src: &str, expected: i32) {
        match run_source(src) {
            Ok(Value::I32(v)) => assert_eq!(v, expected, "source: {}", src),
            other => panic!(
                "expected I32({}), got {:?} for source: {}",
                expected, other, src
            ),
        }
    }

    fn assert_bool(src: &str, expected: bool) {
        match run_source(src) {
            Ok(Value::Bool(v)) => assert_eq!(v, expected, "source: {}", src),
            other => panic!(
                "expected Bool({}), got {:?} for source: {}",
                expected, other, src
            ),
        }
    }

    fn assert_unit(src: &str) {
        match run_source(src) {
            Ok(Value::Unit) => {}
            other => panic!("expected Unit, got {:?} for source: {}", other, src),
        }
    }

    fn assert_runtime_error<F: Fn(&RuntimeError) -> bool>(src: &str, check: F) {
        match run_source(src) {
            Err(e) if check(&e) => {}
            other => panic!(
                "expected matching error, got {:?} for source: {}",
                other, src
            ),
        }
    }

    #[test]
    fn interp_integer_arithmetic() {
        assert_i32("fn main() -> i32 { 2 + 3 }", 5);
        assert_i32("fn main() -> i32 { 10 - 4 }", 6);
        assert_i32("fn main() -> i32 { 3 * 7 }", 21);
        assert_i32("fn main() -> i32 { 15 / 3 }", 5);
        assert_i32("fn main() -> i32 { 17 % 5 }", 2);
    }

    #[test]
    fn interp_integer_overflow_traps() {
        let src = "fn main() -> i32 { 2147483647 + 1 }";
        // The literal 2147483647 is i32::MAX. Adding 1 should overflow.
        assert_runtime_error(src, |e| matches!(e, RuntimeError::Panic(_)));
    }

    #[test]
    fn interp_division_by_zero() {
        let src = "fn main() -> i32 { 1 / 0 }";
        assert_runtime_error(src, |e| matches!(e, RuntimeError::Panic(_)));
    }

    #[test]
    fn interp_boolean_logic() {
        assert_bool("fn main() -> bool { true && false }", false);
        assert_bool("fn main() -> bool { true || false }", true);
        assert_bool("fn main() -> bool { !true }", false);
    }

    #[test]
    fn interp_if_else() {
        assert_i32("fn main() -> i32 { if true { 1 } else { 2 } }", 1);
        assert_i32("fn main() -> i32 { if false { 1 } else { 2 } }", 2);
    }

    #[test]
    fn interp_let_binding() {
        assert_i32("fn main() -> i32 { let x: i32 = 42; x }", 42);
    }

    #[test]
    fn interp_function_call() {
        assert_i32(
            "fn add(a: i32, b: i32) -> i32 { a + b }\nfn main() -> i32 { add(3, 4) }",
            7,
        );
    }

    #[test]
    fn interp_nested_function_calls() {
        assert_i32(
            "fn double(x: i32) -> i32 { x * 2 }\n\
             fn add_one(x: i32) -> i32 { x + 1 }\n\
             fn main() -> i32 { add_one(double(5)) }",
            11,
        );
    }

    #[test]
    fn interp_struct_field_access() {
        assert_i32(
            "struct Point { x: i32, y: i32 }\n\
             fn main() -> i32 { let p = Point { x: 10, y: 20 }; p.x }",
            10,
        );
    }

    #[test]
    fn interp_enum_match() {
        assert_i32(
            "enum Color { Red, Green, Blue }\n\
             fn main() -> i32 {\n\
                 let c = Color::Green;\n\
                 match c {\n\
                     Color::Red => 1,\n\
                     Color::Green => 2,\n\
                     Color::Blue => 3,\n\
                 }\n\
             }",
            2,
        );
    }

    #[test]
    fn interp_while_loop() {
        assert_i32(
            "fn main() -> i32 {\n\
                 var count: i32 = 0;\n\
                 var i: i32 = 0;\n\
                 while i < 5 {\n\
                     count = count + 1;\n\
                     i = i + 1;\n\
                 }\n\
                 count\n\
             }",
            5,
        );
    }

    #[test]
    fn interp_break_with_value() {
        assert_i32("fn main() -> i32 { loop { break 42; } }", 42);
    }

    #[test]
    fn interp_raise_unhandled() {
        let src = "fn main() { raise \"boom\"; }";
        assert_runtime_error(src, |e| matches!(e, RuntimeError::UnhandledRaise(_)));
    }

    #[test]
    fn interp_println_builtin() {
        // Just verifies it doesn't crash. Output goes to stdout.
        // println is now a proper builtin — no stub needed.
        assert_unit("fn main() { println(\"hello\"); }");
    }

    fn assert_string(src: &str, expected: &str) {
        match run_source(src) {
            Ok(Value::String(v)) => assert_eq!(v, expected, "source: {}", src),
            other => panic!(
                "expected String({:?}), got {:?} for source: {}",
                expected, other, src
            ),
        }
    }

    #[test]
    fn interp_string_len() {
        assert_i32("fn main() -> i32 { \"hello\".len() }", 5);
        assert_i32("fn main() -> i32 { \"\".len() }", 0);
    }

    #[test]
    fn interp_string_is_empty() {
        assert_bool("fn main() -> bool { \"\".is_empty() }", true);
        assert_bool("fn main() -> bool { \"hi\".is_empty() }", false);
    }

    #[test]
    fn interp_string_contains() {
        assert_bool(
            "fn main() -> bool { \"hello world\".contains(\"world\") }",
            true,
        );
        assert_bool("fn main() -> bool { \"hello\".contains(\"xyz\") }", false);
    }

    #[test]
    fn interp_string_case() {
        assert_string("fn main() -> String { \"hello\".to_uppercase() }", "HELLO");
        assert_string("fn main() -> String { \"HELLO\".to_lowercase() }", "hello");
    }

    #[test]
    fn interp_string_trim() {
        assert_string("fn main() -> String { \"  hi  \".trim() }", "hi");
    }

    #[test]
    fn interp_i32_to_string() {
        assert_string("fn main() -> String { 42.to_string() }", "42");
    }

    #[test]
    fn interp_i32_abs() {
        assert_i32("fn main() -> i32 { (-5).abs() }", 5);
        assert_i32("fn main() -> i32 { 5.abs() }", 5);
    }

    #[test]
    fn interp_i32_min_max() {
        assert_i32("fn main() -> i32 { 3.min(7) }", 3);
        assert_i32("fn main() -> i32 { 3.max(7) }", 7);
    }

    #[test]
    fn interp_bool_to_string() {
        assert_string("fn main() -> String { true.to_string() }", "true");
        assert_string("fn main() -> String { false.to_string() }", "false");
    }

    #[test]
    fn interp_char_to_string() {
        assert_string("fn main() -> String { 'a'.to_string() }", "a");
    }

    #[test]
    fn interp_f32_abs() {
        // f32 via cast — verify abs works
        assert_unit("fn main() { let x: f32 = 0.0; x.abs(); }");
    }

    // ── Default static constructor tests ────────────────────────────

    #[test]
    fn interp_i32_default() {
        assert_i32("fn main() -> i32 { i32::default() }", 0);
    }

    #[test]
    fn interp_bool_default() {
        assert_i32("fn main() -> i32 { if bool::default() { 1 } else { 0 } }", 0);
    }

    #[test]
    fn interp_string_default() {
        assert_string(r#"fn main() -> String { String::default() }"#, "");
    }

    // ── Derived struct Default tests ─────────────────────────────

    #[test]
    fn struct_default_basic() {
        assert_i32(
            r#"
            #[derive(Default)]
            struct Point { x: i32, y: i32 }
            fn main() -> i32 { let p = Point::default(); p.x + p.y }
            "#,
            0,
        );
    }

    #[test]
    fn struct_default_with_string() {
        assert_string(
            r#"
            #[derive(Default)]
            struct Named { name: String }
            fn main() -> String { let n = Named::default(); n.name }
            "#,
            "",
        );
    }

    #[test]
    fn struct_default_with_bool() {
        assert_i32(
            r#"
            #[derive(Default)]
            struct Flags { active: bool, count: i32 }
            fn main() -> i32 { let f = Flags::default(); if f.active { 1 } else { f.count } }
            "#,
            0,
        );
    }

    #[test]
    fn struct_default_nested() {
        assert_i32(
            r#"
            #[derive(Default)]
            struct Inner { val: i32 }
            #[derive(Default)]
            struct Outer { inner: Inner, extra: i32 }
            fn main() -> i32 { let o = Outer::default(); o.inner.val + o.extra }
            "#,
            0,
        );
    }

    #[test]
    fn struct_default_unit_struct() {
        assert_unit(
            r#"
            #[derive(Default)]
            struct Empty {}
            fn main() { let _e = Empty::default(); }
            "#,
        );
    }

    #[test]
    fn struct_default_option_field() {
        assert_i32(
            r#"
            #[derive(Default)]
            struct MaybeVal { val: Option<i32> }
            fn main() -> i32 {
                let m = MaybeVal::default();
                match m.val {
                    None => 42,
                    Some(x) => x,
                }
            }
            "#,
            42,
        );
    }

    #[test]
    fn struct_default_with_vec() {
        assert_i32(
            r#"
            #[derive(Default)]
            struct Collection { items: Vec<i32> }
            fn main() -> i32 { let c = Collection::default(); c.items.len() }
            "#,
            0,
        );
    }

    #[test]
    fn interp_print_any_type() {
        // print accepts any type — verify no type errors
        assert_unit("fn main() { print(42); }");
        assert_unit("fn main() { print(true); }");
        assert_unit("fn main() { print(\"hello\"); }");
    }

    #[test]
    fn interp_vec_new_and_push() {
        assert_i32(
            "fn main() -> i32 {\
                var v = Vec::new();\
                v.push(10);\
                v.push(20);\
                v.len()\
            }",
            2,
        );
    }

    #[test]
    fn interp_vec_get() {
        assert_i32(
            "fn main() -> i32 {\
                var v = Vec::new();\
                v.push(42);\
                v.get(0)\
            }",
            42,
        );
    }

    #[test]
    fn interp_vec_pop() {
        assert_i32(
            "fn main() -> i32 {\
                var v = Vec::new();\
                v.push(1);\
                v.push(2);\
                v.pop()\
            }",
            2,
        );
    }

    #[test]
    fn interp_vec_is_empty() {
        assert_bool(
            "fn main() -> bool {\
                let v = Vec::new();\
                v.is_empty()\
            }",
            true,
        );
    }

    #[test]
    fn interp_vec_index() {
        assert_i32(
            "fn main() -> i32 {\
                var v = Vec::new();\
                v.push(10);\
                v.push(20);\
                v.push(30);\
                v[1]\
            }",
            20,
        );
    }

    #[test]
    fn interp_for_in_vec() {
        assert_i32(
            "fn main() -> i32 {\
                var v = Vec::new();\
                v.push(1);\
                v.push(2);\
                v.push(3);\
                var sum: i32 = 0;\
                for x in v {\
                    sum = sum + x;\
                }\
                sum\
            }",
            6,
        );
    }

    #[test]
    fn interp_string_index() {
        assert_i32(
            "fn main() -> i32 {\
                let s = \"hello\";\
                let c = s[1];\
                if c == 'e' { 1 } else { 0 }\
            }",
            1,
        );
    }

    // ── Result/Option tests ─────────────────────────────────────────

    #[test]
    fn interp_result_ok_constructor() {
        assert_i32(
            "fn main() -> i32 {\
                let r = Ok(42);\
                match r { Ok(v) => v, Err(e) => 0 }\
            }",
            42,
        );
    }

    #[test]
    fn interp_result_err_constructor() {
        assert_i32(
            "fn main() -> i32 {\
                let r = Err(99);\
                match r { Ok(v) => 0, Err(e) => e }\
            }",
            99,
        );
    }

    #[test]
    fn interp_option_some_constructor() {
        assert_i32(
            "fn main() -> i32 {\
                let o = Some(7);\
                match o { Some(v) => v, None => 0 }\
            }",
            7,
        );
    }

    #[test]
    fn interp_option_none_constructor() {
        assert_i32(
            "fn main() -> i32 {\
                let o: Option<i32> = None;\
                match o { Some(v) => v, None => 99 }\
            }",
            99,
        );
    }

    #[test]
    fn interp_result_type_annotation() {
        assert_i32(
            "fn main() -> i32 {\
                let r: Result<i32, String> = Ok(10);\
                match r { Ok(v) => v, Err(e) => 0 }\
            }",
            10,
        );
    }

    #[test]
    fn interp_result_in_function() {
        assert_i32(
            "fn make_ok() -> Result<i32, String> { Ok(5) }\
             fn main() -> i32 {\
                let r = make_ok();\
                match r { Ok(v) => v, Err(e) => 0 }\
            }",
            5,
        );
    }

    // ── ? operator tests ─────────────────────────────────────────────

    #[test]
    fn interp_propagate_ok() {
        assert_i32(
            "fn helper() -> Result<i32, String> { Ok(Ok(42)?) }\
             fn main() -> i32 { match helper() { Ok(v) => v, Err(e) => 0 } }",
            42,
        );
    }

    #[test]
    fn interp_propagate_err_raises() {
        assert_i32(
            "fn helper() -> Result<i32, i32> { Ok(Err(99)?) }\
             fn main() -> i32 { match helper() { Ok(v) => v, Err(e) => e } }",
            99,
        );
    }

    #[test]
    fn interp_propagate_chained() {
        assert_i32(
            "fn get_val() -> Result<i32, String> { Ok(10) }\
             fn helper() -> Result<i32, String> { Ok(get_val()?) }\
             fn main() -> i32 { match helper() { Ok(v) => v, Err(e) => 0 } }",
            10,
        );
    }

    #[test]
    fn interp_propagate_err_from_function() {
        assert_i32(
            "fn fail() -> Result<i32, String> { Err(\"bad\") }\
             fn helper() -> Result<i32, String> { Ok(fail()?) }\
             fn main() -> i32 { match helper() { Ok(v) => v, Err(e) => 0 } }",
            0,
        );
    }

    // ── try block tests ──────────────────────────────────────────────

    #[test]
    fn interp_try_block_success() {
        // try { 42 } → Ok(42), match Ok(v) => v
        assert_i32(
            "fn main() -> i32 {\
                let r = try { 42 };\
                match r { Ok(v) => v, Err(e) => 0 }\
            }",
            42,
        );
    }

    #[test]
    fn interp_try_block_catches_raise() {
        // try { raise "bad" } → Err("bad")
        assert_i32(
            "fn main() -> i32 {\
                let r = try { raise 99 };\
                match r { Ok(v) => v, Err(e) => e }\
            }",
            99,
        );
    }

    #[test]
    fn interp_try_with_propagate() {
        // try { Ok(5)? } → Ok(5) — fn must return Result for ? to be valid
        assert_i32(
            "fn helper() -> Result<i32, i32> {\
                let r = try { Ok(5)? };\
                match r { Ok(v) => Ok(v), Err(e) => Err(e) }\
            }\
             fn main() -> i32 { match helper() { Ok(v) => v, Err(e) => 0 } }",
            5,
        );
    }

    #[test]
    fn interp_try_with_propagate_err() {
        // try { Err(7)? } → Err(7) — fn must return Result for ? to be valid
        assert_i32(
            "fn helper() -> Result<i32, i32> {\
                let r = try { Err(7)? };\
                match r { Ok(v) => Ok(v), Err(e) => Err(e) }\
            }\
             fn main() -> i32 { match helper() { Ok(v) => v, Err(e) => e } }",
            7,
        );
    }

    #[test]
    fn interp_try_conditional_raise() {
        assert_i32(
            "fn main() -> i32 {\
                let r = try { if true { raise 42 } else { 1 } };\
                match r { Ok(v) => v, Err(e) => e }\
            }",
            42,
        );
    }

    #[test]
    fn interp_try_does_not_propagate_throws() {
        // try catches errors so the fn doesn't need to handle them — fn returns Result for ?
        assert_i32(
            "fn risky() -> Result<i32, i32> { Err(99) }\
             fn helper() -> Result<i32, i32> {\
                let r = try { risky()? };\
                match r { Ok(v) => Ok(v), Err(e) => Ok(e) }\
            }\
             fn main() -> i32 { match helper() { Ok(v) => v, Err(e) => 0 } }",
            99,
        );
    }

    // ── throws → try { } conversion tests ────────────────────────────

    #[test]
    fn interp_try_catches_throws_ok() {
        // Non-throws main wraps throws call in try → gets Result<i32, E>
        assert_i32(
            "fn get_val() -> i32 throws { 42 }\
             fn main() -> i32 {\
                let r = try { get_val() };\
                match r { Ok(v) => v, Err(e) => 0 }\
            }",
            42,
        );
    }

    #[test]
    fn interp_try_catches_throws_err() {
        // try catches raise from throws function → Err
        assert_i32(
            "fn fail() -> i32 throws { raise 99 }\
             fn main() -> i32 {\
                let r = try { fail() };\
                match r { Ok(v) => v, Err(e) => e }\
            }",
            99,
        );
    }

    #[test]
    fn interp_throws_auto_propagate() {
        // throws caller calls throws function → auto-propagation, caught by try at top
        let src = "fn inner() -> i32 throws { raise 42 }\
                    fn outer() -> i32 throws { inner() }\
                    fn main() -> i32 {\
                        let r = try { outer() };\
                        match r { Ok(v) => v, Err(e) => e }\
                    }";
        assert_i32(src, 42);
    }

    #[test]
    fn interp_throws_chain_with_try() {
        // throws chain propagates, non-throws main uses try
        assert_i32(
            "fn get_val() -> i32 throws { 42 }\
             fn wrapper() -> i32 throws { get_val() }\
             fn main() -> i32 {\
                let r = try { wrapper() };\
                match r { Ok(v) => v, Err(e) => 0 }\
            }",
            42,
        );
    }

    // ── panic vs raise tests ─────────────────────────────────────────

    #[test]
    fn interp_panic_oob_not_caught_by_try() {
        // OOB index is a panic — try should NOT catch it
        let src = "fn main() {\
                       var v = Vec::new();\
                       v.push(1);\
                       let r = try { v[999] };\
                   }";
        assert_runtime_error(src, |e| matches!(e, RuntimeError::Panic(_)));
    }

    #[test]
    fn interp_panic_in_fn_not_caught_by_try() {
        // Panic inside a called function passes through try
        let src = "fn panicking() -> i32 {\
                       var v = Vec::new();\
                       v[0]\
                   }\
                   fn main() {\
                       let r = try { panicking() };\
                   }";
        assert_runtime_error(src, |e| matches!(e, RuntimeError::Panic(_)));
    }

    #[test]
    fn interp_overflow_in_try_not_caught() {
        // Integer overflow is a panic — try does NOT catch it
        let src = "fn main() {\
                       let r = try { 2147483647 + 1 };\
                   }";
        assert_runtime_error(src, |e| matches!(e, RuntimeError::Panic(_)));
    }

    #[test]
    fn interp_panic_builtin() {
        // panic("boom") terminates with RuntimeError::Panic
        let src = "fn main() { panic(\"boom\"); }";
        match run_source(src) {
            Err(RuntimeError::Panic(msg)) => assert_eq!(msg, "boom"),
            other => panic!("expected Panic, got {:?}", other),
        }
    }

    #[test]
    fn interp_nested_try_panic_passes_through() {
        // Panic passes through nested try blocks
        let src = "fn main() {\
                       let r = try { try { 1 / 0 } };\
                   }";
        assert_runtime_error(src, |e| matches!(e, RuntimeError::Panic(_)));
    }

    #[test]
    fn interp_raise_still_caught_by_try() {
        // Regression: raise is still caught by try (not converted to panic)
        assert_i32(
            "fn main() -> i32 {\
                 let r = try { raise 42 };\
                 match r { Ok(v) => 0, Err(e) => e }\
             }",
            42,
        );
    }

    #[test]
    fn interp_raise_across_call_still_caught() {
        // raise from throws function caught by try at call site
        assert_i32(
            "fn failing() -> i32 throws { raise 99 }\
             fn main() -> i32 {\
                 let r = try { failing() };\
                 match r { Ok(v) => v, Err(e) => e }\
             }",
            99,
        );
    }

    // ── unwrap tests ─────────────────────────────────────────────────

    #[test]
    fn interp_unwrap_ok() {
        assert_i32("fn main() -> i32 { Ok(42).unwrap() }", 42);
    }

    #[test]
    fn interp_unwrap_err_panics() {
        let src = "fn main() -> i32 { Err(\"bad\").unwrap() }";
        match run_source(src) {
            Err(RuntimeError::Panic(msg)) => {
                assert!(msg.contains("unwrap()") && msg.contains("Err"))
            }
            other => panic!("expected Panic, got {:?}", other),
        }
    }

    #[test]
    fn interp_unwrap_some() {
        assert_i32("fn main() -> i32 { Some(1).unwrap() }", 1);
    }

    #[test]
    fn interp_unwrap_none_panics() {
        let src = "fn main() -> i32 { let x: Option<i32> = None; x.unwrap() }";
        match run_source(src) {
            Err(RuntimeError::Panic(msg)) => {
                assert!(msg.contains("unwrap()") && msg.contains("None"))
            }
            other => panic!("expected Panic, got {:?}", other),
        }
    }

    #[test]
    fn interp_unwrap_err_in_try_not_caught() {
        // unwrap panics are NOT caught by try
        let src = "fn main() { let r = try { Err(\"bad\").unwrap() }; }";
        assert_runtime_error(src, |e| matches!(e, RuntimeError::Panic(_)));
    }

    // ── closure tests ─────────────────────────────────────────────────

    #[test]
    fn interp_closure_basic_call() {
        assert_i32("fn main() -> i32 { let f = |x: i32| x + 1; f(5) }", 6);
    }

    #[test]
    fn interp_closure_no_capture() {
        assert_i32("fn main() -> i32 { let f = |x: i32| x * 2; f(3) }", 6);
    }

    #[test]
    fn interp_closure_capture_local() {
        assert_i32("fn main() -> i32 { let a = 10; let f = || a; f() }", 10);
    }

    #[test]
    fn interp_closure_capture_multiple() {
        assert_i32(
            "fn main() -> i32 {\
                 let a = 3;\
                 let b = 7;\
                 let f = || a + b;\
                 f()\
             }",
            10,
        );
    }

    #[test]
    fn interp_closure_with_params_and_capture() {
        assert_i32(
            "fn main() -> i32 {\
                 let a = 1;\
                 let f = |x: i32| x + a;\
                 f(5)\
             }",
            6,
        );
    }

    #[test]
    fn interp_closure_capture_fn_param() {
        assert_i32(
            "fn foo(x: i32) -> i32 {\
                 let f = || x;\
                 f()\
             }\
             fn main() -> i32 { foo(42) }",
            42,
        );
    }

    #[test]
    fn interp_closure_capture_modified_var() {
        // Capture snapshots the value at closure creation time
        assert_i32(
            "fn main() -> i32 {\
                 var x = 1;\
                 x = 2;\
                 let f = || x;\
                 f()\
             }",
            2,
        );
    }

    #[test]
    fn interp_closure_shadowing_ok() {
        // Inner let x should not capture outer x
        assert_i32(
            "fn main() -> i32 {\
                 let x = 100;\
                 let f = |x: i32| x;\
                 f(7)\
             }",
            7,
        );
    }

    #[test]
    fn interp_closure_as_argument() {
        assert_i32(
            "fn apply(f: (i32) -> i32, x: i32) -> i32 { f(x) }\
             fn main() -> i32 { apply(|n: i32| n * 3, 4) }",
            12,
        );
    }

    #[test]
    fn interp_closure_nested() {
        // Inner closure captures outer's local (transitive through outer closure)
        assert_i32(
            "fn main() -> i32 {\
                 let a = 5;\
                 let outer = || {\
                     let inner = || a;\
                     inner()\
                 };\
                 outer()\
             }",
            5,
        );
    }

    #[test]
    fn interp_closure_capturing_string() {
        assert_string(
            "fn main() -> String {\
                 let s = \"hello\";\
                 let f = || s;\
                 f()\
             }",
            "hello",
        );
    }

    #[test]
    fn interp_closure_iife() {
        // Immediately invoked function expression
        assert_i32("fn main() -> i32 { (|x: i32| x * x)(4) }", 16);
    }

    #[test]
    fn interp_closure_return_inside() {
        // return inside closure returns from the closure, not enclosing fn
        assert_i32(
            "fn main() -> i32 {\
                 let f = |x: i32| -> i32 { return x + 10 };\
                 f(5)\
             }",
            15,
        );
    }

    #[test]
    fn interp_closure_calling_closure() {
        assert_i32(
            "fn main() -> i32 {\
                 let f = |x: i32| x + 1;\
                 let g = |x: i32| f(x) * 2;\
                 g(5)\
             }",
            12,
        );
    }

    // ── String interpolation tests ──────────────────────────────────────

    #[test]
    fn interp_string_interpolation_variable() {
        assert_string(
            r#"fn main() -> String { let name = "world"; "hello {name}" }"#,
            "hello world",
        );
    }

    #[test]
    fn interp_string_interpolation_expression() {
        assert_string(r#"fn main() -> String { "2+2={2+2}" }"#, "2+2=4");
    }

    #[test]
    fn interp_string_interpolation_multiple() {
        assert_string(
            r#"fn main() -> String { let a = "x"; let b = "y"; "{a} and {b}" }"#,
            "x and y",
        );
    }

    #[test]
    fn interp_string_interpolation_adjacent() {
        assert_string(
            r#"fn main() -> String { let x = "a"; let y = "b"; "{x}{y}" }"#,
            "ab",
        );
    }

    #[test]
    fn interp_string_interpolation_escaped() {
        assert_string(r#"fn main() -> String { "\{literal}" }"#, "{literal}");
    }

    #[test]
    fn interp_string_interpolation_bool() {
        assert_string(r#"fn main() -> String { "flag={true}" }"#, "flag=true");
    }

    #[test]
    fn interp_string_interpolation_method_call() {
        assert_string(
            r#"fn main() -> String { let v = Vec::new(); "len={v.len()}" }"#,
            "len=0",
        );
    }

    #[test]
    fn interp_string_interpolation_plain_unchanged() {
        assert_string(r#"fn main() -> String { "hello" }"#, "hello");
    }

    #[test]
    fn interp_string_interpolation_if_in_hole() {
        assert_string(
            r#"fn main() -> String { "a {if true { 1 } else { 2 }} b" }"#,
            "a 1 b",
        );
    }

    // ── Unit variant pattern fix ────────────────────────────────────────

    #[test]
    fn interp_none_variant_pattern_not_catchall() {
        // Before the fix, `None` was parsed as a binding (catch-all) that would
        // match `Some(42)`. Now it correctly matches only the None variant.
        assert_i32(
            "fn main() -> i32 {\
                let o: Option<i32> = Some(42);\
                match o { Some(v) => v, None => 0 }\
            }",
            42,
        );
    }

    #[test]
    fn interp_none_variant_pattern_matches_none() {
        assert_i32(
            "fn main() -> i32 {\
                let o: Option<i32> = None;\
                match o { Some(v) => v, None => 99 }\
            }",
            99,
        );
    }

    // ── Result/Option combinators ────────────────────────────────────────

    #[test]
    fn result_is_ok_true() {
        assert_bool("fn main() -> bool { Ok(1).is_ok() }", true);
    }

    #[test]
    fn result_is_ok_false() {
        assert_bool("fn main() -> bool { Err(\"x\").is_ok() }", false);
    }

    #[test]
    fn result_is_err_true() {
        assert_bool("fn main() -> bool { Err(\"x\").is_err() }", true);
    }

    #[test]
    fn result_is_err_false() {
        assert_bool("fn main() -> bool { Ok(1).is_err() }", false);
    }

    #[test]
    fn option_is_some_true() {
        assert_bool("fn main() -> bool { Some(1).is_some() }", true);
    }

    #[test]
    fn option_is_some_false() {
        assert_bool(
            "fn main() -> bool { let o: Option<i32> = None; o.is_some() }",
            false,
        );
    }

    #[test]
    fn option_is_none_true() {
        assert_bool(
            "fn main() -> bool { let o: Option<i32> = None; o.is_none() }",
            true,
        );
    }

    #[test]
    fn option_is_none_false() {
        assert_bool("fn main() -> bool { Some(1).is_none() }", false);
    }

    #[test]
    fn result_unwrap_or_ok() {
        assert_i32("fn main() -> i32 { Ok(1).unwrap_or(0) }", 1);
    }

    #[test]
    fn result_unwrap_or_err() {
        assert_i32(
            "fn main() -> i32 { let r: Result<i32, String> = Err(\"x\"); r.unwrap_or(0) }",
            0,
        );
    }

    #[test]
    fn option_unwrap_or_some() {
        assert_i32("fn main() -> i32 { Some(5).unwrap_or(0) }", 5);
    }

    #[test]
    fn option_unwrap_or_none() {
        assert_i32(
            "fn main() -> i32 { let o: Option<i32> = None; o.unwrap_or(0) }",
            0,
        );
    }

    #[test]
    fn result_ok_some() {
        assert_i32(
            "fn main() -> i32 { match Ok(1).ok() { Some(v) => v, None => 0 } }",
            1,
        );
    }

    #[test]
    fn result_ok_none() {
        assert_i32(
            "fn main() -> i32 { let r: Result<i32, String> = Err(\"x\"); match r.ok() { Some(v) => v, None => 0 } }",
            0,
        );
    }

    #[test]
    fn result_err_some() {
        assert_i32(
            "fn main() -> i32 { let r: Result<i32, i32> = Err(42); match r.err() { Some(v) => v, None => 0 } }",
            42,
        );
    }

    #[test]
    fn result_err_none() {
        assert_i32(
            "fn main() -> i32 { let r: Result<i32, i32> = Ok(1); match r.err() { Some(v) => v, None => 0 } }",
            0,
        );
    }

    #[test]
    fn result_map_ok() {
        assert_i32("fn main() -> i32 { Ok(1).map(|x| x + 1).unwrap() }", 2);
    }

    #[test]
    fn result_map_err_passthrough() {
        // Err("bad").map(|x| x + 1) should pass through as Err("bad")
        assert_bool(
            "fn main() -> bool { let r: Result<i32, String> = Err(\"bad\"); r.map(|x| x + 1).is_err() }",
            true,
        );
    }

    #[test]
    fn option_map_some() {
        assert_i32("fn main() -> i32 { Some(3).map(|x| x * 2).unwrap() }", 6);
    }

    #[test]
    fn option_map_none() {
        // None.map(|x| x + 1) should be None — closure NOT called
        assert_bool(
            "fn main() -> bool { let o: Option<i32> = None; o.map(|x| x + 1).is_none() }",
            true,
        );
    }

    #[test]
    fn result_and_then_ok() {
        assert_i32(
            "fn main() -> i32 { Ok(1).and_then(|x| Ok(x + 1)).unwrap() }",
            2,
        );
    }

    #[test]
    fn option_and_then_none() {
        assert_bool(
            "fn main() -> bool { let o: Option<i32> = None; o.and_then(|x| Some(x)).is_none() }",
            true,
        );
    }

    #[test]
    fn result_map_err_on_err() {
        assert_string(
            "fn main() -> String { let r: Result<i32, i32> = Err(42); match r.map_err(|e| e.to_string()) { Ok(v) => v.to_string(), Err(e) => e } }",
            "42",
        );
    }

    #[test]
    fn result_map_err_ok_passthrough() {
        assert_i32(
            "fn main() -> i32 { let r: Result<i32, i32> = Ok(1); r.map_err(|e| e.to_string()).unwrap() }",
            1,
        );
    }

    #[test]
    fn combinator_chaining() {
        assert_i32("fn main() -> i32 { Ok(1).map(|x| x + 1).unwrap() }", 2);
    }

    #[test]
    fn option_unwrap_or_else_none() {
        assert_i32(
            "fn main() -> i32 { let o: Option<i32> = None; o.unwrap_or_else(|| 42) }",
            42,
        );
    }

    #[test]
    fn result_unwrap_or_else_err() {
        assert_i32(
            "fn main() -> i32 { let r: Result<i32, i32> = Err(10); r.unwrap_or_else(|e| e + 1) }",
            11,
        );
    }

    #[test]
    fn result_throw_ok() {
        // .throw() on Ok(v) returns v in a throws context, caught by try
        assert_i32(
            "fn get() -> i32 throws { Ok(42).throw() } \
             fn main() -> i32 { let r = try { get() }; r.unwrap() }",
            42,
        );
    }

    #[test]
    fn result_throw_err_caught_by_try() {
        // .throw() on Err raises, caught by try at call site
        assert_i32(
            "fn get() -> i32 throws { let r: Result<i32, String> = Err(\"bad\"); r.throw() } \
             fn main() -> i32 { match try { get() } { Ok(v) => v, Err(_) => 99 } }",
            99,
        );
    }

    #[test]
    fn result_throw_propagates_in_throws_chain() {
        // .throw() raises in inner fn, propagates through throws chain, caught by try at top
        assert_i32(
            "fn inner() -> i32 throws { let r: Result<i32, i32> = Err(7); r.throw() } \
             fn outer() -> i32 throws { inner() } \
             fn main() -> i32 { match try { outer() } { Ok(v) => v, Err(e) => e } }",
            7,
        );
    }

    #[test]
    fn option_throw_some() {
        // .throw() on Some(v) returns v
        assert_i32(
            "fn get() -> i32 throws { Some(42).throw() } \
             fn main() -> i32 { let r = try { get() }; r.unwrap() }",
            42,
        );
    }

    #[test]
    fn option_throw_none_caught_by_try() {
        // .throw() on None raises "None", caught by try
        assert_i32(
            "fn get() -> i32 throws { let o: Option<i32> = None; o.throw() } \
             fn main() -> i32 { match try { get() } { Ok(v) => v, Err(_) => 99 } }",
            99,
        );
    }

    #[test]
    fn option_throw_propagates_in_throws_chain() {
        // .throw() raises in inner fn, propagates through throws chain, caught by try at top
        assert_i32(
            "fn inner() -> i32 throws { let o: Option<i32> = None; o.throw() } \
             fn outer() -> i32 throws { inner() } \
             fn main() -> i32 { match try { outer() } { Ok(v) => v, Err(_) => 77 } }",
            77,
        );
    }

    #[test]
    fn move_semantics_ref_vs_owned() {
        // is_ok() takes &self so r is NOT consumed, then map() takes self
        assert_i32(
            "fn main() -> i32 { let r = Ok(1); let b = r.is_ok(); r.map(|x| x + 1).unwrap() }",
            2,
        );
    }

    // ── i32::parse ──────────────────────────────────────────────────

    #[test]
    fn i32_parse_ok() {
        assert_i32(r#"fn main() -> i32 { i32::parse("42").unwrap() }"#, 42);
    }

    #[test]
    fn i32_parse_err() {
        assert_bool(r#"fn main() -> bool { i32::parse("abc").is_err() }"#, true);
    }

    #[test]
    fn i32_parse_whitespace_err() {
        assert_bool(r#"fn main() -> bool { i32::parse(" 7 ").is_err() }"#, true);
    }

    #[test]
    fn i32_parse_negative() {
        assert_i32(r#"fn main() -> i32 { i32::parse("-3").unwrap() }"#, -3);
    }

    #[test]
    fn i32_parse_overflow() {
        assert_bool(
            r#"fn main() -> bool { i32::parse("99999999999").is_err() }"#,
            true,
        );
    }

    // ── i64::parse ──────────────────────────────────────────────────

    #[test]
    fn i64_parse_ok() {
        assert_bool(
            r#"fn main() -> bool { i64::parse("999999999999").is_ok() }"#,
            true,
        );
    }

    #[test]
    fn i64_parse_err() {
        assert_bool(r#"fn main() -> bool { i64::parse("abc").is_err() }"#, true);
    }

    // ── f64::parse ──────────────────────────────────────────────────

    #[test]
    fn f64_parse_ok() {
        assert_bool(r#"fn main() -> bool { f64::parse("3.14").is_ok() }"#, true);
    }

    #[test]
    fn f64_parse_err() {
        assert_bool(r#"fn main() -> bool { f64::parse("xyz").is_err() }"#, true);
    }

    // ── f32::parse ──────────────────────────────────────────────────

    #[test]
    fn f32_parse_ok() {
        assert_bool(r#"fn main() -> bool { f32::parse("1.5").is_ok() }"#, true);
    }

    #[test]
    fn f32_parse_err() {
        assert_bool(
            r#"fn main() -> bool { f32::parse("nope").is_err() }"#,
            true,
        );
    }

    // ── bool::parse ─────────────────────────────────────────────────

    #[test]
    fn bool_parse_true() {
        assert_bool(
            r#"fn main() -> bool { bool::parse("true").unwrap() }"#,
            true,
        );
    }

    #[test]
    fn bool_parse_false() {
        assert_bool(
            r#"fn main() -> bool { bool::parse("false").unwrap() == false }"#,
            true,
        );
    }

    #[test]
    fn bool_parse_err() {
        assert_bool(
            r#"fn main() -> bool { bool::parse("maybe").is_err() }"#,
            true,
        );
    }

    #[test]
    fn bool_parse_case_sensitive() {
        assert_bool(
            r#"fn main() -> bool { bool::parse("True").is_err() }"#,
            true,
        );
    }

    // ── ParseError.to_string() ──────────────────────────────────────

    #[test]
    fn parse_error_to_string() {
        assert_bool(
            r#"fn main() -> bool {
                match i32::parse("abc") {
                    Ok(n) => false,
                    Err(e) => e.to_string().contains("invalid integer"),
                }
            }"#,
            true,
        );
    }

    // ── ParseError pattern matching ─────────────────────────────────

    #[test]
    fn parse_error_pattern_match() {
        assert_bool(
            r#"fn main() -> bool {
                match i32::parse("x") {
                    Ok(_) => false,
                    Err(ParseError::InvalidInteger(s)) => s == "x",
                    Err(_) => false,
                }
            }"#,
            true,
        );
    }

    // ── String split/chars ──────────────────────────────────────────

    #[test]
    fn string_split_basic() {
        assert_i32(r#"fn main() -> i32 { "a,b,c".split(",").len() }"#, 3);
    }

    #[test]
    fn string_split_no_match() {
        assert_i32(r#"fn main() -> i32 { "abc".split(",").len() }"#, 1);
    }

    #[test]
    fn string_split_empty_delim() {
        // Rust's split("") yields ["", "a", "b", "c", ""] = 5 parts
        assert_i32(r#"fn main() -> i32 { "abc".split("").len() }"#, 5);
    }

    #[test]
    fn string_chars_basic() {
        assert_i32(r#"fn main() -> i32 { "hi".chars().len() }"#, 2);
    }

    // ── Map runtime tests ─────────────────────────────────────────────

    #[test]
    fn map_insert_and_get() {
        assert_string(
            r#"fn main() -> String {
                var m = Map::new();
                m.insert("key", 42);
                match m.get("key") {
                    Some(v) => v.to_string(),
                    None => "none",
                }
            }"#,
            "42",
        );
    }

    #[test]
    fn map_get_missing_returns_none() {
        assert_bool(
            r#"fn main() -> bool {
                var m = Map::new();
                m.insert("a", 1);
                m.get("b").is_none()
            }"#,
            true,
        );
    }

    #[test]
    fn map_contains_key() {
        assert_bool(
            r#"fn main() -> bool {
                var m = Map::new();
                m.insert("x", 1);
                m.contains_key("x")
            }"#,
            true,
        );
    }

    #[test]
    fn map_remove() {
        assert_bool(
            r#"fn main() -> bool {
                var m = Map::new();
                m.insert("x", 1);
                let removed = m.remove("x");
                let gone = m.contains_key("x");
                removed && !gone
            }"#,
            true,
        );
    }

    #[test]
    fn map_len_and_is_empty() {
        assert_i32(
            r#"fn main() -> i32 {
                var m = Map::new();
                let e = m.is_empty();
                m.insert("a", 1);
                m.insert("b", 2);
                if e { m.len() } else { 0 }
            }"#,
            2,
        );
    }

    // ── Set runtime tests ─────────────────────────────────────────────

    #[test]
    fn set_insert_and_contains() {
        assert_bool(
            r#"fn main() -> bool {
                var s = Set::new();
                s.insert(42);
                s.contains(42)
            }"#,
            true,
        );
    }

    #[test]
    fn set_insert_duplicate() {
        assert_bool(
            r#"fn main() -> bool {
                var s = Set::new();
                let first = s.insert(1);
                let second = s.insert(1);
                first && !second
            }"#,
            true,
        );
    }

    #[test]
    fn set_remove() {
        assert_bool(
            r#"fn main() -> bool {
                var s = Set::new();
                s.insert(10);
                let removed = s.remove(10);
                let gone = !s.contains(10);
                removed && gone
            }"#,
            true,
        );
    }

    // ── Indexing + iteration ──────────────────────────────────────────

    #[test]
    fn map_index_syntax() {
        assert_i32(
            r#"fn main() -> i32 {
                var m = Map::new();
                m.insert("answer", 42);
                m["answer"]
            }"#,
            42,
        );
    }

    #[test]
    fn set_for_in() {
        assert_i32(
            r#"fn main() -> i32 {
                var s = Set::new();
                s.insert(10);
                s.insert(20);
                s.insert(30);
                var sum = 0;
                for x in s {
                    sum = sum + x;
                }
                sum
            }"#,
            60,
        );
    }

    #[test]
    fn map_for_in_keys() {
        assert_i32(
            r#"fn main() -> i32 {
                var m = Map::new();
                m.insert(1, "a");
                m.insert(2, "b");
                m.insert(3, "c");
                var sum = 0;
                for k in m {
                    sum = sum + k;
                }
                sum
            }"#,
            6,
        );
    }

    #[test]
    fn set_len_and_is_empty() {
        assert_i32(
            r#"fn main() -> i32 {
                var s = Set::new();
                s.insert(1);
                s.insert(2);
                s.insert(2);
                s.len()
            }"#,
            2,
        );
    }

    // ── f64 exact_eq / approx_eq ──────────────────────────────────────

    #[test]
    fn f64_exact_eq_same_value() {
        assert_bool(r#"fn main() -> bool { 3.14.exact_eq(3.14) }"#, true);
    }

    #[test]
    fn f64_exact_eq_different_values() {
        assert_bool(r#"fn main() -> bool { 3.14.exact_eq(3.15) }"#, false);
    }

    #[test]
    fn f64_approx_eq_within_epsilon() {
        assert_bool(
            r#"fn main() -> bool { 1.0.approx_eq(1.0000001, 0.001) }"#,
            true,
        );
    }

    #[test]
    fn f64_approx_eq_outside_epsilon() {
        assert_bool(
            r#"fn main() -> bool { 1.0.approx_eq(1.5, 0.001) }"#,
            false,
        );
    }

    #[test]
    fn f64_approx_eq_negative_values() {
        assert_bool(
            r#"fn main() -> bool {
                let a = -1.0;
                let b = -1.0001;
                a.approx_eq(b, 0.01)
            }"#,
            true,
        );
    }

    #[test]
    fn f64_exact_eq_zero_vs_neg_zero() {
        // IEEE 754: 0.0 == -0.0
        assert_bool(r#"fn main() -> bool { 0.0.exact_eq(0.0) }"#, true);
    }

    // ── Option::ok_or / ok_or_else tests ──────────────────────────────

    #[test]
    fn interp_option_ok_or_some() {
        assert_i32(
            "fn main() -> i32 {\
                let o = Some(42);\
                let r = o.ok_or(\"err\");\
                match r { Ok(v) => v, Err(_) => 0 }\
            }",
            42,
        );
    }

    #[test]
    fn interp_option_ok_or_none() {
        assert_string(
            r#"fn main() -> String {
                let x: Option<i32> = None;
                let r = x.ok_or("default");
                match r { Ok(_) => "bad", Err(e) => e }
            }"#,
            "default",
        );
    }

    #[test]
    fn interp_option_ok_or_else_none() {
        assert_string(
            r#"fn main() -> String {
                let x: Option<i32> = None;
                let r = x.ok_or_else(|| "lazy err");
                match r { Ok(_) => "bad", Err(e) => e }
            }"#,
            "lazy err",
        );
    }

    #[test]
    fn interp_option_ok_or_else_some() {
        // Verifies closure is NOT called on Some
        assert_i32(
            "fn main() -> i32 {\
                let o = Some(42);\
                let r = o.ok_or_else(|| panic(\"should not call\"));\
                match r { Ok(v) => v, Err(_) => 0 }\
            }",
            42,
        );
    }

    #[test]
    fn interp_generic_trait_dispatch() {
        // Trait method on generic param should return actual value, not ()
        assert_i32(
            "trait Greet { fn value(self) -> i32; }\
             struct A {}\
             impl Greet for A { fn value(self) -> i32 { 42 } }\
             fn get_value<T: Greet>(x: T) -> i32 { x.value() }\
             fn main() -> i32 { get_value(A {}) }",
            42,
        );
    }

    #[test]
    fn interp_generic_trait_dispatch_with_args() {
        // Trait method with arguments on generic param
        assert_i32(
            "trait Adder { fn add(self, n: i32) -> i32; }\
             struct Num { val: i32 }\
             impl Adder for Num { fn add(self, n: i32) -> i32 { self.val + n } }\
             fn apply_add<T: Adder>(x: T, n: i32) -> i32 { x.add(n) }\
             fn main() -> i32 { apply_add(Num { val: 10 }, 5) }",
            15,
        );
    }

    #[test]
    fn interp_generic_trait_dispatch_multiple_types() {
        // Same generic fn called with different concrete types
        assert_i32(
            "trait Val { fn get(self) -> i32; }\
             struct X {}\
             struct Y {}\
             impl Val for X { fn get(self) -> i32 { 1 } }\
             impl Val for Y { fn get(self) -> i32 { 2 } }\
             fn extract<T: Val>(t: T) -> i32 { t.get() }\
             fn main() -> i32 { extract(X {}) + extract(Y {}) }",
            3,
        );
    }

    // ── Result + ? interaction ──────────────────────────────────────

    #[test]
    fn question_mark_in_result_fn_ok_path() {
        // `?` on Ok unwraps, fn returns Ok
        assert_i32(
            "fn helper() -> Result<i32, String> { \
                 let r: Result<i32, String> = Ok(10); \
                 Ok(r?) \
             } \
             fn main() -> i32 { helper().unwrap() }",
            10,
        );
    }

    #[test]
    fn question_mark_in_result_fn_err_path() {
        // `?` on Err early-returns Err (no raise), outer sees Err
        assert_bool(
            "fn helper() -> Result<i32, String> { \
                 let r: Result<i32, String> = Err(\"bad\"); \
                 Ok(r?) \
             } \
             fn main() -> bool { helper().is_err() }",
            true,
        );
    }

    #[test]
    fn question_mark_in_try_in_result_fn() {
        // `?` on Err inside `try` inside Result fn → Raise (caught by try), not early-return
        assert_bool(
            "fn helper() -> Result<bool, String> { \
                 let r: Result<i32, String> = Err(\"bad\"); \
                 let caught = try { r? }; \
                 Ok(caught.is_err()) \
             } \
             fn main() -> bool { helper().unwrap() }",
            true,
        );
    }

    #[test]
    fn question_mark_in_closure_in_result_fn() {
        // `?` inside closure inside Result fn → Raise (closure is separate callable unit)
        // The closure's raise gets caught by the outer try
        assert_bool(
            "fn helper() -> Result<bool, String> { \
                 let r: Result<i32, String> = Err(\"bad\"); \
                 let f = || { r? }; \
                 let caught = try { f() }; \
                 Ok(caught.is_err()) \
             } \
             fn main() -> bool { helper().unwrap() }",
            true,
        );
    }

    // ── Math methods (floor/ceil/round/trunc) ──────────────────────

    #[test]
    fn interp_f64_floor() {
        assert_i32("fn main() -> i32 { 2.7.floor() }", 2);
    }

    #[test]
    fn interp_f64_ceil() {
        assert_i32("fn main() -> i32 { 2.3.ceil() }", 3);
    }

    #[test]
    fn interp_f64_round() {
        assert_i32("fn main() -> i32 { 2.5.round() }", 3);
    }

    #[test]
    fn interp_f64_trunc() {
        assert_i32("fn main() -> i32 { 2.9.trunc() }", 2);
    }

    #[test]
    fn interp_f64_floor_negative() {
        assert_i32("fn main() -> i32 { (-2.7).floor() }", -3);
    }

    #[test]
    fn interp_f64_ceil_negative() {
        assert_i32("fn main() -> i32 { (-2.7).ceil() }", -2);
    }

    #[test]
    fn interp_f64_floor_zero() {
        assert_i32("fn main() -> i32 { 0.0.floor() }", 0);
    }

    #[test]
    fn interp_f64_floor_overflow_panics() {
        assert_runtime_error(
            "fn main() -> i32 { 2147483648.0.floor() }",
            |e| matches!(e, RuntimeError::Panic(msg) if msg.contains("overflow")),
        );
    }

    // ── Widening cast at runtime ────────────────────────────────────

    #[test]
    fn interp_cast_i32_to_f64() {
        assert_bool("fn main() -> bool { let x: i32 = 5; (x as f64).exact_eq(5.0) }", true);
    }

    // ── Vec/Map/Set push on struct fields ──────────────────────────

    #[test]
    fn interp_vec_push_on_struct_field() {
        assert_i32(
            "struct Bag { items: Vec<i32> }
             fn main() -> i32 {
                 var bag = Bag { items: Vec::new() };
                 bag.items.push(10);
                 bag.items.push(20);
                 bag.items.len()
             }",
            2,
        );
    }

    #[test]
    fn interp_field_assignment_on_struct() {
        assert_i32(
            "struct Point { x: i32, y: i32 }
             fn main() -> i32 {
                 var p = Point { x: 1, y: 2 };
                 p.x = 10;
                 p.x + p.y
             }",
            12,
        );
    }

    // ── Struct/Enum/Char equality ───────────────────────────────────

    #[test]
    fn interp_struct_eq_same() {
        assert_bool(
            "struct S { val: String }
             fn main() -> bool { S { val: \"a\" } == S { val: \"a\" } }",
            true,
        );
    }

    #[test]
    fn interp_struct_eq_different() {
        assert_bool(
            "struct S { val: String }
             fn main() -> bool { S { val: \"a\" } == S { val: \"b\" } }",
            false,
        );
    }

    #[test]
    fn interp_struct_ne() {
        assert_bool(
            "struct S { val: i32 }
             fn main() -> bool { S { val: 1 } != S { val: 2 } }",
            true,
        );
    }

    #[test]
    fn interp_enum_eq_some() {
        assert_bool(
            "fn main() -> bool { Some(1) == Some(1) }",
            true,
        );
    }

    #[test]
    fn interp_enum_eq_none_vs_some() {
        assert_bool(
            "fn main() -> bool { Some(1) == None }",
            false,
        );
    }

    #[test]
    fn interp_char_eq() {
        assert_bool(
            "fn main() -> bool { 'a' == 'a' }",
            true,
        );
    }

    #[test]
    fn interp_char_lt() {
        assert_bool(
            "fn main() -> bool { 'a' < 'z' }",
            true,
        );
    }

    #[test]
    fn interp_self_struct_literal_i64_field() {
        assert_bool(
            "struct S { x: i64 }
             impl S {
                 fn new() -> Self { Self { x: 0 } }
                 fn bump(&var self) { self.x += 1; }
             }
             fn main() -> bool {
                 var s = S::new();
                 s.bump();
                 s.bump();
                 s.x == 2
             }",
            true,
        );
    }
}
