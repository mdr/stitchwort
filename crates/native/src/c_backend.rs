//! A program's native code as C, for clang to compile instead of Cranelift:
//! `build --optimize` (SW-7469; measured first in
//! docs/reviews/SW-7460-clang-spike.md). [`crate::clang`] runs the compiler.
//!
//! [`CModule`] stands in for the object module `n1::emit` defines its
//! functions in. It keeps each function's Cranelift IR, passes the data (the
//! tables and the manifest) on to the object, and writes the functions as
//! several C files ([`CModule::parts`]), which are compiled at once. All the
//! objects are linked together. The IR is the one Cranelift would have been
//! given, and each instruction is one C statement, so only the machine code
//! differs.
//!
//! **The C.** Each IR value is a local of its unsigned type, each block a
//! label, a block's parameters are assigned at the jump. Nothing in it is
//! undefined behaviour that the IR defines:
//! - arithmetic is on `uint64_t` and cut to the type, a shift's count is
//!   taken modulo the width, a division tests for zero and traps;
//! - a float instruction is a statement on `double`s, and `clang`'s flags stop
//!   it joining two into one that rounds once (`-ffp-contract=off`);
//! - memory is reached through types that may alias anything and need no
//!   alignment (`M8` to `M64`), at addresses kept as integers;
//! - a stack slot that might be read before it is written ([`crate::slots`])
//!   starts with whatever was in its memory, as in the IR: an empty `asm`
//!   says it writes the slot. It is no instruction.
//!
//! What the IR says and C can't is lost: that a load never changes
//! (`readonly`, `can_move`), so clang loads such a word again after a call.
//!
//! **Calls.** A body is a `swiftcall` function, clang's one convention that
//! returns three words in registers. A tail call must stay one whatever the
//! optimisation level, so it is `musttail`, which wants the caller and the
//! callee to have the same parameters. So functions that may tail-call each
//! other, directly or through a function value, take the same number of words
//! (at most [`REGISTERS`]), the unused ones 0, and words past those go
//! through `sw_args` (in the object with the tables), which the callee reads
//! before it does anything else.
//! No argument is ever on the stack, so a tail call never grows a frame.
//!
//! **The step counter** is x21 on aarch64, as Cranelift's pinned register is:
//! a global register variable, with `-ffixed-x21` to keep clang from using
//! it. `-ffixed-x22` goes with it: clang saves and restores callee-saved
//! registers in pairs, and a body that used x22 would put back the old x21,
//! and with it the steps the body and its callees took. The runtime keeps
//! x21 as any function must. Elsewhere it's a variable in memory (clang has
//! no such option on x86-64), beside `sw_args`.
//!
//! **Frames.** clang reports each function's frame (`-fstack-usage`), and
//! [`Frames`] has the largest of each kind, for the frame limit and the
//! stack.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use cranelift_codegen::Context;
use cranelift_codegen::control::ControlPlane;
use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{
    self, BlockArg, BlockCall, ExternalName, GlobalValueData, InstructionData, Opcode, Type, Value,
};
use cranelift_codegen::isa::{self, CallConv};
use cranelift_module::{
    DataDescription, DataId, FuncId, Linkage, Module, ModuleDeclarations, ModuleReloc,
    ModuleRelocTarget, ModuleResult,
};
use cranelift_object::ObjectModule;

use crate::n1::OnceRoom;
use crate::slots;

/// The words of arguments that go in registers: what `swiftcall` has.
const REGISTERS: usize = if cfg!(target_arch = "x86_64") { 6 } else { 8 };

/// Whether the step counter is a register clang leaves alone.
pub(crate) const PINNED_REGISTER: bool = cfg!(target_arch = "aarch64");

/// What a call uses of the stack that clang's report of a frame leaves out:
/// on x86-64 the return address, and what aligns it.
const OUTSIDE_FRAME: usize = if cfg!(target_arch = "x86_64") { 16 } else { 0 };

/// The lines of C to put in one file. A function is never divided, so a file
/// may be longer. Programs run as fast as from one file, and take as long to
/// build with 5,000 to 80,000 lines (SW-7469); fewer keep more in the cache
/// after an edit.
const PART_LINES: usize = 10_000;

/// Functions written as C, and their data in an object.
pub struct CModule {
    object: ObjectModule,
    functions: Vec<(FuncId, ir::Function)>,
    /// The functions whose addresses are in the data: function values' code.
    taken: Vec<FuncId>,
}

/// One C file, and which function begins at each line (its IR name's
/// namespace, `n1::emit`'s kinds, and its id).
pub struct Part {
    pub text: String,
    pub(crate) lines: BTreeMap<usize, (u32, FuncId)>,
}

/// The frame of each body, and the largest of each other kind of function
/// `n1::emit` makes.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Frames {
    pub bodies: BTreeMap<FuncId, usize>,
    pub adapter: usize,
    pub stub: usize,
    pub fold: usize,
    pub runtime: usize,
}

impl CModule {
    pub fn new(object: ObjectModule) -> CModule {
        CModule {
            object,
            functions: Vec::new(),
            taken: Vec::new(),
        }
    }

    /// The object module itself, to define everything in as usual.
    pub fn object(&mut self) -> &mut ObjectModule {
        &mut self.object
    }

    pub fn into_object(self) -> ObjectModule {
        self.object
    }

    /// How many functions it holds.
    pub fn len(&self) -> usize {
        self.functions.len()
    }

    pub fn is_empty(&self) -> bool {
        self.functions.is_empty()
    }

    /// Every function as C, in files of about [`PART_LINES`] lines, each with
    /// only the declarations it uses, so that a file changes only when its own
    /// functions do. The data that holds functions' addresses must be defined
    /// first.
    pub fn parts(&mut self) -> Result<Vec<Part>, String> {
        let widths = self.widths()?;
        let overflow = self
            .object
            .declarations()
            .get_functions()
            .filter(|(_, f)| f.signature.call_conv == CallConv::Tail)
            .map(|(id, f)| f.signature.params.len().saturating_sub(widths.of(id)))
            .max()
            .unwrap_or(0);
        self.variable("sw_args", overflow.max(1))?;
        if !PINNED_REGISTER {
            self.variable("sw_pinned", 1)?;
        }
        let names = self.object.declarations();
        let mut parts = Vec::new();
        let mut open = OpenPart::default();
        for (id, function) in &self.functions {
            let mut text = String::new();
            let mut writer = Writer {
                names,
                widths: &widths,
                func: function,
                out: &mut text,
                functions: BTreeSet::from([*id]),
                data: BTreeSet::new(),
            };
            writer
                .function(*id)
                .map_err(|e| format!("{}: {e}", names.get_function_decl(*id).linkage_name(*id)))?;
            let (functions, data) = (writer.functions, writer.data);
            let kind = match function.name {
                ir::UserFuncName::User(ref name) => name.namespace,
                ir::UserFuncName::Testcase(_) => 0,
            };
            let lines = text.matches('\n').count();
            if open.lines > 0 && open.lines + lines > PART_LINES {
                parts.push(std::mem::take(&mut open).close(names, &widths)?);
            }
            open.starts.push((open.lines, (kind, *id)));
            open.lines += lines;
            open.text.push_str(&text);
            open.functions.extend(functions);
            open.data.extend(data);
        }
        if open.lines > 0 {
            parts.push(open.close(names, &widths)?);
        }
        Ok(parts)
    }

    /// Defines `words` zeroed words of memory that the C reads and writes as
    /// `name`.
    fn variable(&mut self, name: &str, words: usize) -> Result<(), String> {
        let id = self
            .declare_data(name, Linkage::Local, true, false)
            .map_err(|e| e.to_string())?;
        let mut data = DataDescription::new();
        data.define_zeroinit(words * 8);
        data.set_align(8);
        self.define_data(id, &data).map_err(|e| e.to_string())
    }

    /// How many words each function takes in registers: the most any
    /// function it may tail-call, or that may tail-call it, needs.
    fn widths(&self) -> Result<Widths, String> {
        let names = self.object.declarations();
        let mut groups = Groups::default();
        let words = |signature: &ir::Signature| signature.params.len().min(REGISTERS);
        for (id, function) in names.get_functions() {
            groups.need(Node::Function(id), words(&function.signature));
        }
        for &id in &self.taken {
            let params = names.get_function_decl(id).signature.params.len();
            groups.need(Node::Pointer(params), params.min(REGISTERS));
            groups.join(Node::Function(id), Node::Pointer(params));
        }
        for (id, func) in &self.functions {
            for block in func.layout.blocks() {
                for inst in func.layout.block_insts(block) {
                    match func.dfg.insts[inst] {
                        InstructionData::Call {
                            opcode: Opcode::ReturnCall,
                            func_ref,
                            ..
                        } => groups
                            .join(Node::Function(*id), Node::Function(called(func, func_ref)?)),
                        InstructionData::CallIndirect {
                            opcode, sig_ref, ..
                        } => {
                            let signature = &func.dfg.signatures[sig_ref];
                            let node = Node::Pointer(signature.params.len());
                            groups.need(node, words(signature));
                            if opcode == Opcode::ReturnCallIndirect {
                                groups.join(Node::Function(*id), node);
                            }
                        }
                        InstructionData::FuncAddr { func_ref, .. } => {
                            let callee = called(func, func_ref)?;
                            let params = names.get_function_decl(callee).signature.params.len();
                            groups.need(Node::Pointer(params), params.min(REGISTERS));
                            groups.join(Node::Function(callee), Node::Pointer(params));
                        }
                        _ => {}
                    }
                }
            }
        }
        Ok(Widths(groups))
    }
}

/// A part being filled: its functions' text, where each begins in it, and
/// what they name.
#[derive(Default)]
struct OpenPart {
    text: String,
    lines: usize,
    starts: Vec<(usize, (u32, FuncId))>,
    functions: BTreeSet<FuncId>,
    data: BTreeSet<DataId>,
}

impl OpenPart {
    fn close(self, names: &ModuleDeclarations, widths: &Widths) -> Result<Part, String> {
        let mut out = PRELUDE.to_string();
        let _ = writeln!(out, "extern HIDDEN u64 sw_args[] {};", label("sw_args"));
        if PINNED_REGISTER {
            out.push_str("register u64 sw_pinned __asm__(\"x21\");\n");
        } else {
            let _ = writeln!(out, "extern HIDDEN u64 sw_pinned {};", label("sw_pinned"));
        }
        for id in self.functions {
            let function = names.get_function_decl(id);
            let name = label(&function.linkage_name(id));
            if function.signature.call_conv == CallConv::Tail {
                let words = vec!["u64"; widths.of(id)].join(", ");
                let _ = writeln!(out, "HIDDEN BODY R3 f{}({words}) {name};", id.as_u32());
            } else {
                let _ = writeln!(
                    out,
                    "{} f{}({}) {name};",
                    returns(&function.signature)?,
                    id.as_u32(),
                    parameter_types(&function.signature)?.join(", ")
                );
            }
        }
        for id in self.data {
            let _ = writeln!(
                out,
                "extern HIDDEN const char d{}[] {};",
                id.as_u32(),
                label(&names.get_data_decl(id).linkage_name(id))
            );
        }
        let first = out.matches('\n').count() + 1;
        out.push_str(&self.text);
        Ok(Part {
            text: out,
            lines: (self.starts.into_iter())
                .map(|(at, function)| (first + at, function))
                .collect(),
        })
    }
}

/// The names C code starts from. No header is included, so that what a
/// compiler finds on its search path can't matter.
const PRELUDE: &str = "\
typedef __UINT8_TYPE__ u8;
typedef __UINT16_TYPE__ u16;
typedef __UINT32_TYPE__ u32;
typedef __UINT64_TYPE__ u64;
typedef __INT8_TYPE__ i8;
typedef __INT16_TYPE__ i16;
typedef __INT32_TYPE__ i32;
typedef __INT64_TYPE__ i64;
#define MEMORY __attribute__((may_alias, aligned(1)))
typedef u8 MEMORY M8;
typedef u16 MEMORY M16;
typedef u32 MEMORY M32;
typedef u64 MEMORY M64;
typedef struct { u64 a, b, c; } R3;
#define HIDDEN __attribute__((visibility(\"hidden\")))
#define BODY __attribute__((swiftcall))
#define TAIL __attribute__((musttail)) return
#define COLD(c) __builtin_expect((c) != 0, 0)
#define WARM(c) __builtin_expect((c) != 0, 1)
#if defined(__aarch64__)
register u64 sw_sp __asm__(\"sp\");
#else
register u64 sw_sp __asm__(\"rsp\");
#endif
";

/// A symbol's name in the object, as an `__asm__` label: Mach-O's names
/// begin with an underscore, which `cranelift-object` adds.
fn label(name: &str) -> String {
    let prefix = if cfg!(target_os = "macos") { "_" } else { "" };
    let escaped = name.replace('\\', "\\\\").replace('"', "\\\"");
    format!("__asm__(\"{prefix}{escaped}\")")
}

fn c_type(ty: Type) -> Result<&'static str, String> {
    match ty {
        ir::types::I8 => Ok("u8"),
        ir::types::I16 => Ok("u16"),
        ir::types::I32 => Ok("u32"),
        ir::types::I64 => Ok("u64"),
        _ => Err(format!("a value of type {ty}")),
    }
}

/// The type of a local holding a `ty`. A float is only ever a local: what
/// goes through memory, a call or a return is a word.
fn local_type(ty: Type) -> Result<&'static str, String> {
    if ty == ir::types::F64 {
        Ok("double")
    } else {
        c_type(ty)
    }
}

/// The type of memory holding a `ty`.
fn m_type(ty: Type) -> Result<String, String> {
    Ok(c_type(ty)?.replace('u', "M"))
}

/// `value` read as a signed number of type `ty`.
fn signed(ty: Type, value: &str) -> String {
    format!("(i{}){value}", ty.bits())
}

fn returns(signature: &ir::Signature) -> Result<&'static str, String> {
    match signature.returns[..] {
        [] => Ok("void"),
        [one] => c_type(one.value_type),
        _ => Err("a runtime function with several results".to_string()),
    }
}

fn parameter_types(signature: &ir::Signature) -> Result<Vec<&'static str>, String> {
    if signature.params.is_empty() {
        return Ok(vec!["void"]);
    }
    signature
        .params
        .iter()
        .map(|p| c_type(p.value_type))
        .collect()
}

/// The module's function that `func` calls `callee`.
fn called(func: &ir::Function, callee: ir::FuncRef) -> Result<FuncId, String> {
    match func.dfg.ext_funcs[callee].name {
        ExternalName::User(name) => {
            Ok(FuncId::from_u32(func.params.user_named_funcs()[name].index))
        }
        _ => Err("a call of a library function".to_string()),
    }
}

// ------------------------------------------------------------ the widths

/// What must agree on its parameters: a function, or what a function pointer
/// to code taking this many words points at.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Node {
    Function(FuncId),
    Pointer(usize),
}

/// Sets of nodes, each with the most words any member needs: a union-find.
#[derive(Default)]
struct Groups {
    index: BTreeMap<Node, usize>,
    parent: Vec<usize>,
    words: Vec<usize>,
}

impl Groups {
    fn need(&mut self, node: Node, words: usize) {
        let i = self.node(node);
        self.words[i] = self.words[i].max(words);
    }

    /// The root of `node`'s set.
    fn node(&mut self, node: Node) -> usize {
        let next = self.parent.len();
        let i = *self.index.entry(node).or_insert(next);
        if i == next {
            self.parent.push(i);
            self.words.push(0);
        }
        let root = self.root(i);
        self.parent[i] = root;
        root
    }

    fn root(&self, mut i: usize) -> usize {
        while self.parent[i] != i {
            i = self.parent[i];
        }
        i
    }

    fn join(&mut self, a: Node, b: Node) {
        let (a, b) = (self.node(a), self.node(b));
        self.parent[a] = b;
        self.words[b] = self.words[b].max(self.words[a]);
    }
}

struct Widths(Groups);

impl Widths {
    fn node(&self, node: Node) -> usize {
        self.0
            .index
            .get(&node)
            .map_or(0, |&i| self.0.words[self.0.root(i)])
    }

    fn of(&self, id: FuncId) -> usize {
        self.node(Node::Function(id))
    }

    /// The width of code reached by a function pointer taking `params`
    /// words.
    fn pointer(&self, params: usize) -> usize {
        self.node(Node::Pointer(params))
    }
}

// ---------------------------------------------------------- one function

struct Writer<'a> {
    names: &'a ModuleDeclarations,
    widths: &'a Widths,
    func: &'a ir::Function,
    out: &'a mut String,
    /// What the text names: functions (its own among them) and data.
    functions: BTreeSet<FuncId>,
    data: BTreeSet<DataId>,
}

impl Writer<'_> {
    /// The module's function that this one names as `callee`.
    fn named(&mut self, callee: ir::FuncRef) -> Result<FuncId, String> {
        let id = called(self.func, callee)?;
        self.functions.insert(id);
        Ok(id)
    }

    fn value(&self, v: Value) -> String {
        format!("v{}", self.func.dfg.resolve_aliases(v).as_u32())
    }

    fn type_of(&self, v: Value) -> Type {
        self.func.dfg.value_type(v)
    }

    fn function(&mut self, id: FuncId) -> Result<(), String> {
        let func = self.func;
        let entry = func.layout.entry_block().ok_or("no blocks")?;
        let params = func.dfg.block_params(entry);
        let bodied = func.signature.call_conv == CallConv::Tail;
        let in_registers = if bodied {
            self.widths.of(id)
        } else {
            params.len()
        };
        // The definition is on one line, which is how clang's report of the
        // frames names it (`Part::lines`).
        let arguments: Vec<String> = (0..in_registers)
            .map(|i| {
                let ty = params
                    .get(i)
                    .map_or(Ok("u64"), |p| c_type(self.type_of(*p)));
                ty.map(|ty| format!("{ty} a{i}"))
            })
            .collect::<Result<_, String>>()?;
        let result = if bodied {
            "HIDDEN BODY R3"
        } else {
            returns(&func.signature)?
        };
        let _ = writeln!(
            self.out,
            "{result} f{}({}) {{",
            id.as_u32(),
            arguments.join(", ")
        );
        // clang sees the bodies, and not the runtime's functions.
        let unfilled = slots::unfilled(func, &|callee| {
            let signature = func.dfg.ext_funcs[callee].signature;
            func.dfg.signatures[signature].call_conv != CallConv::Tail
        });
        for (slot, data) in func.sized_stack_slots.iter() {
            let _ = write!(
                self.out,
                "  _Alignas({}) char ss{}[{}];",
                1u32 << data.align_shift,
                slot.as_u32(),
                data.size.max(1)
            );
            if unfilled.contains(&slot) {
                let _ = write!(self.out, " __asm__(\"\" : \"=m\"(ss{}));", slot.as_u32());
            }
            self.out.push('\n');
        }
        for block in func.layout.blocks() {
            for &p in func.dfg.block_params(block) {
                self.declare(p)?;
            }
            for inst in func.layout.block_insts(block) {
                for &r in func.dfg.inst_results(inst) {
                    self.declare(r)?;
                }
            }
        }
        for (i, p) in params.iter().enumerate() {
            if i < in_registers {
                let _ = writeln!(self.out, "  v{} = a{i};", p.as_u32());
            } else {
                let _ = writeln!(
                    self.out,
                    "  v{} = sw_args[{}];",
                    p.as_u32(),
                    i - in_registers
                );
            }
        }
        for block in func.layout.blocks() {
            let _ = writeln!(self.out, "b{}:;", block.as_u32());
            for inst in func.layout.block_insts(block) {
                self.inst(inst)?;
            }
        }
        self.out.push_str("}\n");
        Ok(())
    }

    fn declare(&mut self, v: Value) -> Result<(), String> {
        let ty = local_type(self.type_of(v))?;
        let _ = writeln!(self.out, "  {ty} v{};", v.as_u32());
        Ok(())
    }

    /// A jump: the block's parameters assigned all at once, then a `goto`.
    fn jump(&self, to: &BlockCall) -> Result<String, String> {
        let pool = &self.func.dfg.value_lists;
        let block = to.block(pool);
        let params = self.func.dfg.block_params(block);
        let (mut reads, mut writes) = (String::new(), String::new());
        for (i, (arg, p)) in to.args(pool).zip(params).enumerate() {
            let BlockArg::Value(arg) = arg else {
                return Err("a jump out of a `try_call`".to_string());
            };
            let (arg, p) = (self.value(arg), self.value(*p));
            if arg != p {
                let _ = write!(
                    reads,
                    "{} t{i} = {arg}; ",
                    local_type(self.type_of_param(to, i))?
                );
                let _ = write!(writes, "{p} = t{i}; ");
            }
        }
        Ok(format!("{{ {reads}{writes}goto b{}; }}", block.as_u32()))
    }

    fn type_of_param(&self, to: &BlockCall, i: usize) -> Type {
        let block = to.block(&self.func.dfg.value_lists);
        self.type_of(self.func.dfg.block_params(block)[i])
    }

    /// The arguments of a call to code whose first `width` words go in
    /// registers: the stores of the rest, and the call's own.
    fn arguments(&self, args: &[Value], width: usize) -> (String, String) {
        let mut stores = String::new();
        for (i, v) in args.iter().skip(width).enumerate() {
            let _ = write!(stores, "sw_args[{i}] = {}; ", self.value(*v));
        }
        let mut words: Vec<String> = args.iter().take(width).map(|v| self.value(*v)).collect();
        words.resize(width, "0".to_string());
        (stores, words.join(", "))
    }

    /// `target(args)` as a statement: a body's, whose three words go to
    /// `results`, or are returned by a tail call.
    fn call_body(
        &mut self,
        target: &str,
        args: &[Value],
        width: usize,
        results: &[Value],
        tail: bool,
    ) -> Result<(), String> {
        let (stores, words) = self.arguments(args, width);
        if tail {
            let _ = writeln!(self.out, "  {{ {stores}TAIL {target}({words}); }}");
            return Ok(());
        }
        let [a, b, c] = results else {
            return Err("a body without three results".to_string());
        };
        let _ = writeln!(
            self.out,
            "  {{ {stores}R3 r = {target}({words}); v{} = r.a; v{} = r.b; v{} = r.c; }}",
            a.as_u32(),
            b.as_u32(),
            c.as_u32()
        );
        Ok(())
    }

    fn inst(&mut self, inst: ir::Inst) -> Result<(), String> {
        let func = self.func;
        let dfg = &func.dfg;
        let results = dfg.inst_results(inst);
        let data = dfg.insts[inst];
        let args: Vec<Value> = dfg.inst_args(inst).to_vec();
        let set = |out: &mut String, value: String| {
            let _ = writeln!(out, "  v{} = {value};", results[0].as_u32());
        };
        let unknown = || Err(format!("the instruction `{}`", dfg.display_inst(inst)));
        match data {
            InstructionData::UnaryImm {
                opcode: Opcode::Iconst,
                imm,
            } => {
                let ty = self.type_of(results[0]);
                let bits = imm.bits() as u64;
                let bits = if ty.bits() < 64 {
                    bits & ((1u64 << ty.bits()) - 1)
                } else {
                    bits
                };
                set(self.out, format!("{bits:#x}ull"));
            }
            InstructionData::Binary { opcode, .. } => {
                let (a, b) = (self.value(args[0]), self.value(args[1]));
                let ty = self.type_of(args[0]);
                if ty == ir::types::F64 {
                    let op = match opcode {
                        Opcode::Fadd => '+',
                        Opcode::Fsub => '-',
                        Opcode::Fmul => '*',
                        Opcode::Fdiv => '/',
                        _ => return unknown(),
                    };
                    set(self.out, format!("{a} {op} {b}"));
                    return Ok(());
                }
                let c = c_type(ty)?;
                let shift = format!("((u64){b} & {})", ty.bits() - 1);
                let value = match opcode {
                    Opcode::Iadd => format!("({c})((u64){a} + (u64){b})"),
                    Opcode::Isub => format!("({c})((u64){a} - (u64){b})"),
                    Opcode::Imul => format!("({c})((u64){a} * (u64){b})"),
                    Opcode::Band => format!("({c})({a} & {b})"),
                    Opcode::Bor => format!("({c})({a} | {b})"),
                    Opcode::Bxor => format!("({c})({a} ^ {b})"),
                    Opcode::Ishl => format!("({c})((u64){a} << {shift})"),
                    Opcode::Ushr => format!("({c})({a} >> {shift})"),
                    Opcode::Sshr => format!("({c})({} >> {shift})", signed(ty, &a)),
                    Opcode::Umin => format!("{a} < {b} ? {a} : {b}"),
                    Opcode::Umax => format!("{a} > {b} ? {a} : {b}"),
                    Opcode::Udiv | Opcode::Urem => {
                        let _ = writeln!(self.out, "  if ({b} == 0) __builtin_trap();");
                        let op = if opcode == Opcode::Udiv { '/' } else { '%' };
                        format!("({c})({a} {op} {b})")
                    }
                    Opcode::UaddOverflow | Opcode::UmulOverflow | Opcode::UsubOverflow => {
                        let op = match opcode {
                            Opcode::UaddOverflow => "add",
                            Opcode::UmulOverflow => "mul",
                            _ => "sub",
                        };
                        let _ = writeln!(
                            self.out,
                            "  v{} = __builtin_{op}_overflow({a}, {b}, &v{});",
                            results[1].as_u32(),
                            results[0].as_u32()
                        );
                        return Ok(());
                    }
                    Opcode::SaddOverflow | Opcode::SmulOverflow | Opcode::SsubOverflow => {
                        let op = match opcode {
                            Opcode::SaddOverflow => "add",
                            Opcode::SmulOverflow => "mul",
                            _ => "sub",
                        };
                        let _ = writeln!(
                            self.out,
                            "  v{} = __builtin_{op}_overflow({}, {}, (i{} *)&v{});",
                            results[1].as_u32(),
                            signed(ty, &a),
                            signed(ty, &b),
                            ty.bits(),
                            results[0].as_u32()
                        );
                        return Ok(());
                    }
                    _ => return unknown(),
                };
                set(self.out, value);
            }
            InstructionData::Unary {
                opcode: Opcode::SetPinnedReg,
                ..
            } => {
                let _ = writeln!(self.out, "  sw_pinned = {};", self.value(args[0]));
            }
            // A float's bits: as wide on both sides, and no conversion.
            InstructionData::LoadNoOffset {
                opcode: Opcode::Bitcast,
                ..
            } => {
                let types = [args[0], results[0]].map(|v| self.type_of(v));
                if !matches!(
                    types,
                    [ir::types::I64, ir::types::F64] | [ir::types::F64, ir::types::I64]
                ) {
                    return unknown();
                }
                let _ = writeln!(
                    self.out,
                    "  __builtin_memcpy(&v{}, &{}, 8);",
                    results[0].as_u32(),
                    self.value(args[0])
                );
            }
            InstructionData::Unary {
                opcode: Opcode::Sqrt,
                ..
            } => set(self.out, format!("__builtin_sqrt({})", self.value(args[0]))),
            InstructionData::Unary {
                opcode: Opcode::FcvtFromUint,
                ..
            } if self.type_of(results[0]) == ir::types::F64 => {
                set(self.out, format!("(double){}", self.value(args[0])));
            }
            InstructionData::Unary { opcode, .. } => {
                let a = self.value(args[0]);
                let to = self.type_of(results[0]);
                let c = c_type(to)?;
                let value = match opcode {
                    Opcode::Ireduce | Opcode::Uextend => format!("({c}){a}"),
                    Opcode::Sextend => {
                        let from = self.type_of(args[0]);
                        format!("({c})(i64){}", signed(from, &a))
                    }
                    Opcode::Bnot => format!("({c})~{a}"),
                    Opcode::Ineg => format!("({c})(0 - (u64){a})"),
                    _ => return unknown(),
                };
                set(self.out, value);
            }
            InstructionData::Ternary {
                opcode: Opcode::Select,
                ..
            } => {
                let [c, a, b] = [0, 1, 2].map(|i| self.value(args[i]));
                set(self.out, format!("{c} ? {a} : {b}"));
            }
            InstructionData::IntCompare { cond, .. } => {
                let ty = self.type_of(args[0]);
                let (mut a, mut b) = (self.value(args[0]), self.value(args[1]));
                let op = match cond {
                    IntCC::Equal => "==",
                    IntCC::NotEqual => "!=",
                    IntCC::SignedLessThan | IntCC::UnsignedLessThan => "<",
                    IntCC::SignedLessThanOrEqual | IntCC::UnsignedLessThanOrEqual => "<=",
                    IntCC::SignedGreaterThan | IntCC::UnsignedGreaterThan => ">",
                    IntCC::SignedGreaterThanOrEqual | IntCC::UnsignedGreaterThanOrEqual => ">=",
                };
                if cond != cond.unsigned() {
                    (a, b) = (signed(ty, &a), signed(ty, &b));
                }
                set(self.out, format!("{a} {op} {b}"));
            }
            InstructionData::FloatCompare { cond, .. } => {
                let (a, b) = (self.value(args[0]), self.value(args[1]));
                let value = match cond {
                    FloatCC::Equal => format!("{a} == {b}"),
                    FloatCC::LessThan => format!("{a} < {b}"),
                    FloatCC::LessThanOrEqual => format!("{a} <= {b}"),
                    FloatCC::Unordered => format!("__builtin_isunordered({a}, {b})"),
                    _ => return unknown(),
                };
                set(self.out, value);
            }
            InstructionData::Load { flags, .. } | InstructionData::Store { flags, .. }
                if big_endian(func, flags) =>
            {
                return unknown();
            }
            InstructionData::Load { opcode, offset, .. } => {
                let to = self.type_of(results[0]);
                let from = match opcode {
                    Opcode::Load => m_type(to)?,
                    Opcode::Uload8 => "M8".to_string(),
                    Opcode::Uload16 => "M16".to_string(),
                    Opcode::Uload32 => "M32".to_string(),
                    _ => return unknown(),
                };
                let at = self.address(args[0], offset.into());
                set(self.out, format!("*(const {from} *){at}"));
            }
            InstructionData::Store { opcode, offset, .. } => {
                let ty = match opcode {
                    Opcode::Store => m_type(self.type_of(args[0]))?,
                    Opcode::Istore8 => "M8".to_string(),
                    Opcode::Istore16 => "M16".to_string(),
                    Opcode::Istore32 => "M32".to_string(),
                    _ => return unknown(),
                };
                let at = self.address(args[1], offset.into());
                let v = self.value(args[0]);
                let _ = writeln!(self.out, "  *({ty} *){at} = {v};");
            }
            InstructionData::StackAddr {
                stack_slot, offset, ..
            } => {
                let offset: i32 = offset.into();
                set(
                    self.out,
                    format!("(u64)ss{} + {offset}", stack_slot.as_u32()),
                );
            }
            InstructionData::UnaryGlobalValue {
                opcode: Opcode::SymbolValue,
                global_value,
            } => {
                let GlobalValueData::Symbol { name, offset, .. } =
                    &func.global_values[global_value]
                else {
                    return unknown();
                };
                let ExternalName::User(name) = name else {
                    return unknown();
                };
                let data = func.params.user_named_funcs()[*name].index;
                self.data.insert(DataId::from_u32(data));
                set(self.out, format!("(u64)d{data} + {}", offset.bits()));
            }
            InstructionData::FuncAddr { func_ref, .. } => {
                let callee = self.named(func_ref)?;
                set(self.out, format!("(u64)f{}", callee.as_u32()));
            }
            InstructionData::NullAry { opcode } => match opcode {
                // clang takes a call to keep x21, and so might leave what was
                // read in it across a call of a body, which counts steps
                // there. The empty `asm` makes it a value of its own.
                Opcode::GetPinnedReg => {
                    let v = results[0].as_u32();
                    let _ = writeln!(
                        self.out,
                        "  v{v} = sw_pinned; __asm__(\"\" : \"+r\"(v{v}));"
                    );
                }
                Opcode::GetStackPointer => set(self.out, "sw_sp".to_string()),
                Opcode::Nop => {}
                _ => return unknown(),
            },
            InstructionData::Call {
                opcode, func_ref, ..
            } => {
                let callee = self.named(func_ref)?;
                let signature = &self.names.get_function_decl(callee).signature;
                let target = format!("f{}", callee.as_u32());
                if signature.call_conv == CallConv::Tail {
                    let width = self.widths.of(callee);
                    let tail = opcode == Opcode::ReturnCall;
                    return self.call_body(&target, &args, width, results, tail);
                }
                if opcode == Opcode::ReturnCall {
                    return unknown();
                }
                let (_, words) = self.arguments(&args, args.len());
                match results {
                    [] => {
                        let _ = writeln!(self.out, "  {target}({words});");
                    }
                    _ => set(self.out, format!("{target}({words})")),
                }
            }
            InstructionData::CallIndirect {
                opcode, sig_ref, ..
            } => {
                let signature = &dfg.signatures[sig_ref];
                if signature.call_conv != CallConv::Tail {
                    return unknown();
                }
                let width = self.widths.pointer(signature.params.len());
                let words = vec!["u64"; width].join(", ");
                let target = format!("((BODY R3 (*)({words})){})", self.value(args[0]));
                let tail = opcode == Opcode::ReturnCallIndirect;
                self.call_body(&target, &args[1..], width, results, tail)?;
            }
            InstructionData::MultiAry {
                opcode: Opcode::Return,
                ..
            } => match args[..] {
                [] => self.out.push_str("  return;\n"),
                [v] => {
                    let _ = writeln!(self.out, "  return {};", self.value(v));
                }
                [a, b, c] => {
                    let [a, b, c] = [a, b, c].map(|v| self.value(v));
                    let _ = writeln!(self.out, "  return (R3){{{a}, {b}, {c}}};");
                }
                _ => return unknown(),
            },
            InstructionData::Jump { destination, .. } => {
                let jump = self.jump(&destination)?;
                let _ = writeln!(self.out, "  {jump}");
            }
            InstructionData::Brif { blocks, .. } => {
                // Cranelift moves the blocks marked cold out of the way.
                let cold = blocks.map(|b| func.layout.is_cold(b.block(&dfg.value_lists)));
                let c = self.value(args[0]);
                let test = match cold {
                    [true, false] => format!("COLD({c})"),
                    [false, true] => format!("WARM({c})"),
                    _ => c,
                };
                let (yes, no) = (self.jump(&blocks[0])?, self.jump(&blocks[1])?);
                let _ = writeln!(self.out, "  if ({test}) {yes} else {no}");
            }
            InstructionData::BranchTable { table, .. } => {
                let table = &dfg.jump_tables[table];
                let _ = writeln!(self.out, "  switch ({}) {{", self.value(args[0]));
                for (i, to) in table.as_slice().iter().enumerate() {
                    let jump = self.jump(to)?;
                    let _ = writeln!(self.out, "  case {i}: {jump}");
                }
                let jump = self.jump(&table.default_block())?;
                let _ = writeln!(self.out, "  default: {jump}\n  }}");
            }
            InstructionData::Trap { .. } => self.out.push_str("  __builtin_trap();\n"),
            InstructionData::CondTrap { opcode, .. } => {
                let not = if opcode == Opcode::Trapz { "!" } else { "" };
                let _ = writeln!(
                    self.out,
                    "  if ({not}{}) __builtin_trap();",
                    self.value(args[0])
                );
            }
            _ => return unknown(),
        }
        Ok(())
    }

    fn address(&self, base: Value, offset: i32) -> String {
        format!("({} + {offset})", self.value(base))
    }
}

/// Whether a load or store asks for big-endian bytes, which the C doesn't say.
fn big_endian(func: &ir::Function, flags: ir::MemFlags) -> bool {
    func.dfg.mem_flags[flags].explicit_endianness() == Some(ir::Endianness::Big)
}

// ------------------------------------------------------------- the frames

impl Frames {
    /// The widest frame that counts towards the limit on recursion, and its
    /// body: not those of `once`, pending once at most, as far as there is
    /// room for them (`n1::OnceRoom`).
    pub(crate) fn widest_body(&self, once: &BTreeSet<FuncId>) -> (usize, Option<FuncId>) {
        let mut room = OnceRoom::default();
        (self.bodies.iter())
            .filter(|&(id, &bytes)| !(once.contains(id) && room.holds(bytes)))
            .map(|(&id, &bytes)| (bytes, Some(id)))
            .max_by_key(|&(bytes, _)| bytes)
            .unwrap_or_default()
    }

    /// Adds the frames in clang's report on `part`: lines
    /// `file:line:name<tab>bytes<tab>kind`. A function may have several lines
    /// (clang may make copies of it), and has at least one, since the limit on
    /// recursion rests on it.
    pub(crate) fn add(&mut self, part: &Part, usage: &str) -> Result<(), String> {
        let mut missing: BTreeSet<usize> = part.lines.keys().copied().collect();
        for report in usage.lines() {
            let parsed = (|| {
                let (place, rest) = report.split_once('\t')?;
                let (bytes, kind) = rest.split_once('\t')?;
                let line = place.split(':').nth(1)?.parse::<usize>().ok()?;
                let function = part.lines.get(&line)?;
                missing.remove(&line);
                let bytes = bytes.parse::<usize>().ok()? + OUTSIDE_FRAME;
                (kind == "static").then_some((*function, bytes))
            })();
            let Some(((kind, id), bytes)) = parsed else {
                return Err(format!("the C compiler's report of a frame: `{report}`"));
            };
            let largest = match kind {
                0 => self.bodies.entry(id).or_default(),
                2 => &mut self.adapter,
                3 => &mut self.stub,
                4 => &mut self.fold,
                5 => &mut self.runtime,
                // A trampoline runs once, in the host's room.
                _ => continue,
            };
            *largest = (*largest).max(bytes);
        }
        if missing.is_empty() {
            Ok(())
        } else {
            Err(format!(
                "the C compiler didn't report the frames of {} of {} functions (-fstack-usage)",
                missing.len(),
                part.lines.len()
            ))
        }
    }
}

impl Module for CModule {
    fn isa(&self) -> &dyn isa::TargetIsa {
        self.object.isa()
    }

    fn declarations(&self) -> &ModuleDeclarations {
        self.object.declarations()
    }

    /// A function defined here is another object's to the object module.
    fn declare_function(
        &mut self,
        name: &str,
        _linkage: Linkage,
        signature: &ir::Signature,
    ) -> ModuleResult<FuncId> {
        self.object
            .declare_function(name, Linkage::Import, signature)
    }

    fn declare_anonymous_function(&mut self, signature: &ir::Signature) -> ModuleResult<FuncId> {
        self.object.declare_anonymous_function(signature)
    }

    /// Data the C code may name must be visible to it.
    fn declare_data(
        &mut self,
        name: &str,
        linkage: Linkage,
        writable: bool,
        tls: bool,
    ) -> ModuleResult<DataId> {
        let linkage = match linkage {
            Linkage::Local => Linkage::Hidden,
            other => other,
        };
        self.object.declare_data(name, linkage, writable, tls)
    }

    fn declare_anonymous_data(&mut self, writable: bool, tls: bool) -> ModuleResult<DataId> {
        self.object.declare_anonymous_data(writable, tls)
    }

    fn define_function_with_control_plane(
        &mut self,
        id: FuncId,
        context: &mut Context,
        _: &mut ControlPlane,
    ) -> ModuleResult<()> {
        self.functions.push((id, context.func.clone()));
        Ok(())
    }

    fn define_function_bytes(
        &mut self,
        id: FuncId,
        alignment: u64,
        bytes: &[u8],
        relocs: &[ModuleReloc],
    ) -> ModuleResult<()> {
        self.object
            .define_function_bytes(id, alignment, bytes, relocs)
    }

    fn define_data(&mut self, id: DataId, data: &DataDescription) -> ModuleResult<()> {
        for (_, function) in &data.function_relocs {
            if let ModuleRelocTarget::User {
                namespace: 0,
                index,
            } = data.function_decls[*function]
            {
                self.taken.push(FuncId::from_u32(index));
            }
        }
        self.object.define_data(id, data)
    }
}

#[cfg(test)]
mod meaning;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn functions_that_tail_call_each_other_take_the_same_words() {
        let f = |i| Node::Function(FuncId::from_u32(i));
        let mut groups = Groups::default();
        for (i, words) in [2, 5, 8, 3].into_iter().enumerate() {
            groups.need(f(i as u32), words);
        }
        groups.need(Node::Pointer(6), 6);
        groups.join(f(0), f(1));
        groups.join(f(1), Node::Pointer(6));
        let widths = Widths(groups);
        let of = |i| widths.of(FuncId::from_u32(i));
        assert_eq!([of(0), of(1), of(2), of(3)], [6, 6, 8, 3]);
        assert_eq!(widths.pointer(6), 6);
    }

    #[test]
    fn the_frames_are_read_by_line_and_kind() {
        let id = FuncId::from_u32;
        let part = Part {
            text: String::new(),
            lines: BTreeMap::from([(10, (0, id(1))), (20, (0, id(2))), (30, (3, id(3)))]),
        };
        let usage = "code.c:10:_Main.a:b\t96\tstatic\ncode.c:20:_Main.c\t320\tstatic\n\
                     code.c:10:_Main.a:b.1\t112\tstatic\ncode.c:30:_apply1\t48\tstatic\n";
        let mut frames = Frames::default();
        frames.add(&part, usage).expect("a report");
        let none = BTreeSet::new();
        let widest = |bytes: usize, n| (bytes + OUTSIDE_FRAME, Some(id(n)));
        assert_eq!(frames.widest_body(&none), widest(320, 2));
        // The frame of a body pending once at most isn't counted, unless it
        // takes more than the room for such frames.
        assert_eq!(frames.widest_body(&BTreeSet::from([id(2)])), widest(112, 1));
        let room = stitchwort_rt::native_abi::ONCE_ROOM;
        frames.bodies.insert(id(1), room);
        let both = BTreeSet::from([id(1), id(2)]);
        assert_eq!(frames.widest_body(&both), widest(320, 2));
        frames.bodies.insert(id(1), room + 1);
        assert_eq!(frames.widest_body(&both), (room + 1, Some(id(1))));
        assert_eq!((frames.stub, frames.adapter), (48 + OUTSIDE_FRAME, 0));
        assert!(
            frames
                .add(&part, &usage.replace("static", "dynamic"))
                .is_err()
        );
        let partial: Vec<&str> = usage.lines().take(3).collect();
        let said = frames
            .add(&part, &partial.join("\n"))
            .expect_err("one is missing");
        assert!(said.contains("frames of 1 of 3 functions"), "{said}");
        assert!(frames.add(&part, "").is_err(), "an empty report");
    }
}
