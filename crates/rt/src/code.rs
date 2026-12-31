//! The machine's code: each body of the IR (a global function's or
//! constant's, a lambda's, the entry) compiled to a flat list of register
//! instructions ([`Instr`]).
//!
//! A frame is a window of registers: the IR's slots first (the parameters
//! in `0..params`), then temporaries for intermediate results. Each
//! instruction names the registers it reads and writes; a call's arguments
//! are a list of registers ([`Ops`], an index into [`Code::ops`]), so a
//! variable is passed without being copied first. Control flow inside a body
//! is jumps; calls, returns and tail calls go through the machine's own
//! frame stack, never the Rust stack.
//!
//! **Moves and reuse** (stage 4, Perceus/Lean-style; fast-runtime.md "As
//! built (stage 4)"). The compiler knows which slots are read later
//! (liveness over the IR), so:
//!
//! - an operand read for the last time is *moved* out of its register
//!   ([`MOVE`] on the register), not copied: the value's reference count
//!   doesn't go up, so a list passed on is still uniquely owned;
//! - a variable that a branch doesn't need is dropped as the branch starts
//!   ([`Instr::Drop`]), so what it held is freed (or becomes unique) early;
//! - a `match` whose scrutinee the arm doesn't need again takes the fields
//!   out ([`Instr::Unpack`]): when the cell is uniquely owned, they're moved,
//!   and if the arm builds a constructor with as many fields, the cell is
//!   kept as a *reuse token* that [`Instr::CtorReuse`] fills in place
//!   instead of allocating. A cell that is shared is never changed: its
//!   fields are copied and it's left alone. The same holds for a variable
//!   known to be a constructor (from an enclosing match) that the branch
//!   drops ([`Instr::DropReuse`]).
//!
//! Taking a record apart before a branch can lose cell reuse: if its cell is
//! unpacked ahead of an `if` while still shared, a branch that would have
//! found it unshared by then can no longer reuse it (SW-7286's
//! `joinTouching`).
//!
//! **Reuse across calls** ([`crate::reuse`]). A call of a function with a
//! copy that takes a token of a size held here passes the token, as one
//! more operand, to the copy, whose code starts with it in hand. The rules:
//!
//! - A token is used by the instruction it's claimed for, in the order the
//!   instructions are emitted: a constructor or call evaluated first gets
//!   it. A constructor takes any token of its size, the innermost first.
//! - A call takes one only if what is still to come on its path can't use
//!   it: the constructors, and the calls of functions with such a copy, in
//!   the expressions evaluated after it (a later operand, a `let`'s body, the
//!   arms after a scrutinee), and the constructor or call whose operand it
//!   is ([`Later`]). So `Node (insert x l) y r` reuses the cell in `Node`,
//!   and `balance (insert x l) y r` in `balance`. A later branch keeps a token
//!   only if every arm can use it, and a token made in a branch is out of
//!   reach of what comes after the branch.
//! - A match keeps the token of a cell it takes apart if its arm builds a
//!   constructor of the size or calls a function with such a copy;
//!   [`Instr::DropReuse`] keeps one if there are fewer than that, counting
//!   only the tokens this body made, not the one it was passed.

use stitchwort_core::collections::HashMap;

use crate::ir::{Body, Expr, GlobalId, Lit, MatchKind, PrimOp, Program, Reuse, Slot};
use crate::value::Value;

/// A register: an index into the current frame.
pub type Reg = u32;

/// On a register in [`Code::ops`] (or [`Instr::Apply`]'s function): the
/// value is moved out of the register, which isn't read again.
pub const MOVE: Reg = 1 << 31;

/// No register: a [`Instr::Unpack`] that keeps no reuse token.
pub const NO_REG: Reg = u32::MAX;

/// A list of registers: `len` entries of [`Code::ops`] from `start`.
#[derive(Clone, Copy, Debug)]
pub struct Ops {
    pub start: u32,
    pub len: u32,
}

#[derive(Clone, Copy, Debug)]
pub enum Instr {
    Move {
        dst: Reg,
        src: Reg,
    },
    /// Moves the value: `src` isn't read again.
    Take {
        dst: Reg,
        src: Reg,
    },
    /// Drops the register's value: it isn't read again.
    Drop {
        reg: Reg,
    },
    /// A value from the program's constant pool.
    Const {
        dst: Reg,
        k: u32,
    },
    /// A value the current closure captured.
    Captured {
        dst: Reg,
        i: u32,
    },
    /// A global's value: a constant's (computed on first use), or a
    /// function or native as a function value.
    Global {
        dst: Reg,
        g: u32,
    },
    /// A call of a global function with all its arguments.
    Call {
        dst: Reg,
        g: u32,
        args: Ops,
    },
    /// The same, in tail position: the callee replaces this frame.
    TailCall {
        g: u32,
        args: Ops,
    },
    Prim {
        dst: Reg,
        op: PrimOp,
        args: Ops,
    },
    /// An effect runtime native ([`PrimOp::Effect`]) in tail position: what
    /// it calls replaces this frame.
    TailPrim {
        op: PrimOp,
        args: Ops,
    },
    /// A global function or native with too few arguments.
    Pap {
        dst: Reg,
        g: u32,
        args: Ops,
    },
    /// A function value applied to arguments (eval/apply).
    Apply {
        dst: Reg,
        f: Reg,
        args: Ops,
    },
    TailApply {
        f: Reg,
        args: Ops,
    },
    Closure {
        dst: Reg,
        lambda: u32,
        args: Ops,
    },
    /// The closure of a lambda that captures nothing. It is built on first
    /// use and then held by the run (`State::statics`), so every read is the
    /// same shared closure and a lambda is allocated once, not each time
    /// its expression is evaluated.
    StaticClosure {
        dst: Reg,
        lambda: u32,
    },
    /// A constructor with at least one field.
    Ctor {
        dst: Reg,
        tag: u32,
        args: Ops,
    },
    /// The same, in the cell held by `token` if it's a uniquely owned cell
    /// with as many fields (left by [`Instr::Unpack`] or
    /// [`Instr::DropReuse`]); otherwise a new one. The token is used up.
    CtorReuse {
        dst: Reg,
        tag: u32,
        args: Ops,
        token: Reg,
    },
    /// Jumps to `tables[table][tag]`, by the constructor's tag.
    Switch {
        src: Reg,
        table: u32,
    },
    /// Field `i` of a constructor.
    Field {
        dst: Reg,
        src: Reg,
        i: u32,
    },
    /// Takes the constructor out of `src` (not read again) and puts its
    /// fields in registers: `fields` is pairs of a field's index and its
    /// register. If the cell is uniquely owned, the fields are moved out,
    /// and the cell, emptied, is the reuse token in `token` (unless
    /// `token` is [`NO_REG`]); otherwise they're copied and `token` is
    /// left empty. A field whose register is [`NO_REG`] the arm doesn't
    /// use: it's dropped if the cell is unique, and left alone if not. Every
    /// field is named, so native code frees a unique cell (or empties it
    /// for its token) inline, without a walk over unknown fields.
    Unpack {
        src: Reg,
        fields: Ops,
        token: Reg,
    },
    /// Drops `src`'s value (not read again), keeping its cell as a reuse
    /// token in `token` if it's a uniquely owned constructor cell of `size`
    /// fields; otherwise `token` is left empty.
    DropReuse {
        src: Reg,
        token: Reg,
        size: u32,
    },
    /// Jumps to `zero` if the `Nat` is zero.
    NatCase {
        src: Reg,
        zero: u32,
    },
    /// The `Nat` one less (it isn't zero).
    NatPred {
        dst: Reg,
        src: Reg,
    },
    /// Jumps to `neg` if the `Int` is negative.
    IntCase {
        src: Reg,
        neg: u32,
    },
    /// The `Int` (not negative) as a `Nat`.
    IntOfNat {
        dst: Reg,
        src: Reg,
    },
    /// `-x - 1` of the `Int` (negative), as a `Nat`.
    IntNegSucc {
        dst: Reg,
        src: Reg,
    },
    /// A `Text`'s characters, as a `List Char`.
    TextChars {
        dst: Reg,
        src: Reg,
    },
    /// Jumps by a `Nat`'s value: [`Code::num_tables`].
    NumSwitch {
        src: Reg,
        table: u32,
    },
    JumpIfFalse {
        cond: Reg,
        target: u32,
    },
    /// `if %op(args) then …` for a native test ([`is_test`]): jumps to
    /// `target` if it's false, without making a `Bool` (a combined
    /// `Prim` and `JumpIfFalse`).
    Test {
        op: PrimOp,
        args: Ops,
        target: u32,
    },
    Jump {
        target: u32,
    },
    Return {
        src: Reg,
    },
    Unreachable,
    /// Field `i` of the constructor in `src`, which the frame holds lent
    /// (borrowed: [`crate::borrow`]), lent in `dst` too: native code loads
    /// it without an increment, and the machine keeps a copy it doesn't
    /// count in the allocation trace. `dst` may be `src`, which then holds
    /// the field instead; otherwise `dst` holds nothing lent before.
    Peek {
        dst: Reg,
        src: Reg,
        i: u32,
    },
    /// `src`'s lent value, lent in `dst` too (as [`Instr::Peek`]).
    Lend {
        dst: Reg,
        src: Reg,
    },
    /// The end of `reg`'s lent value, or nothing if it holds none: native
    /// code does nothing, and the machine drops its copy, panicking if
    /// that copy was the last reference (an owner let go of a value while
    /// it was lent).
    Forget {
        reg: Reg,
    },
    /// `reg`'s lent value becomes owned, by an increment, before it is
    /// moved where values are kept (a constructor, an owned parameter, a
    /// result).
    Own {
        reg: Reg,
    },
}

/// A [`Instr::NumSwitch`]'s targets.
pub use crate::shared::NumTable;

/// One body's code.
#[derive(Debug)]
pub struct Code {
    pub instrs: Vec<Instr>,
    pub ops: Vec<Reg>,
    pub tables: Vec<Box<[u32]>>,
    pub num_tables: Vec<NumTable>,
    /// The frame's registers, slots and temporaries.
    pub regs: u32,
    /// How many arguments it takes, in registers `0..params`.
    pub params: u32,
    /// Per parameter, whether it is borrowed ([`crate::borrow`]): the
    /// caller keeps its reference, and this body only reads it. Empty if
    /// none is.
    pub borrowed: Box<[bool]>,
}

impl Code {
    /// Whether parameter `j` is borrowed.
    #[inline]
    pub fn borrows(&self, j: usize) -> bool {
        self.borrowed.get(j).copied().unwrap_or(false)
    }
}

/// What the machine runs: the code of every body, and the constants.
pub struct Image {
    pub codes: Vec<Code>,
    /// Each global's code, for a function or constant.
    pub global_code: Vec<Option<u32>>,
    pub lambda_code: Vec<u32>,
    pub entry_code: u32,
    /// The constant pool: literals, and values like `y => Done y`.
    pub pool: Vec<Value>,
    /// The code of each copy taking a reuse token ([`crate::reuse`]) or
    /// lending ([`crate::lend`]), to its original's: the depth note counts their frames together.
    pub folds: HashMap<u32, u32>,
    /// Which globals are constants of closed data ([`data_constants`]):
    /// their first use by the program (a constant the host evaluates as the
    /// root still counts) builds the value as if it stood at the use,
    /// taking no step and no frame of the limits.
    pub data: Vec<bool>,
}

/// The pool's first entries.
pub const ERASED: u32 = 0;
pub const DONE_K: u32 = 1;

/// Compiles every body of `program`.
///
/// Recursion over a body (`fill`, `builds`, `Compiler::expr`) has no guard of
/// its own. Depth: its input is bounded earlier. Lowered code stops at
/// lowering's stack limit, and a level of lowering's recursion takes about
/// 2.4 KiB of stack against about 700 bytes for this one (release build,
/// a chain of `let`s), so a body lowering accepts fits; decoded code is at
/// most [`crate::codec`]'s depth limit. `Program::validate` is lighter still
/// (a 400,000-deep body fits a 256 MiB stack).
pub fn compile(program: &Program) -> Image {
    let mut image = compile_owning(program);
    crate::borrow::apply(program, &mut image);
    // What borrowing added to a body ([`Compiler::compile`]).
    for code in &mut image.codes {
        code.instrs.shrink_to_fit();
        code.ops.shrink_to_fit();
    }
    image.pool.shrink_to_fit();
    #[cfg(feature = "apply-sites")]
    record_apply_sites(&image);
    image
}

/// [`compile`] before borrowing: every parameter is owned.
pub(crate) fn compile_owning(program: &Program) -> Image {
    #[cfg(feature = "apply-sites")]
    crate::apply_sites::CLASSES.with(|c| *c.borrow_mut() = crate::apply_sites::classify(program));
    let mut pool = Pool {
        values: vec![
            Value::Erased,
            Value::Fun(crate::value_census::new_fun(crate::value::Fun::DoneK)),
        ],
        texts: HashMap::default(),
    };
    // Kept for the whole run: grown by doubling, it held up to twice the
    // room it needed (SW-7272).
    let mut codes = Vec::with_capacity(program.globals.len() + program.lambdas.len() + 1);
    let mut global_code = Vec::with_capacity(program.globals.len());
    for (g, global) in program.globals.iter().enumerate() {
        use crate::ir::GlobalKind;
        let own = match global.reuse {
            Reuse::Copy { of, .. } | Reuse::Lends { of, .. } => of,
            _ => GlobalId(u32::try_from(g).expect("globals fit")),
        };
        let own = crate::loop_records::is_copy(&global.name).then_some(own);
        let code = match &global.kind {
            GlobalKind::Function { params, body } => {
                let token = match global.reuse {
                    Reuse::Copy { size, .. } => Some(size as usize),
                    _ => None,
                };
                let mut cx = Compiler::new(program, &mut pool, Copies::Made, *params, body.frame);
                cx.own = own;
                cx.compile(&body.expr, token);
                #[cfg(feature = "apply-sites")]
                crate::apply_sites::finish_code();
                Some(cx.code)
            }
            GlobalKind::Constant { body } => {
                let mut cx = Compiler::new(program, &mut pool, Copies::Made, 0, body.frame);
                cx.compile(&body.expr, None);
                #[cfg(feature = "apply-sites")]
                crate::apply_sites::finish_code();
                Some(cx.code)
            }
            GlobalKind::Native(_) => None,
        };
        global_code.push(code.map(|c| {
            codes.push(c);
            u32::try_from(codes.len() - 1).expect("codes fit")
        }));
    }
    let mut lambda_code = Vec::with_capacity(program.lambdas.len());
    for lambda in &program.lambdas {
        let mut cx = Compiler::new(
            program,
            &mut pool,
            Copies::Made,
            lambda.params,
            lambda.body.frame,
        );
        cx.compile(&lambda.body.expr, None);
        #[cfg(feature = "apply-sites")]
        crate::apply_sites::finish_code();
        codes.push(cx.code);
        lambda_code.push(u32::try_from(codes.len() - 1).expect("codes fit"));
    }
    let mut cx = Compiler::new(program, &mut pool, Copies::Made, 0, program.entry.frame);
    cx.compile(&program.entry.expr, None);
    #[cfg(feature = "apply-sites")]
    crate::apply_sites::finish_code();
    codes.push(cx.code);
    let entry_code = u32::try_from(codes.len() - 1).expect("codes fit");
    let mut folds = HashMap::default();
    for (global, code) in program.globals.iter().zip(&global_code) {
        if let (Reuse::Copy { of, .. } | Reuse::Lends { of, .. }, Some(code)) =
            (&global.reuse, code)
            && let Some(original) = global_code[of.0 as usize]
        {
            folds.insert(*code, original);
        }
    }
    Image {
        codes,
        global_code,
        lambda_code,
        entry_code,
        pool: pool.values,
        folds,
        data: data_constants(program),
    }
}

/// The longest chain of data constants, each built from the one before,
/// that is still built uncounted. Building a constant's first use runs
/// the constants it refers to on the stack, and an uncounted first use
/// skips the native code's stack backstop, so an unbounded chain (a
/// generated program of hundreds of thousands) would reach the guard page
/// instead of running out cleanly. A deeper constant keeps its counted
/// frame, which carries the backstop.
pub const DATA_CHAIN_DEPTH: u32 = 64;

/// Which globals are constants whose body is closed data: literals,
/// constructors of such, and globals that are functions, natives or such
/// constants, no more than [`DATA_CHAIN_DEPTH`] deep. Building one runs no
/// call, effect or check of the limits, so the runners build it on its
/// first use as they would build the same expression in place: in a frame
/// of its own that counts no step and no frame (the value is still kept, so
/// later uses share it). Every other constant, such as one computed by a
/// call, is entered as a call is.
pub fn data_constants(program: &Program) -> Vec<bool> {
    use crate::ir::GlobalKind;
    /// The depth of `e` as data (the constants it refers to, counted along
    /// the longest chain), or `None` if it isn't data.
    fn depth(e: &Expr, program: &Program, known: &[Option<u32>]) -> Option<u32> {
        match e {
            Expr::Lit(_) | Expr::Erased | Expr::DoneK => Some(0),
            Expr::Global(g) => match program.globals[g.0 as usize].kind {
                GlobalKind::Constant { .. } => known[g.0 as usize],
                GlobalKind::Function { .. } | GlobalKind::Native(_) => Some(0),
            },
            Expr::Ctor(_, _, fields) => fields
                .iter()
                .try_fold(0, |d, f| Some(d.max(depth(f, program, known)?))),
            _ => None,
        }
    }
    // The fixpoint starts from nothing known, so a constant on a cycle is
    // never marked; otherwise constants mostly refer to earlier ones and it
    // settles in a pass or two.
    let mut known: Vec<Option<u32>> = vec![None; program.globals.len()];
    loop {
        let mut changed = false;
        for (i, global) in program.globals.iter().enumerate() {
            if known[i].is_none()
                && let GlobalKind::Constant { body } = &global.kind
                && let Some(d) = depth(&body.expr, program, &known)
                && d < DATA_CHAIN_DEPTH
            {
                known[i] = Some(d + 1);
                changed = true;
            }
        }
        if !changed {
            return known.iter().map(Option::is_some).collect();
        }
    }
}

/// Matches the sites [`crate::apply_sites::note`] noted while compiling
/// `image` to its instructions, for [`crate::apply_sites::activate`].
#[cfg(feature = "apply-sites")]
fn record_apply_sites(image: &Image) {
    let mut starts = Vec::new();
    let mut sites = Vec::new();
    let per_code = crate::apply_sites::PER_CODE.with(|c| std::mem::take(&mut *c.borrow_mut()));
    assert_eq!(per_code.len(), image.codes.len());
    for (code, noted) in image.codes.iter().zip(per_code) {
        starts.push(sites.len());
        let mut queues: [std::collections::VecDeque<Option<crate::apply_sites::Site>>; 3] =
            Default::default();
        for (kind, site) in noted {
            queues[kind as usize].push_back(site);
        }
        for instr in &code.instrs {
            let kind = match instr {
                Instr::Apply { .. } | Instr::TailApply { .. } => Some(0),
                Instr::Call { .. } | Instr::TailCall { .. } => Some(1),
                Instr::Closure { .. } => Some(2),
                _ => None,
            };
            sites.push(kind.and_then(|k| queues[k].pop_front().flatten()));
        }
        assert!(
            queues.iter().all(|q| q.is_empty()),
            "apply sites: a code's noted sites and instructions differ"
        );
    }
    *crate::apply_sites::PENDING.lock().unwrap() =
        Some(crate::apply_sites::Table { starts, sites });
}

/// What [`plan`] finds.
#[derive(Default)]
pub(crate) struct Plan {
    /// The calls that would be passed a token, with its size, in the order
    /// met: what [`crate::reuse`] makes copies of.
    pub given: Vec<(GlobalId, usize)>,
    /// What becomes of the token the body is itself given.
    pub exits: Exits,
}

/// Where the paths of a copy's code stop holding the token it is given:
/// each instruction that uses it, and each that leaves with it unused.
#[derive(Default)]
pub(crate) struct Exits {
    /// The constructors that fill it.
    pub fills: usize,
    /// The functions whose copies it is passed on to, one for each call.
    pub passes: Vec<GlobalId>,
    /// The returns, and the tail calls that aren't given it.
    pub unused: usize,
}

/// Where the code of `body` (with `params` parameters, and given a reuse
/// token of size `token` if it's a copy's) would pass a reuse token to a
/// function, were there a copy of every function and size that `wants`
/// says, and what it would do with its own. `own` is the loop whose body it
/// is, if it carries a record as its fields.
pub(crate) fn plan(
    program: &Program,
    params: u32,
    body: &Body,
    token: Option<usize>,
    own: Option<GlobalId>,
    wants: &dyn Fn(GlobalId, usize) -> bool,
) -> Plan {
    let mut pool = Pool::default();
    let mut cx = Compiler::new(
        program,
        &mut pool,
        Copies::Planning(wants),
        params,
        body.frame,
    );
    cx.own = own;
    cx.compile(&body.expr, token);
    let passed = cx.passed;
    Plan {
        exits: passed.map_or_else(Exits::default, |reg| exits(&cx.code, reg)),
        given: cx.planned,
    }
}

/// What becomes of the token that `code` is given in `reg`, along every path
/// from its start.
fn exits(code: &Code, reg: Reg) -> Exits {
    let mut out = Exits::default();
    let mut seen = vec![false; code.instrs.len()];
    let mut to_visit = vec![0];
    while let Some(pc) = to_visit.pop() {
        if std::mem::replace(&mut seen[pc as usize], true) {
            continue;
        }
        let instr = &code.instrs[pc as usize];
        match instr {
            Instr::CtorReuse { token, .. } if *token == reg => {
                out.fills += 1;
                continue;
            }
            Instr::Call { g, args, .. } | Instr::TailCall { g, args }
                if code.ops[args.start as usize..][..args.len as usize].contains(&(reg | MOVE)) =>
            {
                out.passes.push(GlobalId(*g));
                continue;
            }
            Instr::Return { .. }
            | Instr::TailCall { .. }
            | Instr::TailApply { .. }
            | Instr::TailPrim { .. } => out.unused += 1,
            _ => {}
        }
        if crate::borrow::successors(code, instr, &mut to_visit) {
            to_visit.push(pc + 1);
        }
    }
    out
}

/// A native that makes a `Bool`, which [`Instr::Test`] tests directly.
pub fn is_test(op: PrimOp) -> bool {
    use crate::natives::{ArrayNative, IntNative, TextNative};
    use stitchwort_core::native::Native;
    matches!(
        op,
        PrimOp::Nat(Native::Leq | Native::EqNat)
            | PrimOp::IntEqual
            | PrimOp::TextEqual
            | PrimOp::Int(IntNative::IntLeq | IntNative::IntLess)
            | PrimOp::Text(TextNative::TextIsEmpty)
            | PrimOp::Array(ArrayNative::Inside)
    )
}

/// Whether `e` is a native test ([`is_test`]) under any `let`s.
fn ends_in_test(e: &Expr) -> bool {
    match e {
        Expr::Let(_, _, b) => ends_in_test(b),
        Expr::Prim(op, _) => is_test(*op),
        _ => false,
    }
}

// ---------------------------------------------------------------- liveness

/// A set of slots.
#[derive(Clone, Default)]
struct Slots(Vec<u64>);

impl Slots {
    fn insert(&mut self, s: Slot) {
        let i = (s / 64) as usize;
        if self.0.len() <= i {
            self.0.resize(i + 1, 0);
        }
        self.0[i] |= 1 << (s % 64);
    }

    fn remove(&mut self, s: Slot) {
        if let Some(w) = self.0.get_mut((s / 64) as usize) {
            *w &= !(1 << (s % 64));
        }
    }

    fn contains(&self, s: Slot) -> bool {
        self.0
            .get((s / 64) as usize)
            .is_some_and(|w| w & (1 << (s % 64)) != 0)
    }

    fn add(&mut self, other: &Slots) {
        if self.0.len() < other.0.len() {
            self.0.resize(other.0.len(), 0);
        }
        for (a, b) in self.0.iter_mut().zip(&other.0) {
            *a |= b;
        }
    }

    fn iter(&self) -> impl Iterator<Item = Slot> + '_ {
        self.0.iter().enumerate().flat_map(|(i, w)| {
            (0..64)
                .filter(move |b| w & (1 << b) != 0)
                .map(move |b| u32::try_from(i * 64 + b).expect("slots fit"))
        })
    }
}

/// The slots each expression in `e` reads, by its address: computed once
/// per body, bottom up, so that asking at every level of a deeply nested
/// expression (a long list literal) stays linear.
///
/// Only reads of the value a slot holds where the expression starts count:
/// a slot that a `let` or a match arm inside it binds is left out (with the
/// reads of that binding). Sibling scopes share slots, so counting those
/// reads would keep a slot live through an earlier sibling that uses it for
/// the last time, and its value would be copied rather than moved there.
type Uses = HashMap<*const Expr, Slots>;

fn fill(e: &Expr, cache: &mut Uses) -> Slots {
    let mut out = Slots::default();
    let mut add = |x: &Expr, cache: &mut Uses| out.add(&fill(x, cache));
    match e {
        Expr::Local(_)
        | Expr::Captured(_)
        | Expr::Global(_)
        | Expr::Erased
        | Expr::Lit(_)
        | Expr::DoneK
        | Expr::Unreachable => {}
        Expr::Call(_, args)
        | Expr::Prim(_, args)
        | Expr::PartialApp(_, args)
        | Expr::Closure(_, args)
        | Expr::Ctor(_, _, args) => args.iter().for_each(|a| add(a, cache)),
        Expr::Apply(f, args) => {
            add(f, cache);
            args.iter().for_each(|a| add(a, cache));
        }
        Expr::Let(slot, value, body) => {
            add(value, cache);
            let mut inner = fill(body, cache);
            inner.remove(*slot);
            out.add(&inner);
        }
        Expr::Match(scrutinee, _, arms) => {
            add(scrutinee, cache);
            for arm in arms {
                let mut inner = fill(&arm.body, cache);
                for (_, s) in &arm.fields {
                    inner.remove(*s);
                }
                out.add(&inner);
            }
        }
        Expr::NumSwitch(scrutinee, arms, default) => {
            add(scrutinee, cache);
            arms.iter().for_each(|(_, body)| add(body, cache));
            add(default, cache);
        }
        Expr::If(cond, then, otherwise) => {
            add(cond, cache);
            add(then, cache);
            add(otherwise, cache);
        }
    }
    if let Expr::Local(s) = e {
        out.insert(*s);
    }
    cache.insert(e as *const Expr, out.clone());
    out
}

/// How many constructors with `n` fields `e` builds on one path at most,
/// counting too each call of a global that `call` says takes a token of
/// that size: how many reuse tokens of that size it could use.
fn builds(e: &Expr, n: usize, call: &dyn Fn(GlobalId) -> bool) -> usize {
    let all = |es: &[Expr]| es.iter().map(|a| builds(a, n, call)).sum::<usize>();
    match e {
        Expr::Ctor(_, _, args) => usize::from(args.len() == n) + all(args),
        Expr::Local(_)
        | Expr::Captured(_)
        | Expr::Global(_)
        | Expr::Erased
        | Expr::Lit(_)
        | Expr::DoneK
        | Expr::Unreachable => 0,
        Expr::Call(g, args) => usize::from(call(*g)) + all(args),
        Expr::Prim(_, args) | Expr::PartialApp(_, args) | Expr::Closure(_, args) => all(args),
        Expr::Apply(f, args) => builds(f, n, call) + all(args),
        Expr::Let(_, value, body) => builds(value, n, call) + builds(body, n, call),
        Expr::Match(_, _, arms) => arms
            .iter()
            .map(|arm| builds(&arm.body, n, call))
            .max()
            .unwrap_or(0),
        Expr::NumSwitch(_, arms, default) => arms
            .iter()
            .map(|(_, body)| builds(body, n, call))
            .max()
            .unwrap_or(0)
            .max(builds(default, n, call)),
        Expr::If(cond, then, otherwise) => {
            builds(cond, n, call) + builds(then, n, call).max(builds(otherwise, n, call))
        }
    }
}

/// How many tokens of size `n` every path of `e` could use: as [`builds`],
/// but of the branch that uses fewest. `None` if no path goes on from `e`.
fn surely(e: &Expr, n: usize, call: &dyn Fn(GlobalId) -> bool) -> Option<usize> {
    let all = |es: &[Expr]| -> Option<usize> { es.iter().map(|a| surely(a, n, call)).sum() };
    let least = |es: &mut dyn Iterator<Item = &Expr>| es.filter_map(|a| surely(a, n, call)).min();
    match e {
        Expr::Unreachable => None,
        Expr::Local(_)
        | Expr::Captured(_)
        | Expr::Global(_)
        | Expr::Erased
        | Expr::Lit(_)
        | Expr::DoneK => Some(0),
        Expr::Ctor(_, _, args) => Some(usize::from(args.len() == n) + all(args)?),
        Expr::Call(g, args) => Some(usize::from(call(*g)) + all(args)?),
        Expr::Prim(_, args) | Expr::PartialApp(_, args) | Expr::Closure(_, args) => all(args),
        Expr::Apply(f, args) => Some(surely(f, n, call)? + all(args)?),
        Expr::Let(_, value, body) => Some(surely(value, n, call)? + surely(body, n, call)?),
        Expr::Match(_, _, arms) => least(&mut arms.iter().map(|arm| &arm.body)),
        Expr::NumSwitch(_, arms, default) => {
            least(&mut arms.iter().map(|(_, body)| body).chain([&**default]))
        }
        Expr::If(cond, then, otherwise) => {
            Some(surely(cond, n, call)? + least(&mut [&**then, &**otherwise].into_iter())?)
        }
    }
}

/// A reuse token held: a register that may hold an emptied cell for a
/// constructor of `size` fields.
#[derive(Clone, Copy)]
struct Token {
    size: usize,
    reg: Reg,
    /// The token a copy is passed, rather than one this body made.
    passed: bool,
    /// How many entries of [`Compiler::later`] there were when it was made.
    /// It is held only to the end of the branch that made it, so those can't
    /// use it.
    beyond: usize,
}

/// What is evaluated after the expression being compiled, on its path, and
/// may use tokens that a call there mustn't take.
#[derive(Clone, Copy)]
enum Later<'a> {
    Expr(&'a Expr),
    /// One of two branches.
    Either(&'a Expr, &'a Expr),
    /// The constructor of this many fields whose operands are being
    /// compiled.
    Ctor(usize),
    /// The call of this function whose operands are being compiled.
    Call(GlobalId),
}

/// The copies of functions that calls can pass a token to.
#[derive(Clone, Copy)]
enum Copies<'a> {
    /// The program's own ([`Reuse::Copies`]).
    Made,
    /// While planning them ([`plan`]): a copy of every function and size
    /// this says, each standing in for itself.
    Planning(&'a dyn Fn(GlobalId, usize) -> bool),
}

// ---------------------------------------------------------------- compiler

/// The constant pool as it is built.
#[derive(Default)]
struct Pool {
    values: Vec<Value>,
    /// Each text literal's constant: one text however many bodies use it.
    /// The direct pass puts the same index of direct entries, a few
    /// kilobytes, in every lookup (`direct::handlers`, SW-7298).
    texts: HashMap<std::rc::Rc<str>, u32>,
}

struct Compiler<'a> {
    program: &'a Program,
    pool: &'a mut Pool,
    copies: Copies<'a>,
    code: Code,
    /// The next free temporary.
    next: Reg,
    /// The first temporary: registers below are the IR's slots.
    first_temp: Reg,
    /// The slots bound in the current scope.
    bound: Slots,
    /// Slots known to hold a constructor with this many fields (from an
    /// enclosing match), innermost last.
    known: Vec<(Slot, usize)>,
    /// The reuse tokens held, innermost last.
    tokens: Vec<Token>,
    /// Every register a token was made in: what a token claimed must be.
    token_regs: Slots,
    /// What is evaluated after the expression being compiled ([`Later`]).
    later: Vec<Later<'a>>,
    /// How many tokens of a size every path of an expression could use, by
    /// its address ([`surely`]), for [`Compiler::spare`].
    sure: HashMap<(*const Expr, usize), Option<usize>>,
    /// The loop this is the body of, if it's one that carries a record as
    /// its fields ([`crate::loop_records`]): see [`Compiler::claim_for_call`].
    own: Option<GlobalId>,
    /// While planning a copy: the register its token is in.
    passed: Option<Reg>,
    /// While planning: the calls given a token, with its size.
    planned: Vec<(GlobalId, usize)>,
    /// The slots each expression of the body reads.
    cache: Uses,
}

impl<'a> Compiler<'a> {
    fn new(
        program: &'a Program,
        pool: &'a mut Pool,
        copies: Copies<'a>,
        params: u32,
        frame: u32,
    ) -> Self {
        Compiler {
            program,
            pool,
            copies,
            code: Code {
                instrs: Vec::new(),
                ops: Vec::new(),
                tables: Vec::new(),
                num_tables: Vec::new(),
                regs: frame,
                params,
                borrowed: Box::default(),
            },
            next: frame,
            first_temp: frame,
            bound: Slots::default(),
            known: Vec::new(),
            tokens: Vec::new(),
            token_regs: Slots::default(),
            later: Vec::new(),
            sure: HashMap::default(),
            own: None,
            passed: None,
            planned: Vec::new(),
            cache: HashMap::default(),
        }
    }

    /// The code of a body whose value is `expr`. With `token`, it's a
    /// copy's, whose last parameter is a reuse token of that size, which
    /// the IR never reads (`Program::validate`); planning, the token is in
    /// a temporary instead, as the body is the original's.
    fn compile(&mut self, expr: &'a Expr, token: Option<usize>) {
        let params = self.code.params;
        let token = token.map(|size| {
            let reg = match self.copies {
                Copies::Made => params - 1,
                Copies::Planning(_) => self.temp(),
            };
            (size, reg)
        });
        for p in 0..params {
            if token.is_none_or(|(_, reg)| reg != p) {
                self.bound.insert(p);
            }
        }
        if let Some((size, reg)) = token {
            self.tokens.push(Token {
                size,
                reg,
                passed: true,
                beyond: 0,
            });
            self.token_regs.insert(reg);
            self.passed = Some(reg);
        }
        fill(expr, &mut self.cache);
        let dst = self.temp();
        self.expr(expr, dst, true, &Slots::default());
        // Code that is kept lives as long as the run: without this, the
        // room the vectors kept for growing was about a third of the
        // image (SW-7298).
        if let Copies::Made = self.copies {
            self.code.instrs.shrink_to_fit();
            self.code.ops.shrink_to_fit();
        }
    }

    /// Adds the slots `e` reads to `out`.
    fn uses(&self, e: &Expr, out: &mut Slots) {
        out.add(&self.cache[&(e as *const Expr)]);
    }

    fn uses_of(&self, e: &Expr) -> Slots {
        self.cache[&(e as *const Expr)].clone()
    }

    fn temp(&mut self) -> Reg {
        let r = self.next;
        self.next += 1;
        self.code.regs = self.code.regs.max(self.next);
        r
    }

    fn emit(&mut self, instr: Instr) -> usize {
        self.code.instrs.push(instr);
        self.code.instrs.len() - 1
    }

    fn here(&self) -> u32 {
        u32::try_from(self.code.instrs.len()).expect("code fits")
    }

    fn constant(&mut self, v: Value) -> u32 {
        self.pool.values.push(v);
        u32::try_from(self.pool.values.len() - 1).expect("pool fits")
    }

    fn text(&mut self, t: &std::rc::Rc<str>) -> u32 {
        if let Some(k) = self.pool.texts.get(t) {
            return *k;
        }
        let k = self.constant(Value::Text(crate::text::Text::from(&**t)));
        self.pool.texts.insert(t.clone(), k);
        k
    }

    fn push_ops(&mut self, regs: impl IntoIterator<Item = Reg>) -> Ops {
        let start = u32::try_from(self.code.ops.len()).expect("ops fit");
        self.code.ops.extend(regs);
        let len = u32::try_from(self.code.ops.len()).expect("ops fit") - start;
        Ops { start, len }
    }

    /// The register holding `e`'s value: a slot that `e` reads, or a new
    /// temporary that it's computed into. `live` is what's read after it.
    fn operand(&mut self, e: &'a Expr, live: &Slots) -> Reg {
        if let Expr::Local(s) = e {
            return *s;
        }
        let t = self.temp();
        self.expr(e, t, false, live);
        t
    }

    /// The registers holding the values of `es`, computed in order, for an
    /// instruction that reads them all at once; `live` is what's read after
    /// that instruction. With `moves`, each register read for the last time
    /// is marked [`MOVE`].
    fn operands(&mut self, es: &[&'a Expr], live: &Slots, moves: bool) -> Vec<Reg> {
        // after[j]: what's read after es[j] is computed (the instruction
        // reads the slots of the `Local` operands before it, too).
        let mut after = vec![live.clone(); es.len()];
        for j in (0..es.len().saturating_sub(1)).rev() {
            let mut a = after[j + 1].clone();
            self.uses(es[j + 1], &mut a);
            after[j] = a;
        }
        let mut locals = Slots::default();
        let mut regs = Vec::with_capacity(es.len());
        let base = self.later.len();
        self.later
            .extend(es.iter().skip(1).rev().map(|e| Later::Expr(e)));
        for (j, e) in es.iter().enumerate() {
            if j > 0 {
                self.later.pop();
            }
            if let Expr::Local(s) = e {
                regs.push(*s);
                locals.insert(*s);
                continue;
            }
            let mut l = std::mem::take(&mut after[j]);
            l.add(&locals);
            let t = self.temp();
            self.expr(e, t, false, &l);
            regs.push(t);
        }
        self.later.truncate(base);
        if moves {
            for j in 0..regs.len() {
                let r = regs[j];
                let last = !regs[j + 1..].contains(&r);
                let dead = r >= self.first_temp || !live.contains(r);
                if last && dead {
                    regs[j] |= MOVE;
                }
            }
        }
        regs
    }

    fn operand_ops(&mut self, es: &'a [Expr], live: &Slots, moves: bool) -> Ops {
        let es: Vec<&Expr> = es.iter().collect();
        let regs = self.operands(&es, live, moves);
        self.push_ops(regs)
    }

    /// Compiles condition `cond`: the instruction that jumps, to a target
    /// to be patched, if it's false. `live` is what the branches read, and
    /// what's read after them. A native test makes no `Bool`, under `let`s
    /// too (`let m = n + 7; k == m`): their slots are added to `lets` and
    /// stay bound, for the caller to have dropped.
    fn jump_unless(&mut self, cond: &'a Expr, live: &Slots, lets: &mut Vec<Slot>) -> usize {
        match cond {
            Expr::Prim(op, args) if is_test(*op) => {
                let args = self.operand_ops(args, live, false);
                self.emit(Instr::Test {
                    op: *op,
                    args,
                    target: 0,
                })
            }
            Expr::Let(slot, value, body) if ends_in_test(body) && !live.contains(*slot) => {
                let mut l = live.clone();
                self.uses(body, &mut l);
                l.remove(*slot);
                self.later.push(Later::Expr(body));
                self.expr(value, *slot, false, &l);
                self.later.pop();
                self.bound.insert(*slot);
                lets.push(*slot);
                self.jump_unless(body, live, lets)
            }
            _ => {
                let cond = self.operand(cond, live);
                self.emit(Instr::JumpIfFalse { cond, target: 0 })
            }
        }
    }

    /// Writes `dst`, then returns it if `tail`.
    fn simple(&mut self, instr: Instr, dst: Reg, tail: bool) {
        self.emit(instr);
        if tail {
            self.emit(Instr::Return { src: dst });
        }
    }

    /// Compiles `e`: its value goes to `dst`; or, in tail position, the
    /// code returns it (or tail-calls what computes it) and never falls
    /// through. `live` is the slots read after `e`.
    fn expr(&mut self, e: &'a Expr, dst: Reg, tail: bool, live: &Slots) {
        // Temporaries used for this expression's operands are free again
        // once it's computed.
        let mark = self.next;
        match e {
            Expr::Local(s) => {
                if tail {
                    self.emit(Instr::Return { src: *s });
                } else if *s != dst {
                    if live.contains(*s) {
                        self.emit(Instr::Move { dst, src: *s });
                    } else {
                        self.emit(Instr::Take { dst, src: *s });
                    }
                }
            }
            Expr::Captured(i) => self.simple(Instr::Captured { dst, i: *i }, dst, tail),
            Expr::Global(g) => self.simple(Instr::Global { dst, g: g.0 }, dst, tail),
            Expr::Erased => self.simple(Instr::Const { dst, k: ERASED }, dst, tail),
            Expr::DoneK => self.simple(Instr::Const { dst, k: DONE_K }, dst, tail),
            Expr::Lit(lit) => {
                let k = match lit {
                    Lit::Nat(n) => self.constant(Value::nat(n.clone())),
                    Lit::Int(n) => self.constant(Value::int(n.clone())),
                    Lit::Text(t) => self.text(t),
                    Lit::Chars(t) => {
                        self.constant(crate::prims::str_chars(&self.program.shapes, t))
                    }
                    Lit::Float(bits) => self.constant(Value::float(f64::from_bits(*bits))),
                };
                self.simple(Instr::Const { dst, k }, dst, tail);
            }
            Expr::Call(g, args) => {
                let es: Vec<&Expr> = args.iter().collect();
                self.later.push(Later::Call(*g));
                let mut regs = self.operands(&es, live, true);
                self.later.pop();
                let g = match self.claim_for_call(*g) {
                    Some((copy, token)) => {
                        regs.push(token | MOVE);
                        copy
                    }
                    None => g.0,
                };
                let args = self.push_ops(regs);
                if tail {
                    self.emit(Instr::TailCall { g, args });
                } else {
                    self.emit(Instr::Call { dst, g, args });
                }
                #[cfg(feature = "apply-sites")]
                if matches!(self.copies, Copies::Made) {
                    crate::apply_sites::note(e, 1);
                }
            }
            // The effect runtime's natives call functions: in tail position
            // the call replaces the frame, as a tail call does.
            Expr::Prim(op @ PrimOp::Effect(_), args) => {
                let args = self.operand_ops(args, live, true);
                if tail {
                    self.emit(Instr::TailPrim { op: *op, args });
                } else {
                    self.emit(Instr::Prim { dst, op: *op, args });
                }
            }
            // A consuming native takes its operands as a call does: each
            // read for the last time is moved in, so an array nothing else
            // holds reaches it with a count of 1 and is changed in place.
            Expr::Prim(op, args) => {
                let es: Vec<&Expr> = args.iter().collect();
                let regs = self.operands(&es, live, op.consumes());
                // A read of an array (`get`, `size`) borrows it, so a
                // variable read for the last time would keep its reference
                // until the frame ends, and a later change of the same array
                // from another variable (a field copied out of a record
                // that is passed on) would copy it (SW-6643).
                let mut release = Vec::new();
                if matches!(op, PrimOp::Array(_)) && !op.consumes() && !tail {
                    for &r in &regs {
                        let dead = r >= self.first_temp || !live.contains(r);
                        if dead && r != dst && !release.contains(&r) {
                            release.push(r);
                        }
                    }
                }
                let args = self.push_ops(regs);
                self.simple(Instr::Prim { dst, op: *op, args }, dst, tail);
                for reg in release {
                    self.emit(Instr::Drop { reg });
                }
            }
            Expr::PartialApp(g, args) => {
                let args = self.operand_ops(args, live, true);
                self.simple(Instr::Pap { dst, g: g.0, args }, dst, tail);
            }
            Expr::Apply(f, args) => {
                let mut es: Vec<&Expr> = vec![f];
                es.extend(args.iter());
                let regs = self.operands(&es, live, true);
                let f = regs[0];
                let args = self.push_ops(regs[1..].iter().copied());
                if tail {
                    self.emit(Instr::TailApply { f, args });
                } else {
                    self.emit(Instr::Apply { dst, f, args });
                }
                #[cfg(feature = "apply-sites")]
                if matches!(self.copies, Copies::Made) {
                    crate::apply_sites::note(e, 0);
                }
            }
            Expr::Closure(l, captures) if captures.is_empty() => {
                self.simple(Instr::StaticClosure { dst, lambda: l.0 }, dst, tail);
            }
            Expr::Closure(l, captures) => {
                let args = self.operand_ops(captures, live, true);
                #[cfg(feature = "apply-sites")]
                if matches!(self.copies, Copies::Made) {
                    crate::apply_sites::note(e, 2);
                }
                self.simple(
                    Instr::Closure {
                        dst,
                        lambda: l.0,
                        args,
                    },
                    dst,
                    tail,
                );
            }
            Expr::Ctor(t, c, fields) => {
                if fields.is_empty() {
                    let k = self.constant(Value::Tag(*c));
                    self.simple(Instr::Const { dst, k }, dst, tail);
                } else {
                    let n = fields.len();
                    self.later.push(Later::Ctor(n));
                    let args = self.operand_ops(fields, live, true);
                    self.later.pop();
                    #[cfg(not(feature = "value-census"))]
                    let _ = t;
                    // The census wants to know which fields are enums.
                    #[cfg(feature = "value-census")]
                    let c = &crate::value_census::tag_with_enum_fields(
                        *c,
                        &self.program.types[t.0 as usize].ctors[*c as usize].enum_fields,
                    );
                    let claimed = self.tokens.iter().rposition(|t| t.size == n);
                    let instr = match claimed.map(|i| self.tokens.remove(i)) {
                        Some(Token { reg: token, .. }) => {
                            assert!(self.token_regs.contains(token), "r{token} isn't a token");
                            Instr::CtorReuse {
                                dst,
                                tag: *c,
                                args,
                                token,
                            }
                        }
                        None => Instr::Ctor { dst, tag: *c, args },
                    };
                    self.simple(instr, dst, tail);
                }
            }
            Expr::Let(slot, value, body) => {
                let mut l = live.clone();
                self.uses(body, &mut l);
                // What the slot holds now is dead: every read after the
                // value is computed reads the value written into it. A
                // `let` nested in the value may share the slot (the IR
                // reuses it there), and with the slot counted live its
                // last read would copy rather than move (SW-5935).
                l.remove(*slot);
                // A slot that nothing reads would hold its value until the
                // frame ends, and an array in it would be copied by a change
                // of it from another variable (SW-9254).
                let read = live.contains(*slot) || self.uses_of(body).contains(*slot);
                match &**value {
                    Expr::Local(s) if !read => {
                        if !l.contains(*s) {
                            self.emit(Instr::Drop { reg: *s });
                        }
                    }
                    Expr::Lit(_) | Expr::Erased | Expr::DoneK if !read => {}
                    Expr::Ctor(_, _, fields) if !read && fields.is_empty() => {}
                    value => {
                        self.later.push(Later::Expr(body));
                        self.expr(value, *slot, false, &l);
                        self.later.pop();
                        if !read {
                            self.emit(Instr::Drop { reg: *slot });
                        }
                    }
                }
                self.bound.insert(*slot);
                self.expr(body, dst, tail, live);
                self.bound.remove(*slot);
            }
            Expr::If(cond, then, otherwise) => {
                let mut inside = self.uses_of(then);
                self.uses(otherwise, &mut inside);
                let mut l = live.clone();
                l.add(&inside);
                self.later.push(Later::Either(then, otherwise));
                let mut lets = Vec::new();
                let jump = self.jump_unless(cond, &l, &mut lets);
                self.later.pop();
                self.uses(cond, &mut inside);
                // The branches drop what the test read, as they do for a
                // variable of the scope outside.
                for s in &lets {
                    inside.insert(*s);
                }
                self.branch(then, &inside, live, &[], dst, tail);
                let end = (!tail).then(|| self.emit(Instr::Jump { target: 0 }));
                let here = self.here();
                self.patch(jump, here);
                self.branch(otherwise, &inside, live, &[], dst, tail);
                for s in &lets {
                    self.bound.remove(*s);
                }
                if let Some(end) = end {
                    let here = self.here();
                    self.patch(end, here);
                }
            }
            Expr::Match(scrutinee, kind, arms) => {
                let mut inside = Slots::default();
                for arm in arms {
                    self.uses(&arm.body, &mut inside);
                }
                let mut l = live.clone();
                l.add(&inside);
                self.later.push(Later::Expr(e));
                let src = self.operand(scrutinee, &l);
                self.later.pop();
                self.uses(scrutinee, &mut inside);
                let mut ends = Vec::new();
                match kind {
                    MatchKind::Data(t) => {
                        let ty = &self.program.types[t.0 as usize];
                        let single = ty.ctors.len() == 1;
                        let switch = (!single).then(|| {
                            let table = u32::try_from(self.code.tables.len()).expect("fits");
                            self.code
                                .tables
                                .push(vec![0; arms.len()].into_boxed_slice());
                            self.emit(Instr::Switch { src, table });
                            table
                        });
                        for arm in arms {
                            if let Some(table) = switch {
                                let here = self.here();
                                self.code.tables[table as usize][arm.ctor as usize] = here;
                            }
                            let arity = self.program.types[t.0 as usize].ctors[arm.ctor as usize]
                                .fields
                                .len();
                            let arm_uses = self.uses_of(&arm.body);
                            let dead = src >= self.first_temp
                                || (!arm_uses.contains(src) && !live.contains(src));
                            let tokens = self.tokens.clone();
                            let known = self.known.len();
                            if dead && arity > 0 {
                                let token = if self.wanted(&arm.body, arity) > 0 {
                                    let token = self.temp();
                                    self.tokens.push(Token {
                                        size: arity,
                                        reg: token,
                                        passed: false,
                                        beyond: self.later.len(),
                                    });
                                    self.token_regs.insert(token);
                                    token
                                } else {
                                    NO_REG
                                };
                                let unused = (0..arity as u32)
                                    .filter(|i| arm.fields.iter().all(|(f, _)| f != i))
                                    .collect::<Vec<_>>();
                                let fields = self.push_ops(
                                    arm.fields
                                        .iter()
                                        .flat_map(|(i, s)| [*i, *s])
                                        .chain(unused.into_iter().flat_map(|i| [i, NO_REG])),
                                );
                                self.emit(Instr::Unpack { src, fields, token });
                            } else {
                                for (i, slot) in &arm.fields {
                                    self.emit(Instr::Field {
                                        dst: *slot,
                                        src,
                                        i: *i,
                                    });
                                }
                                if dead {
                                    self.emit(Instr::Drop { reg: src });
                                } else if arity > 0 && src < self.first_temp {
                                    self.known.push((src, arity));
                                }
                            }
                            let fields: Vec<Slot> = arm.fields.iter().map(|(_, s)| *s).collect();
                            // A scrutinee taken apart is gone: nothing drops it again.
                            let gone = dead && self.bound.contains(src);
                            if gone {
                                self.bound.remove(src);
                            }
                            self.branch(&arm.body, &inside, live, &fields, dst, tail);
                            if gone {
                                self.bound.insert(src);
                            }
                            if !tail {
                                ends.push(self.emit(Instr::Jump { target: 0 }));
                            }
                            self.tokens = tokens;
                            self.known.truncate(known);
                        }
                    }
                    MatchKind::Nat => {
                        let case = self.emit(Instr::NatCase { src, zero: 0 });
                        let fields: Vec<Slot> = arms[1].fields.iter().map(|(_, s)| *s).collect();
                        if let Some(slot) = fields.first() {
                            self.emit(Instr::NatPred { dst: *slot, src });
                        }
                        self.arm(&arms[1].body, &inside, live, &fields, dst, tail, &mut ends);
                        let here = self.here();
                        self.patch(case, here);
                        self.arm(&arms[0].body, &inside, live, &[], dst, tail, &mut ends);
                    }
                    MatchKind::Int => {
                        let case = self.emit(Instr::IntCase { src, neg: 0 });
                        let fields: Vec<Slot> = arms[0].fields.iter().map(|(_, s)| *s).collect();
                        if let Some(slot) = fields.first() {
                            self.emit(Instr::IntOfNat { dst: *slot, src });
                        }
                        self.arm(&arms[0].body, &inside, live, &fields, dst, tail, &mut ends);
                        let here = self.here();
                        self.patch(case, here);
                        let fields: Vec<Slot> = arms[1].fields.iter().map(|(_, s)| *s).collect();
                        if let Some(slot) = fields.first() {
                            self.emit(Instr::IntNegSucc { dst: *slot, src });
                        }
                        self.arm(&arms[1].body, &inside, live, &fields, dst, tail, &mut ends);
                    }
                    MatchKind::Text => {
                        let fields: Vec<Slot> = arms[0].fields.iter().map(|(_, s)| *s).collect();
                        if let Some(slot) = fields.first() {
                            self.emit(Instr::TextChars { dst: *slot, src });
                        }
                        self.arm(&arms[0].body, &inside, live, &fields, dst, tail, &mut ends);
                    }
                }
                let here = self.here();
                for end in ends {
                    self.patch(end, here);
                }
            }
            Expr::NumSwitch(scrutinee, arms, default) => {
                let mut inside = Slots::default();
                for (_, body) in arms {
                    self.uses(body, &mut inside);
                }
                self.uses(default, &mut inside);
                let mut l = live.clone();
                l.add(&inside);
                self.later.push(Later::Expr(e));
                let src = self.operand(scrutinee, &l);
                self.later.pop();
                self.uses(scrutinee, &mut inside);
                let table = u32::try_from(self.code.num_tables.len()).expect("fits");
                self.code.num_tables.push(NumTable {
                    small: Vec::new(),
                    big: Vec::new(),
                    default: 0,
                });
                self.emit(Instr::NumSwitch { src, table });
                let mut ends = Vec::new();
                for (n, body) in arms {
                    let here = self.here();
                    let t = &mut self.code.num_tables[table as usize];
                    match u64::try_from(n) {
                        Ok(small) => t.small.push((small, here)),
                        Err(_) => t.big.push((n.clone(), here)),
                    }
                    self.arm(body, &inside, live, &[], dst, tail, &mut ends);
                }
                let here = self.here();
                self.code.num_tables[table as usize].default = here;
                self.arm(default, &inside, live, &[], dst, tail, &mut ends);
                let here = self.here();
                for end in ends {
                    self.patch(end, here);
                }
            }
            Expr::Unreachable => {
                self.emit(Instr::Unreachable);
            }
        }
        self.next = mark;
    }

    /// One arm of a branch: unless it's in tail position, it jumps to the
    /// end afterwards (patched later).
    #[allow(clippy::too_many_arguments)]
    fn arm(
        &mut self,
        body: &'a Expr,
        inside: &Slots,
        live: &Slots,
        fields: &[Slot],
        dst: Reg,
        tail: bool,
        ends: &mut Vec<usize>,
    ) {
        self.branch(body, inside, live, fields, dst, tail);
        if !tail {
            ends.push(self.emit(Instr::Jump { target: 0 }));
        }
    }

    /// A branch's body, with the slots `fields` bound for it. First the
    /// variables that the branching construct reads (`inside`) but this
    /// branch and what follows (`live`) don't are dropped, or kept as reuse
    /// tokens if they're constructors of a size the branch builds.
    fn branch(
        &mut self,
        body: &'a Expr,
        inside: &Slots,
        live: &Slots,
        fields: &[Slot],
        dst: Reg,
        tail: bool,
    ) {
        let needed = {
            let mut n = self.uses_of(body);
            n.add(live);
            n
        };
        let tokens = self.tokens.clone();
        let dead: Vec<Slot> = inside
            .iter()
            .filter(|s| self.bound.contains(*s) && !needed.contains(*s))
            .collect();
        for s in dead {
            let size = self
                .known
                .iter()
                .rev()
                .find(|(k, _)| *k == s)
                .map(|(_, n)| *n);
            match size {
                Some(n)
                    if self
                        .tokens
                        .iter()
                        .filter(|t| t.size == n && !t.passed)
                        .count()
                        < self.wanted(body, n) =>
                {
                    let token = self.temp();
                    self.emit(Instr::DropReuse {
                        src: s,
                        token,
                        size: u32::try_from(n).expect("fits"),
                    });
                    self.tokens.push(Token {
                        size: n,
                        reg: token,
                        passed: false,
                        beyond: self.later.len(),
                    });
                    self.token_regs.insert(token);
                }
                _ => {
                    self.emit(Instr::Drop { reg: s });
                }
            }
        }
        for s in fields {
            self.bound.insert(*s);
        }
        self.expr(body, dst, tail, live);
        for s in fields {
            self.bound.remove(*s);
        }
        self.tokens = tokens;
    }

    /// The copy of global `g` taking a token of size `n`, if there is one.
    fn copy_of(&self, g: GlobalId, n: usize) -> Option<u32> {
        match self.copies {
            Copies::Made => match &self.program.globals[g.0 as usize].reuse {
                Reuse::Copies(copies) => copies
                    .iter()
                    .find(|(size, _)| *size as usize == n)
                    .map(|(_, copy)| copy.0),
                _ => None,
            },
            Copies::Planning(wants) => wants(g, n).then_some(g.0),
        }
    }

    /// Whether a call of `g` could be given a token of size `n` that this
    /// body made.
    fn takes(&self, g: GlobalId, n: usize) -> bool {
        Some(g) != self.own && self.copy_of(g, n).is_some()
    }

    /// How many constructors of `n` fields `e` builds, or how many reuse
    /// tokens of that size it could use, counting the calls that could be
    /// given one.
    fn wanted(&self, e: &Expr, n: usize) -> usize {
        builds(e, n, &|g| self.takes(g, n))
    }

    /// Whether what is evaluated later ([`Later`]) can fill as many tokens
    /// without the one at `i` as with it: it may be given to a call now. A
    /// later branch counts as the arm that can use fewest: a cell kept for a
    /// call that seldom runs is wasted every other time.
    fn spare(&mut self, i: usize) -> bool {
        let n = self.tokens[i].size;
        let mut memo = std::mem::take(&mut self.sure);
        let mut sure = |e: &Expr| {
            *memo
                .entry((e as *const Expr, n))
                .or_insert_with(|| surely(e, n, &|g| self.takes(g, n)))
        };
        let uses: Vec<usize> = (self.later.iter())
            .map(|l| match l {
                Later::Expr(e) => sure(e).unwrap_or(0),
                Later::Either(a, b) => (sure(a).into_iter().chain(sure(b))).min().unwrap_or(0),
                Later::Ctor(m) => usize::from(*m == n),
                Later::Call(g) => usize::from(self.takes(*g, n)),
            })
            .collect();
        self.sure = memo;
        // What is evaluated last is reached by the fewest tokens, and any
        // that reaches it reaches the rest, so it takes its tokens first.
        let filled = |without: Option<usize>| {
            uses.iter().enumerate().fold(0, |filled, (at, uses)| {
                let held = (self.tokens.iter().enumerate())
                    .filter(|(j, t)| t.size == n && t.beyond <= at && Some(*j) != without)
                    .count();
                filled + (*uses).min(held - filled)
            })
        };
        filled(Some(i)) == filled(None)
    }

    /// A token for a call of `g`, to its copy taking one: the innermost
    /// token of a size it has a copy for that is [spare](Self::spare). The
    /// copy, and the token's register.
    ///
    /// A loop that carries a record as its fields builds the record once,
    /// where it ends, so its own next turn is only passed the token the loop
    /// was entered with: a cell a turn takes apart, of a list it walks say,
    /// would be carried to the next turn only to be freed there.
    fn claim_for_call(&mut self, g: GlobalId) -> Option<(u32, Reg)> {
        for i in (0..self.tokens.len()).rev() {
            let n = self.tokens[i].size;
            if self.own == Some(g) && !self.tokens[i].passed {
                continue;
            }
            let Some(copy) = self.copy_of(g, n) else {
                continue;
            };
            if !self.spare(i) {
                continue;
            }
            let token = self.tokens.remove(i);
            assert!(
                self.token_regs.contains(token.reg),
                "r{} isn't a token",
                token.reg
            );
            if let Copies::Planning(_) = self.copies {
                self.planned.push((g, n));
            }
            return Some((copy, token.reg));
        }
        None
    }

    fn patch(&mut self, at: usize, target: u32) {
        match &mut self.code.instrs[at] {
            Instr::JumpIfFalse { target: t, .. }
            | Instr::Test { target: t, .. }
            | Instr::Jump { target: t } => *t = target,
            Instr::NatCase { zero, .. } => *zero = target,
            Instr::IntCase { neg, .. } => *neg = target,
            other => unreachable!("patching {other:?}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{Body, Global, GlobalKind, MainRow, Reuse, Shapes, TypeId};
    use stitchwort_core::DefId;

    fn constant(expr: Expr) -> Global {
        Global {
            name: "c".into(),
            def: DefId(0),
            kind: GlobalKind::Constant {
                body: Body { frame: 0, expr },
            },
            reuse: Reuse::None,
        }
    }

    fn program(globals: Vec<Global>) -> Program {
        let zero = 0;
        Program {
            globals,
            lambdas: Vec::new(),
            types: Vec::new(),
            entry: Body {
                frame: 0,
                expr: Expr::Unreachable,
            },
            main_row: MainRow::IO,
            shapes: Shapes {
                false_: zero,
                true_: zero,
                none: zero,
                some: zero,
                nil: zero,
                cons: zero,
                pair: zero,
                char_: zero,
                unit: zero,
                done: zero,
                call: zero,
                bind_node: zero,
                row_empty: zero,
                left: zero,
                right: zero,
                recur: zero,
                sig_map: zero,
                print: zero,
                read_line: zero,
                read_all: zero,
                console: zero,
                keys_mode: zero,
                read_bytes: zero,
                write: zero,
                random_seed: zero,
                args: zero,
                print_error: zero,
                host: zero,
                wire_absent: zero,
                wire_number: zero,
                wire_words: zero,
                wire_items: zero,
                wire_bytes: zero,
                bytes_buffered: zero,
                console_record: zero,
                stop: zero,
            },
        }
    }

    /// A chain `c0 := [erased]`, `c(i) := [erased, ..c(i-1)]` is data for
    /// its first `DATA_CHAIN_DEPTH` constants and counted beyond; a cycle
    /// is never data (SW-7447).
    #[test]
    fn a_chain_of_data_constants_is_data_only_to_a_bounded_depth() {
        let len = DATA_CHAIN_DEPTH as usize + 36;
        let mut globals = vec![constant(Expr::Ctor(TypeId(0), 0, vec![Expr::Erased]))];
        for i in 1..len {
            globals.push(constant(Expr::Ctor(
                TypeId(0),
                0,
                vec![Expr::Erased, Expr::Global(GlobalId(i as u32 - 1))],
            )));
        }
        // Two constants that refer to each other.
        globals.push(constant(Expr::Ctor(
            TypeId(0),
            0,
            vec![Expr::Global(GlobalId(len as u32 + 1))],
        )));
        globals.push(constant(Expr::Ctor(
            TypeId(0),
            0,
            vec![Expr::Global(GlobalId(len as u32))],
        )));
        let data = data_constants(&program(globals));
        let bound = DATA_CHAIN_DEPTH as usize;
        assert!(data[..bound].iter().all(|d| *d), "the first are data");
        assert!(data[bound..len].iter().all(|d| !*d), "the deepest count");
        assert!(!data[len] && !data[len + 1], "a cycle is not data");
    }

    /// `if (let m = n + 7; n == m) then n else n + 8`, a test under a `let`,
    /// jumps on the test without making a `Bool`, and both branches drop
    /// `m`, whose slot one of them uses again (SW-7627).
    #[test]
    fn a_test_under_a_let_makes_no_bool() {
        use Expr::Local;
        use stitchwort_core::native::Native;
        let nat = |op, a, b| Expr::Prim(PrimOp::Nat(op), vec![a, b]);
        let lit = |n: u32| Expr::Lit(Lit::Nat(n.into()));
        let add = |n| Box::new(nat(Native::Add, Local(0), lit(n)));
        let test = nat(Native::EqNat, Local(0), Local(1));
        let body = Expr::If(
            Box::new(Expr::Let(1, add(7), Box::new(test))),
            Box::new(Local(0)),
            Box::new(Expr::Let(1, add(8), Box::new(Local(1)))),
        );
        let program = program(vec![]);
        let mut pool = Pool::default();
        let mut c = Compiler::new(&program, &mut pool, Copies::Made, 1, 2);
        c.compile(&body, None);
        let count = |f: fn(&Instr) -> bool| c.code.instrs.iter().filter(|i| f(i)).count();
        assert_eq!(count(|i| matches!(i, Instr::Test { .. })), 1);
        assert_eq!(count(|i| matches!(i, Instr::JumpIfFalse { .. })), 0);
        assert_eq!(count(|i| matches!(i, Instr::Drop { reg: 1 })), 2);
    }

    /// `let a = x; let b = y + 1; let c = x; y`, none of the three read: `x`
    /// is let go of where it was last named, and the sum once it is made.
    #[test]
    fn a_let_that_nothing_reads_holds_nothing() {
        use Expr::Local;
        use stitchwort_core::native::Native;
        let one = Expr::Lit(Lit::Nat(1u32.into()));
        let sum = Expr::Prim(PrimOp::Nat(Native::Add), vec![Local(1), one]);
        let bind = |slot, value, body| Expr::Let(slot, Box::new(value), Box::new(body));
        let body = bind(2, Local(0), bind(3, sum, bind(4, Local(0), Local(1))));
        let program = program(vec![]);
        let mut pool = Pool::default();
        let mut c = Compiler::new(&program, &mut pool, Copies::Made, 2, 5);
        c.compile(&body, None);
        let shown: Vec<String> = (c.code.instrs.iter())
            .filter(|i| !matches!(i, Instr::Const { .. }))
            .map(|i| format!("{i:?}"))
            .collect();
        let expected = [
            "Prim { dst: 3",
            "Drop { reg: 3 }",
            "Drop { reg: 0 }",
            "Return { src: 1 }",
        ];
        assert_eq!(shown.len(), expected.len(), "{shown:?}");
        assert!(
            (shown.iter().zip(expected)).all(|(is, starts)| is.starts_with(starts)),
            "{shown:?}"
        );
    }

    /// A loop over a list that carries a pair as its fields and builds it
    /// where the list ends: `go(xs, a, b)`. The cell of the list a turn
    /// takes apart has the pair's size, but isn't passed to the next turn,
    /// as it is if the loop isn't known to be one of
    /// [`crate::loop_records`]. The token the loop is entered with is.
    #[test]
    fn a_loop_carrying_fields_keeps_no_cell_of_its_turns() {
        use crate::ir::{Arm, CtorInfo, TypeInfo};
        use Expr::Local;
        let info = |name: &str, ctors: &[usize]| TypeInfo {
            data: stitchwort_core::DataId(0),
            name: name.into(),
            record: ctors.len() == 1,
            ctors: (ctors.iter())
                .map(|n| CtorInfo {
                    name: "c".into(),
                    fields: vec!["f".into(); *n],
                    #[cfg(feature = "value-census")]
                    enum_fields: vec![false; *n],
                })
                .collect(),
        };
        let go = GlobalId(0);
        let arm = |ctor, fields, body| Arm { ctor, fields, body };
        let body = Body {
            frame: 5,
            expr: Expr::Match(
                Box::new(Local(0)),
                MatchKind::Data(TypeId(0)),
                vec![
                    arm(
                        0,
                        vec![],
                        Expr::Ctor(TypeId(1), 0, vec![Local(1), Local(2)]),
                    ),
                    arm(
                        1,
                        vec![(0, 3), (1, 4)],
                        Expr::Call(go, vec![Local(4), Local(3), Local(1)]),
                    ),
                ],
            ),
        };
        let mut program = program(vec![constant(Expr::Erased)]);
        program.types = vec![info("List", &[0, 2]), info("Pair", &[2])];
        let given =
            |token, own| plan(&program, 3, &body, token, own, &|g, n| g == go && n == 2).given;
        assert_eq!(given(None, None), [(go, 2)]);
        assert_eq!(given(None, Some(go)), []);
        assert_eq!(given(Some(2), Some(go)), [(go, 2)]);
    }
}
