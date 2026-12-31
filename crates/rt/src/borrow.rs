//! Borrowed parameters (docs/proposals/borrow-inference.md, "Stage B1 as
//! built"): the compiler works out which parameters a function only reads,
//! and the caller lends those instead of handing over a reference, so a
//! read-only walk over a structure the program keeps (a `Map` lookup)
//! counts nothing.
//!
//! **The inference** reads the compiled bytecode ([`Code`]), which already
//! holds the decisions the note's rule O5 has to respect (an
//! [`Instr::Unpack`] with a token, or an [`Instr::DropReuse`], is a cell
//! that will be reused, so its owner must keep it) and each operand's last
//! use ([`MOVE`]). Bodies are forward-only (loops are tail calls), so one
//! pass in order, joining at jump targets, is a complete dataflow. Every
//! runtime parameter of a global function starts borrowed, and is made
//! owned when:
//!
//! - fed: a direct call hands it an owned value at its last use, which
//!   the caller would otherwise drop after the call: the callee might have
//!   freed it, or reused it, as it went. A value known to have another
//!   reference (a copy, or a field read from a value that stays live:
//!   [`St::Shared`]) doesn't count, unless the same call gives that away too
//!   (`f x x`, `f x.cells x`: [`given_beside`]): the callee may then be left
//!   with the only references, and an array in the value would be copied to be
//!   changed because the caller held it until the call returned. The note's O1 (stored in a constructor,
//!   closure, partial application, function-value call, effect native or
//!   consuming native), O2 (returned) and O3 (passed to an owned parameter)
//!   are not rules by themselves: they only name the reason when the
//!   parameter is fed. A parameter that escapes but that every caller lends
//!   (a value it keeps, or one itself lent) is incremented where it
//!   escapes, which costs what the increment at the call would have.
//!   (So `Map`'s `get` borrows the node's value through its lifted match,
//!   which stores it in `Some` on one arm, and a lookup increments the value
//!   once, not at every level.)
//! - O4 an owned value is tail-passed to a borrowed parameter of a function
//!   in the same strongly connected group (the caller would have to drop it
//!   after the call, ending the tail call): the callee's parameter is owned;
//! - O5 reused: the cell is unpacked with a token, or dropped as one;
//! - O7 the function is used as a value anywhere (function values are
//!   called with owned arguments);
//! - O8 an owned value is tail-passed to a borrowed parameter of a function
//!   in another group;
//! - merge: at a jump target, a register is lent on one path and owned on
//!   another (each register's state at each instruction must be known, for
//!   native code and the machine to agree on who drops it);
//! - fresh: a direct call passes a value the caller has just made (a
//!   call's, constructor's or native operation's result, at its last use):
//!   such a value is likely the only reference, so the callee, owning it,
//!   frees it as it goes (`Unpack`'s unique path, into native code's cell
//!   cache), where borrowed it would be dropped whole after the call, by
//!   the runtime. (SW-2565: binary-trees' `check (make depth)` ran 83%
//!   more instructions without this rule.)
//!
//! Fed, O4, O7, O8 and fresh are about callers: one of them makes the
//! parameter owned for all. Where that costs the others much, the function has
//! a second body that lends ([`crate::lend`]), and each call names the one that
//! suits it: the copy, unless it hands over a value the copy borrows
//! ([`Inference::refused`]).
//!
//! The note's O6 is not a rule (SW-2530's measurements): a field of a lent
//! value that goes where values are kept (a constructor, an owned
//! parameter, a result) is incremented there, once, and its parent stays
//! borrowed. Groups are solved callees first, each to a fixpoint; since
//! flags only move towards owned, an outer loop repeats until the O4 and O8
//! marks on earlier groups settle. Flipping a parameter to owned is always
//! sound, so every doubt resolves that way: a reuse copy's token, a loop
//! with hole operations, and a body bigger than [`MAX_REGS`] or
//! [`MAX_INSTRS`] are owned throughout.
//!
//! **The rewrite** ([`rewrite`]). A *lent* register holds a value without
//! owning a reference to it: a borrowed parameter, or a field read from a
//! lent register. Each body's bytecode is rewritten so that every lent
//! value's life is explicit:
//!
//! - a field of a lent value is read with [`Instr::Peek`] (no count), and a
//!   lent `Unpack` becomes `Peek`s;
//! - a lent value copied or moved to another register is [`Instr::Lend`];
//! - a lent value moved where values are kept is first [`Instr::Own`]ed (an
//!   increment), as is one returned;
//! - a lent register that dies, is overwritten or is still held when the
//!   frame ends is [`Instr::Forget`]ten first;
//! - a call passes any operand at a borrowed position without a count. An
//!   owned value the caller moves there is passed without its `MOVE` and
//!   dropped after the call ([`Instr::Drop`]), and so is one passed both
//!   to a borrowed and an owned position of the same call.
//!
//! Native code then executes exactly that (no increment or decrement for a
//! lent value anywhere), and the machine, which stays free of `unsafe`,
//! keeps a real copy of each lent value that it leaves out of the
//! allocation trace, and checks at each `Forget` that its copy is not the
//! last reference (D3442). Every tail call stays a tail call (D3443).
//!
//! **The check** ([`check`]) runs over every rewritten body and holds the
//! discipline above; it is what makes the rewrite's mistakes a panic at
//! compile time rather than a use after free in native code.

use stitchwort_core::collections::{HashMap, HashSet};

use crate::code::{Code, Image, Instr, MOVE, NO_REG, Ops, Reg};
use crate::ir::{GlobalKind, HoleOp, PrimOp, Program, Reuse};

/// The most registers a body that borrows may have. Native code keeps a
/// bigger body's registers in a register file on the heap, whose error
/// exits drop every register in it (n1.rs, "Large bodies"); a body with
/// borrowed parameters is compiled with variables whatever its size, so
/// this only keeps such bodies small for Cranelift.
pub const MAX_REGS: u32 = 128;
/// The most instructions a body that borrows may have (as [`MAX_REGS`]).
pub const MAX_INSTRS: usize = 512;

/// Why a parameter is owned.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    Stored,
    Returned,
    PassedOwned,
    TailOwned,
    Reused,
    ValueUse,
    TailAcross,
    Merge,
    Fresh,
    Fed,
    /// Never borrowed: a reuse copy's token, a loop with hole operations,
    /// a body that isn't forward-only or is too big.
    Fixed,
}

impl Reason {
    pub const ALL: [Reason; 11] = [
        Reason::Stored,
        Reason::Returned,
        Reason::PassedOwned,
        Reason::TailOwned,
        Reason::Reused,
        Reason::ValueUse,
        Reason::TailAcross,
        Reason::Merge,
        Reason::Fresh,
        Reason::Fed,
        Reason::Fixed,
    ];

    /// The note's rule name.
    pub fn name(self) -> &'static str {
        match self {
            Reason::Stored => "O1 stored",
            Reason::Returned => "O2 returned",
            Reason::PassedOwned => "O3 passed to an owned parameter",
            Reason::TailOwned => "O4 owned tail argument, same group",
            Reason::Reused => "O5 reused",
            Reason::ValueUse => "O7 used as a value",
            Reason::TailAcross => "O8 owned tail argument, other group",
            Reason::Merge => "lent and owned meet at a jump target",
            Reason::Fresh => "given a value its caller just made",
            Reason::Fed => "given an owned value at its last use",
            Reason::Fixed => "fixed owned (token, hole loop, size)",
        }
    }
}

/// Which parameters of a function are never borrowed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fixed {
    No,
    /// A reuse copy: the last parameter is its token.
    Last,
    /// None is borrowed.
    All,
}

/// A function the inference looks at.
#[derive(Clone)]
pub struct Func<'a> {
    pub code: &'a Code,
    pub fixed: Fixed,
    /// Named by a `Global` or `Pap` instruction anywhere: used as a value.
    pub value_used: bool,
    /// Per constant-pool entry, whether it holds no reference (a number, a
    /// tag): a register loaded from it needs no drop, so tail-passing it
    /// is free to a borrowed parameter.
    pub plain_consts: &'a [bool],
}

/// What was inferred, by global index.
pub struct Inference {
    /// Per function, per parameter: borrowed. Empty for a non-function.
    pub borrowed: Vec<Vec<bool>>,
    /// Per function, per parameter: why it is owned, if it is.
    pub reason: Vec<Vec<Option<Reason>>>,
    /// The strongly connected group of each function.
    pub group: Vec<u32>,
    /// The calls of a function with a lending copy that hand it a value
    /// where the copy borrows, and so call the original.
    pub refused: HashSet<Site>,
}

/// A function's lending copy, for [`infer`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lender {
    /// Its global index.
    pub copy: u32,
    /// The parameters it is there to borrow, in increasing order. A call that
    /// hands over a value at one of them calls the original.
    pub lends: Vec<u32>,
}

/// A call: its body (a function's global index, or the number of globals
/// plus its place among the bodies that take no part) and its pc.
pub type Site = (u32, u32);

/// What a register holds at a point in a body.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum St {
    /// Nothing (never written, or moved out or dropped).
    Empty,
    /// An owned value that holds no reference (loaded from a plain
    /// constant): dropping it, or not, makes no difference.
    Plain,
    Own,
    /// Owned and made here (the result of a call, a constructor, a native
    /// operation): likely the only reference.
    Fresh,
    /// Owned, with another reference known to be held: a field read from
    /// a value that stays live, or a copy.
    Shared,
    /// Shared, and known to be the value that register `of` had, or a part of
    /// it: as long as another register `of` the same lives, so does this.
    Part {
        of: Reg,
    },
    /// Lent: borrowed parameter `root` itself (`direct`), or a value read
    /// from it.
    Lent {
        root: u32,
        direct: bool,
    },
}

enum Mark {
    /// A parameter of the function scanned must be owned.
    Own(usize, Reason),
    /// Parameter `.1` of function `.0` must be owned.
    Callee(usize, usize, Reason),
    /// A parameter of the function scanned escapes (O1-O3): the reason
    /// given if it is fed.
    Escapes(usize, Reason),
    /// A direct call hands parameter `.1` of function `.0` an owned value
    /// at its last use, which the caller drops after the call if the
    /// parameter is borrowed.
    Fed(usize, usize),
    /// The call at this pc can't call the lending copy.
    Refuse(u32),
}

/// The inference's state: per function, per parameter.
struct Params {
    borrowed: Vec<Vec<bool>>,
    reason: Vec<Vec<Option<Reason>>>,
    escapes: Vec<Vec<Option<Reason>>>,
}

impl Params {
    /// Applies a mark from scanning function `g` (`usize::MAX` for a body
    /// that takes no part): the function whose parameter became owned, if
    /// one did.
    fn mark(&mut self, g: usize, m: Mark) -> Option<usize> {
        let (t, p, why) = match m {
            Mark::Own(p, why) => (g, p, why),
            Mark::Callee(t, p, why) => (t, p, why),
            Mark::Escapes(p, why) => {
                self.escapes[g][p].get_or_insert(why);
                return None;
            }
            Mark::Fed(t, p) => {
                let why = self.escapes[t].get(p).copied().flatten();
                (t, p, why.unwrap_or(Reason::Fed))
            }
            Mark::Refuse(_) => unreachable!("not about a parameter"),
        };
        if self.borrowed[t].get(p) != Some(&true) {
            return None;
        }
        self.borrowed[t][p] = false;
        self.reason[t][p] = Some(why);
        Some(t)
    }
}

fn has_holes(code: &Code) -> bool {
    code.instrs.iter().any(|i| {
        matches!(
            i,
            Instr::Prim {
                op: PrimOp::Hole(HoleOp::New | HoleOp::Fill | HoleOp::Take),
                ..
            }
        )
    })
}

fn ops(code: &Code, o: Ops) -> &[Reg] {
    &code.ops[o.start as usize..(o.start + o.len) as usize]
}

/// The jump targets of an instruction, and whether control also falls
/// through to the next one.
pub(crate) fn successors(code: &Code, instr: &Instr, out: &mut Vec<u32>) -> bool {
    match instr {
        Instr::Return { .. }
        | Instr::TailCall { .. }
        | Instr::TailApply { .. }
        | Instr::TailPrim { .. }
        | Instr::Unreachable => false,
        Instr::Jump { target } => {
            out.push(*target);
            false
        }
        Instr::JumpIfFalse { target, .. } | Instr::Test { target, .. } => {
            out.push(*target);
            true
        }
        Instr::NatCase { zero, .. } => {
            out.push(*zero);
            true
        }
        Instr::IntCase { neg, .. } => {
            out.push(*neg);
            true
        }
        Instr::Switch { table, .. } => {
            out.extend(code.tables[*table as usize].iter().copied());
            false
        }
        Instr::NumSwitch { table, .. } => {
            let t = &code.num_tables[*table as usize];
            out.extend(t.small.iter().map(|(_, p)| *p));
            out.extend(t.big.iter().map(|(_, p)| *p));
            out.push(t.default);
            false
        }
        _ => true,
    }
}

/// Holding an owned value that holds a reference (or may).
fn owned(s: St) -> bool {
    matches!(s, St::Own | St::Fresh | St::Shared | St::Part { .. })
}

/// The register that the value in `reg` is known as ([`St::Part`]).
fn whole_of(s: &[St], reg: Reg) -> Reg {
    match s[reg as usize] {
        St::Part { of } => of,
        _ => reg,
    }
}

/// Two paths' states of a register meeting at a jump target. `Err` if one
/// is lent and the other holds an owned value: the roots it was lent from.
fn join(a: St, b: St) -> Result<St, [Option<u32>; 2]> {
    match (a, b) {
        _ if a == b => Ok(a),
        (St::Empty, x) | (x, St::Empty) => Ok(x),
        (St::Plain, x) | (x, St::Plain) if owned(x) => Ok(x),
        (St::Shared | St::Part { .. }, St::Shared | St::Part { .. }) => Ok(St::Shared),
        (x, y) if owned(x) && owned(y) => Ok(St::Own),
        (
            St::Lent {
                root: r1,
                direct: d1,
            },
            St::Lent {
                root: r2,
                direct: d2,
            },
        ) if r1 == r2 => Ok(St::Lent {
            root: r1,
            direct: d1 || d2,
        }),
        _ => {
            let root = |s: St| match s {
                St::Lent { root, .. } => Some(root),
                _ => None,
            };
            Err([root(a), root(b)])
        }
    }
}

/// What instruction `instr` does to the registers' states (the bytecode
/// before or after [`rewrite`]).
fn transfer(code: &Code, instr: &Instr, s: &mut [St], plain: &[bool]) {
    let moved = |s: &mut [St], o: Ops| {
        for r in ops(code, o) {
            if r & MOVE != 0 {
                s[(r & !MOVE) as usize] = St::Empty;
            }
        }
    };
    let lent_from = |s: St| match s {
        St::Lent { root, .. } => St::Lent {
            root,
            direct: false,
        },
        _ => St::Own,
    };
    match *instr {
        Instr::Move { dst, src } => {
            // Two references now.
            if owned(s[src as usize]) {
                let of = whole_of(s, src);
                s[src as usize] = St::Part { of };
            }
            s[dst as usize] = s[src as usize];
        }
        Instr::Take { dst, src } => {
            let v = s[src as usize];
            s[src as usize] = St::Empty;
            if matches!(v, St::Own | St::Fresh) {
                for part in s.iter_mut().filter(|part| **part == St::Part { of: src }) {
                    *part = St::Part { of: dst };
                }
            }
            s[dst as usize] = v;
        }
        Instr::Drop { reg } | Instr::Forget { reg } => s[reg as usize] = St::Empty,
        Instr::Own { reg } => s[reg as usize] = St::Own,
        Instr::Const { dst, k } => {
            s[dst as usize] = if plain.get(k as usize) == Some(&true) {
                St::Plain
            } else {
                St::Own
            };
        }
        Instr::Captured { dst, .. }
        | Instr::Global { dst, .. }
        | Instr::StaticClosure { dst, .. }
        | Instr::NatPred { dst, .. }
        | Instr::IntOfNat { dst, .. }
        | Instr::IntNegSucc { dst, .. }
        | Instr::TextChars { dst, .. } => s[dst as usize] = St::Own,
        Instr::Call { dst, args, .. }
        | Instr::Prim { dst, args, .. }
        | Instr::Pap { dst, args, .. }
        | Instr::Closure { dst, args, .. }
        | Instr::Ctor { dst, args, .. } => {
            moved(s, args);
            s[dst as usize] = St::Fresh;
        }
        Instr::CtorReuse {
            dst, args, token, ..
        } => {
            moved(s, args);
            s[token as usize] = St::Empty;
            s[dst as usize] = St::Fresh;
        }
        Instr::Apply { dst, f, args } => {
            if f & MOVE != 0 {
                s[(f & !MOVE) as usize] = St::Empty;
            }
            moved(s, args);
            s[dst as usize] = St::Fresh;
        }
        Instr::TailCall { .. } | Instr::TailApply { .. } | Instr::TailPrim { .. } => {}
        Instr::Field { dst, src, .. } | Instr::Peek { dst, src, .. } => {
            s[dst as usize] = match s[src as usize] {
                St::Lent { root, .. } => St::Lent {
                    root,
                    direct: false,
                },
                // The value it was read from still holds it.
                _ => St::Part {
                    of: whole_of(s, src),
                },
            };
        }
        Instr::Lend { dst, src } => s[dst as usize] = s[src as usize],
        Instr::Unpack { src, fields, token } => {
            let from = s[src as usize];
            s[src as usize] = St::Empty;
            // A shared cell is left whole and its fields copied: shared too.
            let field = match from {
                St::Shared | St::Part { .. } => from,
                other => lent_from(other),
            };
            for p in ops(code, fields).as_chunks::<2>().0 {
                if p[1] != NO_REG {
                    s[p[1] as usize] = field;
                }
            }
            if token != NO_REG {
                s[token as usize] = St::Own;
            }
        }
        Instr::DropReuse { src, token, .. } => {
            s[src as usize] = St::Empty;
            s[token as usize] = St::Own;
        }
        Instr::Return { .. }
        | Instr::Switch { .. }
        | Instr::NatCase { .. }
        | Instr::IntCase { .. }
        | Instr::NumSwitch { .. }
        | Instr::JumpIfFalse { .. }
        | Instr::Test { .. }
        | Instr::Jump { .. }
        | Instr::Unreachable => {}
    }
}

/// Runs over a forward-only body from `entry`, calling `each` with every
/// reachable instruction's index and the registers' states before it,
/// which it may look at; `meet` hears of every register lent on one path
/// and owned on another at a jump target (the join is then owned).
/// `false` if a jump goes back.
fn forward(
    code: &Code,
    entry: Vec<St>,
    plain: &[bool],
    mut each: impl FnMut(usize, &[St]),
    mut meet: impl FnMut(usize, Reg, [Option<u32>; 2]),
) -> bool {
    let mut cur: Option<Vec<St>> = Some(entry);
    let mut pending: HashMap<u32, Vec<St>> = HashMap::default();
    let mut targets = Vec::new();
    let mut merge = |pc: usize, into: &mut Vec<St>, from: &[St]| {
        for (r, (a, b)) in into.iter_mut().zip(from).enumerate() {
            *a = join(*a, *b).unwrap_or_else(|roots| {
                meet(pc, r as Reg, roots);
                St::Own
            });
        }
    };
    for (pc, instr) in code.instrs.iter().enumerate() {
        if let Some(p) = pending.remove(&(pc as u32)) {
            cur = Some(match cur.take() {
                None => p,
                Some(mut c) => {
                    merge(pc, &mut c, &p);
                    c
                }
            });
        }
        let Some(s) = cur.as_mut() else { continue };
        each(pc, s);
        transfer(code, instr, s, plain);
        targets.clear();
        let falls = successors(code, instr, &mut targets);
        for t in &targets {
            if *t as usize <= pc {
                return false;
            }
            let snapshot = cur.as_ref().expect("live");
            match pending.get_mut(t) {
                None => {
                    pending.insert(*t, snapshot.clone());
                }
                Some(old) => merge(*t as usize, old, snapshot),
            }
        }
        if !falls {
            cur = None;
        }
    }
    true
}

/// The registers' states on entry to a body with these flags.
fn entry_state(code: &Code, borrowed: &[bool]) -> Vec<St> {
    let mut s = vec![St::Empty; code.regs as usize];
    for (p, st) in s.iter_mut().take(code.params as usize).enumerate() {
        *st = if borrowed.get(p) == Some(&true) {
            St::Lent {
                root: p as u32,
                direct: true,
            }
        } else {
            St::Own
        };
    }
    s
}

/// Using `r` where a reference is kept or handed to an owner: a lent
/// parameter itself must then be owned. (A field of one is incremented
/// there.)
fn escape(marks: &mut Vec<Mark>, s: &[St], r: Reg, why: Reason) {
    if let St::Lent { root, direct: true } = s[(r & !MOVE) as usize] {
        marks.push(Mark::Escapes(root as usize, why));
    }
}

/// Whether a call hands an owned value to one of the parameters `lends` that
/// `borrowed` says are borrowed: one the caller would have to drop itself.
/// Another reference seen earlier ([`St::Shared`]) is no excuse: it may be
/// gone by now, and the callee, the only holder, could reuse the value.
fn hands_over(
    code: &Code,
    args: Ops,
    tail: bool,
    s: &[St],
    borrowed: &[bool],
    lends: &[u32],
) -> bool {
    let args = ops(code, args);
    lends.iter().any(|p| {
        let reg = args[*p as usize] & !MOVE;
        // The value may be moved at another operand (`f x x`).
        let ends = tail || args.contains(&(reg | MOVE));
        borrowed[*p as usize] && ends && owned(s[reg as usize])
    })
}

/// Whether a call that ends the caller's use of the value in `reg` hands it, or
/// the value that it is a part of, to a parameter that the callee owns, too.
/// The callee, done with that one, may hold the only references there are: lent
/// this one, it would find an array in it shared for as long as it ran, and
/// copy it to change it. (`St::Part` may name a register that has since been
/// given another value: the parameter is then owned with no need.)
fn given_beside(args: &[Reg], reg: Reg, s: &[St], callee: &[bool]) -> bool {
    let ends = |r: Reg| args.contains(&(r | MOVE));
    let whole = whole_of(s, reg);
    ends(reg)
        && owned(s[reg as usize])
        && args.iter().enumerate().any(|(j, a)| {
            let a = a & !MOVE;
            callee.get(j) != Some(&true) && whole_of(s, a) == whole && ends(a)
        })
}

/// The rules an instruction applies, given the registers' states before
/// it.
#[allow(clippy::too_many_arguments)]
fn rules<'l>(
    me: usize,
    code: &Code,
    (pc, instr): (usize, &Instr),
    s: &[St],
    flags: &[Vec<bool>],
    group: &[u32],
    lending: &dyn Fn(u32, u32) -> Option<&'l Lender>,
    marks: &mut Vec<Mark>,
) {
    let all = |marks: &mut Vec<Mark>, o: Ops| {
        for r in ops(code, o) {
            escape(marks, s, *r, Reason::Stored);
        }
    };
    match *instr {
        Instr::Call { g, args, .. } | Instr::TailCall { g, args } => {
            let tail = matches!(instr, Instr::TailCall { .. });
            let pc = u32::try_from(pc).expect("instructions fit");
            let g = match lending(g, pc) {
                Some(to)
                    if hands_over(code, args, tail, s, &flags[to.copy as usize], &to.lends) =>
                {
                    marks.push(Mark::Refuse(pc));
                    g
                }
                Some(to) => to.copy,
                None => g,
            };
            let callee = flags.get(g as usize).map_or(&[][..], |f| &f[..]);
            for (j, r) in ops(code, args).iter().enumerate() {
                if callee.get(j) == Some(&true) {
                    let st = s[(r & !MOVE) as usize];
                    if !tail && r & MOVE != 0 && st == St::Fresh {
                        marks.push(Mark::Callee(g as usize, j, Reason::Fresh));
                    } else if !tail
                        && (r & MOVE != 0 && st == St::Own
                            || given_beside(ops(code, args), r & !MOVE, s, callee))
                    {
                        marks.push(Mark::Fed(g as usize, j));
                    }
                    if tail && owned(st) {
                        if group.get(me) == Some(&group[g as usize]) {
                            marks.push(Mark::Callee(g as usize, j, Reason::TailOwned));
                        } else {
                            marks.push(Mark::Callee(g as usize, j, Reason::TailAcross));
                        }
                    }
                } else {
                    escape(marks, s, *r, Reason::PassedOwned);
                }
            }
        }
        Instr::Prim { op, args, .. } => {
            if matches!(op, PrimOp::Effect(_)) || op.consumes() {
                all(marks, args);
            }
        }
        Instr::TailPrim { args, .. }
        | Instr::Pap { args, .. }
        | Instr::Closure { args, .. }
        | Instr::Ctor { args, .. }
        | Instr::CtorReuse { args, .. } => all(marks, args),
        Instr::Apply { f, args, .. } | Instr::TailApply { f, args } => {
            escape(marks, s, f, Reason::Stored);
            all(marks, args);
        }
        Instr::Unpack { src, token, .. } if token != NO_REG => {
            if let St::Lent { root, .. } = s[src as usize] {
                marks.push(Mark::Own(root as usize, Reason::Reused));
            }
        }
        Instr::DropReuse { src, .. } => {
            if let St::Lent { root, .. } = s[src as usize] {
                marks.push(Mark::Own(root as usize, Reason::Reused));
            }
        }
        Instr::Return { src } => escape(marks, s, src, Reason::Returned),
        _ => {}
    }
}

fn strong_groups(edges: &[Vec<u32>], live: &[bool]) -> Vec<u32> {
    // Tarjan's, iterative; groups are numbered callees first.
    let n = edges.len();
    let mut index = vec![u32::MAX; n];
    let mut low = vec![0u32; n];
    let mut on = vec![false; n];
    let mut group = vec![0u32; n];
    let mut stack = Vec::new();
    let (mut counter, mut groups) = (0u32, 0u32);
    for root in 0..n {
        if !live[root] || index[root] != u32::MAX {
            continue;
        }
        let mut work = vec![(root, 0usize)];
        index[root] = counter;
        low[root] = counter;
        counter += 1;
        stack.push(root);
        on[root] = true;
        while let Some(&(v, i)) = work.last() {
            if i < edges[v].len() {
                work.last_mut().expect("work").1 += 1;
                let w = edges[v][i] as usize;
                if !live[w] {
                    continue;
                }
                if index[w] == u32::MAX {
                    index[w] = counter;
                    low[w] = counter;
                    counter += 1;
                    stack.push(w);
                    on[w] = true;
                    work.push((w, 0));
                } else if on[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                work.pop();
                if let Some(&(parent, _)) = work.last() {
                    low[parent] = low[parent].min(low[v]);
                }
                if low[v] == index[v] {
                    loop {
                        let w = stack.pop().expect("stack");
                        on[w] = false;
                        group[w] = groups;
                        if w == v {
                            break;
                        }
                    }
                    groups += 1;
                }
            }
        }
    }
    group
}

/// For each function, the parameters whose cell it takes apart, itself or in a
/// function it passes them to: owned, that costs a count for every field when
/// another reference is held.
pub fn taken_apart(funcs: &[Option<Func>]) -> Vec<Vec<bool>> {
    // Each function's parameters passed on as they are: to which function's.
    let mut passed: Vec<(usize, usize, usize, usize)> = Vec::new();
    let mut found: Vec<Vec<bool>> = Vec::with_capacity(funcs.len());
    for (g, f) in funcs.iter().enumerate() {
        let Some(f) = f else {
            found.push(Vec::new());
            continue;
        };
        let params = f.code.params as usize;
        let mut mine = vec![false; params];
        forward(
            f.code,
            entry_state(f.code, &vec![true; params]),
            f.plain_consts,
            |pc, s| {
                let whole = |r: Reg| match s[(r & !MOVE) as usize] {
                    St::Lent { root, direct: true } => Some(root as usize),
                    _ => None,
                };
                match f.code.instrs[pc] {
                    Instr::Unpack { src, .. } | Instr::Field { src, .. } => {
                        if let Some(p) = whole(src) {
                            mine[p] = true;
                        }
                    }
                    Instr::Call { g: t, args, .. } | Instr::TailCall { g: t, args } => {
                        for (j, r) in ops(f.code, args).iter().enumerate() {
                            if let Some(p) = whole(*r) {
                                passed.push((g, p, t as usize, j));
                            }
                        }
                    }
                    _ => {}
                }
            },
            |_, _, _| {},
        );
        found.push(mine);
    }
    loop {
        let mut changed = false;
        for &(g, p, t, j) in &passed {
            if !found[g][p] && found[t].get(j) == Some(&true) {
                found[g][p] = true;
                changed = true;
            }
        }
        if !changed {
            return found;
        }
    }
}

/// Infers which parameters of `funcs` (by global index) are borrowed.
/// `others` are the bodies that call them but take no part (lambdas,
/// constants, the entry): only their tail calls matter (O8).
pub fn infer(funcs: &[Option<Func>], others: &[&Code], plain: &[bool]) -> Inference {
    solve(funcs, others, plain, &HashMap::default(), None)
}

/// [`infer`] for functions some of which have a lending copy: `copies` gives
/// it, by the function's global index: another of `funcs`, with the same
/// code. A call of the function calls the copy instead, unless it hands over a
/// value at a parameter the copy is there to borrow ([`hands_over`]).
///
/// `alone` is what [`infer`] finds with no copies, and this starts from it, a
/// copy with its original's flags but for its `lends`. Flags only move towards
/// owned, so: **no function, original or copy, borrows a parameter that is
/// owned in `alone`, except a copy at the parameters it was made to lend, and
/// those only from callers that keep the value.** Starting with everything
/// borrowed would not do: a call sorted to one body would leave the other
/// without the mark it gives both in `alone`, and a value marked
/// [`St::Shared`], which marks nothing, may be the last reference by the time
/// the other body borrows it and copies the array in it.
pub fn infer_lending(
    funcs: &[Option<Func>],
    others: &[&Code],
    plain: &[bool],
    copies: &HashMap<u32, Lender>,
    alone: &Inference,
) -> Inference {
    solve(funcs, others, plain, copies, Some(alone))
}

fn solve(
    funcs: &[Option<Func>],
    others: &[&Code],
    plain: &[bool],
    copies: &HashMap<u32, Lender>,
    alone: Option<&Inference>,
) -> Inference {
    let n = funcs.len();
    let mut refused: HashSet<Site> = HashSet::default();
    let live: Vec<bool> = funcs.iter().map(Option::is_some).collect();
    let mut at = Params {
        borrowed: vec![Vec::new(); n],
        reason: vec![Vec::new(); n],
        escapes: vec![Vec::new(); n],
    };
    let mut edges: Vec<Vec<u32>> = vec![Vec::new(); n];
    for (g, f) in funcs.iter().enumerate() {
        let Some(f) = f else { continue };
        let params = f.code.params as usize;
        at.borrowed[g] = vec![true; params];
        at.reason[g] = vec![None; params];
        at.escapes[g] = vec![None; params];
        let mut own = |p: usize, why: Reason| {
            at.borrowed[g][p] = false;
            at.reason[g][p].get_or_insert(why);
        };
        if f.fixed == Fixed::Last && params > 0 {
            own(params - 1, Reason::Fixed);
        }
        if f.fixed == Fixed::All || has_holes(f.code) {
            (0..params).for_each(|p| own(p, Reason::Fixed));
        }
        if f.value_used {
            (0..params).for_each(|p| own(p, Reason::ValueUse));
        }
        for i in &f.code.instrs {
            if let Instr::Call { g: t, .. } | Instr::TailCall { g: t, .. } = i
                && funcs.get(*t as usize).is_some_and(Option::is_some)
            {
                edges[g].push(*t);
                edges[g].extend(copies.get(t).map(|to| to.copy));
            }
        }
    }
    if let Some(alone) = alone {
        for (g, why) in alone.reason.iter().enumerate() {
            let to = copies.get(&(g as u32));
            for (p, why) in why.iter().enumerate().filter(|(_, why)| why.is_some()) {
                at.borrowed[g][p] = false;
                at.reason[g][p] = *why;
                if let Some(to) = to.filter(|to| !to.lends.contains(&(p as u32))) {
                    at.borrowed[to.copy as usize][p] = false;
                    at.reason[to.copy as usize][p] = *why;
                }
            }
        }
    }
    let group = strong_groups(&edges, &live);
    let mut order: Vec<usize> = (0..n).filter(|g| live[*g]).collect();
    order.sort_by_key(|g| group[*g]);
    // The bodies that call each function, and those to scan again: a scan
    // reads the body's own flags and refused calls and its callees' flags,
    // so while none of these change it would find only what it found.
    let mut callers: Vec<Vec<u32>> = vec![Vec::new(); n];
    for (g, called) in edges.iter().enumerate() {
        for t in called {
            callers[*t as usize].push(g as u32);
        }
    }
    for (k, code) in others.iter().enumerate() {
        for i in &code.instrs {
            if let Instr::Call { g: t, .. } | Instr::TailCall { g: t, .. } = i {
                let copy = copies.get(t).map(|to| to.copy);
                for t in [Some(*t), copy].into_iter().flatten() {
                    callers[t as usize].push((n + k) as u32);
                }
            }
        }
    }
    let mut stale = vec![true; n + others.len()];
    let flipped = |stale: &mut Vec<bool>, t: usize| {
        stale[t] = true;
        for c in &callers[t] {
            stale[*c as usize] = true;
        }
    };
    let mut marks = Vec::new();
    loop {
        let mut outer = false;
        let mut i = 0;
        while i < order.len() {
            let mut j = i;
            while j < order.len() && group[order[j]] == group[order[i]] {
                j += 1;
            }
            loop {
                let mut changed = false;
                for &g in &order[i..j] {
                    if !std::mem::take(&mut stale[g]) {
                        continue;
                    }
                    let f = funcs[g].as_ref().expect("live");
                    marks.clear();
                    let entry = entry_state(f.code, &at.borrowed[g]);
                    let mut met = Vec::new();
                    let lending = |t: u32, pc: u32| {
                        let to = copies.get(&t)?;
                        (!refused.contains(&(g as u32, pc))).then_some(to)
                    };
                    let ok = forward(
                        f.code,
                        entry,
                        f.plain_consts,
                        |pc, s| {
                            rules(
                                g,
                                f.code,
                                (pc, &f.code.instrs[pc]),
                                s,
                                &at.borrowed,
                                &group,
                                &lending,
                                &mut marks,
                            )
                        },
                        |_, _, roots| met.extend(roots.into_iter().flatten()),
                    );
                    marks.extend(
                        met.into_iter()
                            .map(|root| Mark::Own(root as usize, Reason::Merge)),
                    );
                    if !ok {
                        marks
                            .extend((0..at.borrowed[g].len()).map(|p| Mark::Own(p, Reason::Fixed)));
                        marks.extend((0..f.code.instrs.len()).map(|pc| Mark::Refuse(pc as u32)));
                    }
                    for m in marks.drain(..) {
                        if let Mark::Refuse(pc) = m {
                            if refused.insert((g as u32, pc)) {
                                stale[g] = true;
                                changed = true;
                            }
                        } else if let Some(t) = at.mark(g, m) {
                            flipped(&mut stale, t);
                            changed = true;
                            if t != g && group[t] != group[g] {
                                outer = true;
                            }
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
            i = j;
        }
        for (k, code) in others.iter().enumerate() {
            if !std::mem::take(&mut stale[n + k]) {
                continue;
            }
            marks.clear();
            let entry = entry_state(code, &[]);
            let me = (n + k) as u32;
            let lending = |t: u32, pc: u32| {
                let to = copies.get(&t)?;
                (!refused.contains(&(me, pc))).then_some(to)
            };
            let ok = forward(
                code,
                entry,
                plain,
                |pc, s| {
                    rules(
                        usize::MAX,
                        code,
                        (pc, &code.instrs[pc]),
                        s,
                        &at.borrowed,
                        &group,
                        &lending,
                        &mut marks,
                    )
                },
                |_, _, _| {},
            );
            if !ok {
                marks.extend((0..code.instrs.len()).map(|pc| Mark::Refuse(pc as u32)));
            }
            for m in marks.drain(..) {
                if let Mark::Refuse(pc) = m {
                    if refused.insert((me, pc)) {
                        stale[n + k] = true;
                        outer = true;
                    }
                } else if matches!(m, Mark::Callee(..) | Mark::Fed(..))
                    && let Some(t) = at.mark(usize::MAX, m)
                {
                    flipped(&mut stale, t);
                    outer = true;
                }
            }
        }
        if !outer {
            break;
        }
    }
    Inference {
        borrowed: at.borrowed,
        reason: at.reason,
        group,
        refused,
    }
}

/// Totals over an inference, for the dump.
#[derive(Default, Debug)]
pub struct Summary {
    pub functions: usize,
    pub with_borrowed: usize,
    pub params: usize,
    pub borrowed: usize,
    pub by_reason: [usize; 11],
}

impl Inference {
    pub fn summary(&self) -> Summary {
        let mut s = Summary::default();
        for (g, flags) in self.borrowed.iter().enumerate() {
            if flags.is_empty() {
                continue;
            }
            s.functions += 1;
            s.params += flags.len();
            s.borrowed += flags.iter().filter(|b| **b).count();
            s.with_borrowed += usize::from(flags.iter().any(|b| *b));
            for r in self.reason[g].iter().flatten() {
                let i = Reason::ALL.iter().position(|a| a == r).expect("known");
                s.by_reason[i] += 1;
            }
        }
        s
    }
}

/// The functions of a compiled program for [`infer`], by global index, and
/// the codes of the other bodies.
pub fn bodies<'a>(
    program: &Program,
    image: &'a Image,
    plain: &'a [bool],
) -> (Vec<Option<Func<'a>>>, Vec<u32>) {
    let n = program.globals.len();
    let mut used = vec![false; n];
    for code in &image.codes {
        for i in &code.instrs {
            if let Instr::Global { g, .. } | Instr::Pap { g, .. } = i {
                used[*g as usize] = true;
            }
        }
    }
    for g in 0..n {
        if used[g]
            && let Reuse::Copies(copies) = &program.globals[g].reuse
        {
            for (_, copy) in copies.clone() {
                used[copy.0 as usize] = true;
            }
        }
    }
    let funcs: Vec<Option<Func>> = (0..n)
        .map(|g| {
            let global = &program.globals[g];
            if !matches!(global.kind, GlobalKind::Function { .. }) {
                return None;
            }
            let code = &image.codes[image.global_code[g]? as usize];
            if code.params == 0 {
                return None;
            }
            let fixed = if code.regs > MAX_REGS || code.instrs.len() > MAX_INSTRS {
                Fixed::All
            } else if matches!(global.reuse, Reuse::Copy { .. }) {
                Fixed::Last
            } else {
                Fixed::No
            };
            Some(Func {
                code,
                fixed,
                value_used: used[g],
                plain_consts: plain,
            })
        })
        .collect();
    let mut others: Vec<u32> = image.lambda_code.clone();
    others.push(image.entry_code);
    for (g, code) in image.global_code.iter().enumerate() {
        if let Some(code) = code
            && funcs[g].is_none()
        {
            others.push(*code);
        }
    }
    (funcs, others)
}

/// Infers the borrowed parameters of a compiled program's functions,
/// rewrites every body to lend them ([`rewrite`]) and checks the result
/// ([`check`]), a body that fails named with its rewritten bytecode in the
/// panic. With `STITCHWORT_BORROW_DUMP` set, lists the functions with a
/// borrowed parameter on standard error (those whose name contains its
/// value, if it is longer than one character) before the check runs, so a
/// body it refuses is still dumped.
pub fn apply(program: &Program, image: &mut Image) {
    let n = program.globals.len();
    let copies: HashMap<u32, Lender> = program
        .globals
        .iter()
        .enumerate()
        .filter_map(|(c, global)| match &global.reuse {
            Reuse::Lends { of, params } => {
                let copy = u32::try_from(c).expect("globals fit");
                let lends = params.clone();
                Some((of.0, Lender { copy, lends }))
            }
            _ => None,
        })
        .collect();
    let plain: Vec<bool> = image.pool.iter().map(|v| !v.owns()).collect();
    let (inference, other_codes) = {
        let (mut funcs, others) = bodies(program, image, &plain);
        let codes: Vec<&Code> = others.iter().map(|c| &image.codes[*c as usize]).collect();
        let found = if copies.is_empty() {
            infer(&funcs, &codes, &plain)
        } else {
            let all = funcs.clone();
            for to in copies.values() {
                funcs[to.copy as usize] = None;
            }
            let alone = infer(&funcs, &codes, &plain);
            infer_lending(&all, &codes, &plain, &copies, &alone)
        };
        (found, others)
    };
    if !copies.is_empty() {
        let sites = (image.global_code.iter().enumerate())
            .filter_map(|(g, code)| Some((g, (*code)?)))
            .filter(|(g, _)| matches!(program.globals[*g].kind, GlobalKind::Function { .. }))
            .chain((n..).zip(other_codes));
        for (me, code) in sites {
            for (pc, i) in image.codes[code as usize].instrs.iter_mut().enumerate() {
                if let Instr::Call { g, .. } | Instr::TailCall { g, .. } = i
                    && let Some(to) = copies.get(g)
                    && !inference.refused.contains(&(me as u32, pc as u32))
                {
                    *g = to.copy;
                }
            }
        }
    }
    let by_global: Vec<Box<[bool]>> = inference
        .borrowed
        .iter()
        .map(|f| {
            if f.iter().any(|b| *b) {
                f.clone().into_boxed_slice()
            } else {
                Box::default()
            }
        })
        .collect();
    for (g, code) in image.global_code.iter().enumerate() {
        if let Some(code) = code {
            image.codes[*code as usize].borrowed = by_global[g].clone();
        }
    }
    let callee = |g: u32| -> &[bool] { by_global.get(g as usize).map_or(&[], |f| &f[..]) };
    let mut rewritten = Vec::new();
    for (i, code) in image.codes.iter_mut().enumerate() {
        if rewrite(code, &callee, &plain) {
            rewritten.push(i);
        }
    }
    let global_name = |g: u32| -> &str { &program.globals[g as usize].name };
    if let Ok(want) = std::env::var("STITCHWORT_BORROW_DUMP") {
        dump(program, &inference, &want);
        if want.len() > 1 {
            for (g, code) in image.global_code.iter().enumerate() {
                let name = &program.globals[g].name;
                if let Some(code) = code
                    && name.contains(&want)
                {
                    let code = &image.codes[*code as usize];
                    eprintln!("borrow-code {name} {:?}", code.borrowed);
                    eprint!("{}", listing(code, &global_name));
                }
            }
        }
    }
    for i in rewritten {
        let code = &image.codes[i];
        if let Err(e) = check(code, &callee, &plain) {
            let name = crate::shared::body_name(
                &image.global_code,
                image.entry_code,
                |g| &program.globals[g].name,
                i as u32,
            );
            panic!("{}", broken(i, &name, code, &e, &global_name));
        }
    }
}

/// The panic message for the body called `name` at `i` that the check
/// refused with `e`: what went wrong, then the body's rewritten bytecode
/// ([`listing`]), so the report says which function it was.
fn broken<'a>(
    i: usize,
    name: &str,
    code: &Code,
    e: &str,
    name_of: &dyn Fn(u32) -> &'a str,
) -> String {
    format!(
        "internal error: borrowed code {i} ({name}) breaks the discipline: {e}\n{}",
        listing(code, name_of)
    )
}

/// The bytecode of `code`, one line per instruction: its pc, the
/// instruction, its operand registers and what a call calls (`name_of`).
fn listing<'a>(code: &Code, name_of: &dyn Fn(u32) -> &'a str) -> String {
    use std::fmt::Write;
    let mut out = String::new();
    for (pc, i) in code.instrs.iter().enumerate() {
        let o = |o: Ops| ops(code, o).to_vec();
        let args = match i {
            Instr::Call { args, .. }
            | Instr::TailCall { args, .. }
            | Instr::Ctor { args, .. }
            | Instr::CtorReuse { args, .. }
            | Instr::Closure { args, .. }
            | Instr::Pap { args, .. }
            | Instr::Prim { args, .. }
            | Instr::TailPrim { args, .. }
            | Instr::Apply { args, .. }
            | Instr::TailApply { args, .. }
            | Instr::Unpack { fields: args, .. } => format!(" {:x?}", o(*args)),
            _ => String::new(),
        };
        let callee = match i {
            Instr::Call { g, .. } | Instr::TailCall { g, .. } => format!(" -> {}", name_of(*g)),
            _ => String::new(),
        };
        let _ = writeln!(out, "  {pc}: {i:?}{args}{callee}");
    }
    out
}

fn dump(program: &Program, inference: &Inference, want: &str) {
    let s = inference.summary();
    eprintln!(
        "borrow functions={} with_borrowed={} params={} borrowed={}",
        s.functions, s.with_borrowed, s.params, s.borrowed
    );
    for (i, r) in Reason::ALL.iter().enumerate() {
        eprintln!("borrow owned-by {}={}", r.name(), s.by_reason[i]);
    }
    for (g, flags) in inference.borrowed.iter().enumerate() {
        let name = &program.globals[g].name;
        // Named ones are listed even if they borrow nothing.
        let named = want.len() > 1 && name.contains(want);
        if named || (want.len() <= 1 && flags.iter().any(|b| *b)) {
            let bits: String = flags.iter().map(|b| if *b { 'B' } else { 'o' }).collect();
            eprintln!("borrow-fn {name} {bits} {:?}", inference.reason[g]);
        }
    }
}

/// The registers lent before each instruction of `code` (whose flags are
/// `code.borrowed`), by pc: what a frame stopped there holds without a
/// count. `plain` says which pool entries hold no reference. Empty for a
/// body that doesn't borrow.
pub fn lent_table(code: &Code, plain: &[bool]) -> Vec<Vec<Reg>> {
    if !code.borrowed.iter().any(|b| *b) {
        return Vec::new();
    }
    let mut table = vec![Vec::new(); code.instrs.len()];
    forward(
        code,
        entry_state(code, &code.borrowed),
        plain,
        |at, s| {
            table[at] = (0..s.len() as Reg)
                .filter(|r| matches!(s[*r as usize], St::Lent { .. }))
                .collect();
        },
        |_, _, _| {},
    );
    table
}

// ----------------------------------------------------------------- rewrite

/// Rewrites `code` (whose own flags are `code.borrowed`) to lend: see the
/// module docs. `callee` gives a global's flags. Whether anything was
/// changed.
pub fn rewrite<'f>(code: &mut Code, callee: &dyn Fn(u32) -> &'f [bool], plain: &[bool]) -> bool {
    let lends = code.borrowed.iter().any(|b| *b);
    let calls_lend = code.instrs.iter().any(|i| match i {
        Instr::Call { g, .. } | Instr::TailCall { g, .. } => callee(*g).iter().any(|b| *b),
        _ => false,
    });
    if !lends && !calls_lend {
        return false;
    }
    let n = code.instrs.len();
    // Before each reachable instruction, the registers that are lent
    // (`false`) or plain (`true`), all the rewrite asks of a state; without
    // lent parameters, every register is taken to be owned. Only those few
    // are kept: a whole state per instruction is instructions × registers,
    // which for one large body was most of a program's peak heap while it
    // was compiled (SW-7272).
    type Spans = Vec<Option<(u32, u32)>>;
    let states: Option<(Spans, Vec<(Reg, bool)>)> = lends.then(|| {
        let mut spans = vec![None; n];
        let mut kept = Vec::new();
        let ok = forward(
            code,
            entry_state(code, &code.borrowed),
            plain,
            |pc, s| {
                let from = u32::try_from(kept.len()).expect("registers fit");
                kept.extend((s.iter().enumerate()).filter_map(|(r, st)| match st {
                    St::Lent { .. } => Some((r as Reg, false)),
                    St::Plain => Some((r as Reg, true)),
                    _ => None,
                }));
                let to = u32::try_from(kept.len()).expect("registers fit");
                spans[pc] = Some((from, to));
            },
            |pc, r, _| panic!("internal error: register {r} lent and owned at {pc}"),
        );
        assert!(ok, "internal error: a borrowing body jumps back");
        (spans, kept)
    });
    let mut out: Vec<Instr> = Vec::with_capacity(n + n / 4);
    let mut start = vec![0u32; n + 1];
    let mut scratch: Option<Reg> = None;
    let regs = std::cell::Cell::new(code.regs);
    let fresh = || {
        regs.set(regs.get() + 1);
        regs.get() - 1
    };
    let mut scratch_reg = || *scratch.get_or_insert_with(fresh);
    let old_ops = code.ops.clone();
    let mut new_ops = std::mem::take(&mut code.ops);
    let list = |o: Ops| old_ops[o.start as usize..(o.start + o.len) as usize].to_vec();
    let mut push_ops = |list: &[Reg]| {
        let start = u32::try_from(new_ops.len()).expect("ops fit");
        new_ops.extend_from_slice(list);
        Ops {
            start,
            len: u32::try_from(list.len()).expect("ops fit"),
        }
    };
    for pc in 0..n {
        start[pc] = u32::try_from(out.len()).expect("instructions fit");
        let instr = code.instrs[pc];
        let s: &[(Reg, bool)] = match &states {
            Some((spans, kept)) => match spans[pc] {
                Some((from, to)) => &kept[from as usize..to as usize],
                None => {
                    // Unreachable: left as it is.
                    out.push(instr);
                    continue;
                }
            },
            None => &[],
        };
        // Registers added by the rewrite are in no state: owned.
        let at = |r: Reg| s.iter().find(|(x, _)| *x == r & !MOVE).map(|(_, p)| *p);
        let lent = |r: Reg| at(r) == Some(false);
        let plainish = |r: Reg| at(r) == Some(true);
        let all_lent = || -> Vec<Reg> { s.iter().filter(|(_, p)| !p).map(|(r, _)| *r).collect() };
        // Before an instruction that writes `dst` and doesn't read it:
        // its lent value ends.
        let forget_dst = |out: &mut Vec<Instr>, dst: Reg| {
            if lent(dst) {
                out.push(Instr::Forget { reg: dst });
            }
        };
        match instr {
            Instr::Move { dst, src } if lent(src) => {
                if dst != src {
                    forget_dst(&mut out, dst);
                    out.push(Instr::Lend { dst, src });
                }
            }
            Instr::Take { dst, src } if lent(src) => {
                if dst != src {
                    forget_dst(&mut out, dst);
                    out.push(Instr::Lend { dst, src });
                    out.push(Instr::Forget { reg: src });
                }
            }
            Instr::Drop { reg } if lent(reg) => out.push(Instr::Forget { reg }),
            Instr::Field { dst, src, i } if lent(src) => {
                if dst != src {
                    forget_dst(&mut out, dst);
                }
                out.push(Instr::Peek { dst, src, i });
            }
            Instr::Unpack { src, fields, token } if lent(src) => {
                assert_eq!(token, NO_REG, "internal error: a lent cell kept for reuse");
                let pairs = list(fields);
                let mut into_src = None;
                for p in pairs.as_chunks::<2>().0 {
                    let (i, d) = (p[0], p[1]);
                    if d == NO_REG {
                        continue;
                    }
                    if d == src {
                        into_src = Some(i);
                        continue;
                    }
                    forget_dst(&mut out, d);
                    out.push(Instr::Peek { dst: d, src, i });
                }
                match into_src {
                    Some(i) => out.push(Instr::Peek { dst: src, src, i }),
                    None => out.push(Instr::Forget { reg: src }),
                }
            }
            Instr::Unpack { fields, token, .. } => {
                for p in list(fields).as_chunks::<2>().0 {
                    if p[1] != NO_REG {
                        forget_dst(&mut out, p[1]);
                    }
                }
                if token != NO_REG {
                    forget_dst(&mut out, token);
                }
                out.push(instr);
            }
            Instr::DropReuse { src, token, .. } => {
                assert!(!lent(src), "internal error: a lent cell kept for reuse");
                forget_dst(&mut out, token);
                out.push(instr);
            }
            Instr::Return { src } => {
                for r in all_lent() {
                    if r != src {
                        out.push(Instr::Forget { reg: r });
                    }
                }
                if lent(src) {
                    out.push(Instr::Own { reg: src });
                }
                out.push(instr);
            }
            Instr::Call { dst, g, args } => {
                let mut a = list(args);
                let post = operands(
                    &mut out,
                    &mut a,
                    callee(g),
                    Some(dst),
                    false,
                    &lent,
                    &plainish,
                    &all_lent,
                    &fresh,
                );
                let args = push_ops(&a);
                write_dst(&mut out, dst, &a, &lent, &mut scratch_reg, |dst| {
                    Instr::Call { dst, g, args }
                });
                out.extend(post);
            }
            Instr::TailCall { g, args } => {
                let mut a = list(args);
                operands(
                    &mut out,
                    &mut a,
                    callee(g),
                    None,
                    true,
                    &lent,
                    &plainish,
                    &all_lent,
                    &fresh,
                );
                let args = push_ops(&a);
                out.push(Instr::TailCall { g, args });
            }
            Instr::Prim { dst, op, args } => {
                let mut a = list(args);
                let post = operands(
                    &mut out,
                    &mut a,
                    &[],
                    Some(dst),
                    false,
                    &lent,
                    &plainish,
                    &all_lent,
                    &fresh,
                );
                let args = push_ops(&a);
                write_dst(&mut out, dst, &a, &lent, &mut scratch_reg, |dst| {
                    Instr::Prim { dst, op, args }
                });
                out.extend(post);
            }
            Instr::TailPrim { op, args } => {
                let mut a = list(args);
                operands(
                    &mut out,
                    &mut a,
                    &[],
                    None,
                    true,
                    &lent,
                    &plainish,
                    &all_lent,
                    &fresh,
                );
                let args = push_ops(&a);
                out.push(Instr::TailPrim { op, args });
            }
            Instr::Pap { dst, g, args } => {
                let mut a = list(args);
                let post = operands(
                    &mut out,
                    &mut a,
                    &[],
                    Some(dst),
                    false,
                    &lent,
                    &plainish,
                    &all_lent,
                    &fresh,
                );
                let args = push_ops(&a);
                write_dst(&mut out, dst, &a, &lent, &mut scratch_reg, |dst| {
                    Instr::Pap { dst, g, args }
                });
                out.extend(post);
            }
            Instr::Closure { dst, lambda, args } => {
                let mut a = list(args);
                let post = operands(
                    &mut out,
                    &mut a,
                    &[],
                    Some(dst),
                    false,
                    &lent,
                    &plainish,
                    &all_lent,
                    &fresh,
                );
                let args = push_ops(&a);
                write_dst(&mut out, dst, &a, &lent, &mut scratch_reg, |dst| {
                    Instr::Closure { dst, lambda, args }
                });
                out.extend(post);
            }
            Instr::Ctor { dst, tag, args } => {
                let mut a = list(args);
                let post = operands(
                    &mut out,
                    &mut a,
                    &[],
                    Some(dst),
                    false,
                    &lent,
                    &plainish,
                    &all_lent,
                    &fresh,
                );
                let args = push_ops(&a);
                write_dst(&mut out, dst, &a, &lent, &mut scratch_reg, |dst| {
                    Instr::Ctor { dst, tag, args }
                });
                out.extend(post);
            }
            Instr::CtorReuse {
                dst,
                tag,
                args,
                token,
            } => {
                let mut a = list(args);
                let post = operands(
                    &mut out,
                    &mut a,
                    &[],
                    Some(dst),
                    false,
                    &lent,
                    &plainish,
                    &all_lent,
                    &fresh,
                );
                let args = push_ops(&a);
                let mut read = a.clone();
                read.push(token | MOVE);
                write_dst(&mut out, dst, &read, &lent, &mut scratch_reg, |dst| {
                    Instr::CtorReuse {
                        dst,
                        tag,
                        args,
                        token,
                    }
                });
                out.extend(post);
            }
            Instr::Apply { dst, f, args } => {
                let mut a = vec![f];
                a.extend(list(args));
                let post = operands(
                    &mut out,
                    &mut a,
                    &[],
                    Some(dst),
                    false,
                    &lent,
                    &plainish,
                    &all_lent,
                    &fresh,
                );
                let f = a[0];
                let args = push_ops(&a[1..]);
                write_dst(&mut out, dst, &a, &lent, &mut scratch_reg, |dst| {
                    Instr::Apply { dst, f, args }
                });
                out.extend(post);
            }
            Instr::TailApply { f, args } => {
                let mut a = vec![f];
                a.extend(list(args));
                operands(
                    &mut out,
                    &mut a,
                    &[],
                    None,
                    true,
                    &lent,
                    &plainish,
                    &all_lent,
                    &fresh,
                );
                let f = a[0];
                let args = push_ops(&a[1..]);
                out.push(Instr::TailApply { f, args });
            }
            Instr::Move { dst, src }
            | Instr::Take { dst, src }
            | Instr::Field { dst, src, .. }
            | Instr::NatPred { dst, src }
            | Instr::IntOfNat { dst, src }
            | Instr::IntNegSucc { dst, src }
            | Instr::TextChars { dst, src } => {
                let read = [src];
                write_dst(&mut out, dst, &read, &lent, &mut scratch_reg, |d| {
                    with_dst(instr, d)
                });
            }
            Instr::Drop { .. } => out.push(instr),
            Instr::Const { dst, .. }
            | Instr::Captured { dst, .. }
            | Instr::Global { dst, .. }
            | Instr::StaticClosure { dst, .. } => {
                forget_dst(&mut out, dst);
                out.push(instr);
            }
            Instr::Switch { .. }
            | Instr::NatCase { .. }
            | Instr::IntCase { .. }
            | Instr::NumSwitch { .. }
            | Instr::JumpIfFalse { .. }
            | Instr::Test { .. }
            | Instr::Jump { .. }
            | Instr::Unreachable => out.push(instr),
            Instr::Peek { .. } | Instr::Lend { .. } | Instr::Forget { .. } | Instr::Own { .. } => {
                panic!("internal error: bytecode lent twice")
            }
        }
    }
    start[n] = u32::try_from(out.len()).expect("instructions fit");
    let at = |t: u32| start[t as usize];
    for i in &mut out {
        match i {
            Instr::Jump { target }
            | Instr::JumpIfFalse { target, .. }
            | Instr::Test { target, .. } => *target = at(*target),
            Instr::NatCase { zero, .. } => *zero = at(*zero),
            Instr::IntCase { neg, .. } => *neg = at(*neg),
            _ => {}
        }
    }
    for table in &mut code.tables {
        for t in table.iter_mut() {
            *t = at(*t);
        }
    }
    for table in &mut code.num_tables {
        for (_, t) in table.small.iter_mut() {
            *t = at(*t);
        }
        for (_, t) in table.big.iter_mut() {
            *t = at(*t);
        }
        table.default = at(table.default);
    }
    code.instrs = out;
    code.ops = new_ops;
    code.regs = regs.get();
    true
}

/// `instr` (one with a destination and one source) writing `dst` instead.
fn with_dst(instr: Instr, dst: Reg) -> Instr {
    match instr {
        Instr::Move { src, .. } => Instr::Move { dst, src },
        Instr::Take { src, .. } => Instr::Take { dst, src },
        Instr::Field { src, i, .. } => Instr::Field { dst, src, i },
        Instr::NatPred { src, .. } => Instr::NatPred { dst, src },
        Instr::IntOfNat { src, .. } => Instr::IntOfNat { dst, src },
        Instr::IntNegSucc { src, .. } => Instr::IntNegSucc { dst, src },
        Instr::TextChars { src, .. } => Instr::TextChars { dst, src },
        other => unreachable!("{other:?} has no single source"),
    }
}

/// Emits an instruction that writes `dst` and reads `read` (operands as
/// in [`Code::ops`]): if `dst` holds a lent value, it ends first, or, if
/// the instruction still reads it (without moving it), after, the result
/// going through a scratch register.
fn write_dst(
    out: &mut Vec<Instr>,
    dst: Reg,
    read: &[Reg],
    lent: &dyn Fn(Reg) -> bool,
    scratch: &mut dyn FnMut() -> Reg,
    make: impl Fn(Reg) -> Instr,
) {
    if !lent(dst) {
        out.push(make(dst));
        return;
    }
    let reads_kept = read.contains(&dst);
    let reads_moved = read.contains(&(dst | MOVE));
    if reads_kept {
        let t = scratch();
        out.push(make(t));
        out.push(Instr::Forget { reg: dst });
        out.push(Instr::Take { dst, src: t });
    } else {
        if !reads_moved {
            out.push(Instr::Forget { reg: dst });
        }
        out.push(make(dst));
    }
}

/// Rewrites the operands `a` of a call (`lend[j]`: position `j` is a
/// borrowed parameter) or of any other instruction that takes values
/// (`lend` empty), emitting what goes before it; returns what goes after.
/// `tail`: the instruction ends the frame, so every lent register still
/// held must be passed on (moved) or forgotten first.
#[allow(clippy::too_many_arguments)]
fn operands(
    out: &mut Vec<Instr>,
    a: &mut [Reg],
    lend: &[bool],
    dst: Option<Reg>,
    tail: bool,
    lent: &dyn Fn(Reg) -> bool,
    plainish: &dyn Fn(Reg) -> bool,
    all_lent: &dyn Fn() -> Vec<Reg>,
    fresh: &dyn Fn() -> Reg,
) -> Vec<Instr> {
    let lends_at = |j: usize| lend.get(j) == Some(&true);
    // A lent register lent at one position and moved to an owned one (`g x
    // x`, `g` borrowing its first parameter and owning its second): the
    // owned position gets a copy, and the loan stays backed by the owner
    // further down the stack. In a tail call the copy is a new register,
    // one for each owned position, moved or not (the frame ends, so the
    // loan is passed on moved, at a position that borrows); otherwise the
    // owned position reads the register without moving it, and the
    // register is forgotten after the call.
    let mut forget_after: Vec<Reg> = Vec::new();
    let both: Vec<Reg> = (0..a.len())
        .filter(|&j| !lends_at(j) && (tail || a[j] & MOVE != 0) && lent(a[j] & !MOVE))
        .map(|j| a[j] & !MOVE)
        .filter(|r| (0..a.len()).any(|i| lends_at(i) && a[i] & !MOVE == *r))
        .collect();
    for r in both {
        for (j, x) in a.iter_mut().enumerate() {
            if !lends_at(j) && (*x == r | MOVE || tail && *x == r) {
                if tail {
                    let t = fresh();
                    out.push(Instr::Lend { dst: t, src: r });
                    out.push(Instr::Own { reg: t });
                    *x = t | MOVE;
                } else {
                    *x = r;
                    if dst != Some(r) && !forget_after.contains(&r) {
                        forget_after.push(r);
                    }
                }
            }
        }
    }
    if tail {
        for r in all_lent() {
            match a.iter().rposition(|x| *x & !MOVE == r) {
                Some(last) => a[last] |= MOVE,
                None => out.push(Instr::Forget { reg: r }),
            }
        }
    }
    // A lent value moved to an owned position becomes owned first.
    let mut owned: Vec<Reg> = Vec::new();
    for (j, r) in a.iter().enumerate() {
        let reg = r & !MOVE;
        if !lends_at(j) && r & MOVE != 0 && lent(reg) && !owned.contains(&reg) {
            owned.push(reg);
            out.push(Instr::Own { reg });
        }
    }
    // An owned value at a borrowed position stays in this frame for the
    // call: not moved anywhere in it, and dropped after.
    let mut post: Vec<Instr> = forget_after
        .into_iter()
        .map(|reg| Instr::Forget { reg })
        .collect();
    if tail {
        return post;
    }
    let kept: Vec<Reg> = a
        .iter()
        .enumerate()
        .filter(|(j, r)| lends_at(*j) && !lent(**r) && !plainish(**r))
        .map(|(_, r)| r & !MOVE)
        .collect();
    let mut dropped: Vec<Reg> = Vec::new();
    for r in a.iter_mut() {
        let reg = *r & !MOVE;
        if *r & MOVE != 0 && kept.contains(&reg) {
            *r = reg;
            if !dropped.contains(&reg) {
                dropped.push(reg);
                if dst != Some(reg) {
                    post.push(Instr::Drop { reg });
                }
            }
        }
    }
    post
}

// ------------------------------------------------------------------- check

/// Checks that a rewritten body keeps the discipline: a lent register is
/// never moved where values are kept, dropped, unpacked, reused, returned
/// or overwritten (a call may write its result over a loan it passes on
/// moved), and is passed on or forgotten before the frame ends;
/// `Peek`, `Lend` and `Own` read only lent registers; and a call lends an
/// owned register only if it keeps it (a tail call never does, except a
/// plain value). The first violation, if any.
pub fn check<'f>(
    code: &Code,
    callee: &dyn Fn(u32) -> &'f [bool],
    plain: &[bool],
) -> Result<(), String> {
    let mut err: Option<String> = None;
    let mut met: Option<String> = None;
    let ok = forward(
        code,
        entry_state(code, &code.borrowed),
        plain,
        |pc, s| {
            if err.is_none()
                && let Err(e) = check_one(code, &code.instrs[pc], s, callee)
            {
                err = Some(format!("at {pc} ({:?}): {e}", code.instrs[pc]));
            }
        },
        |pc, r, _| {
            met.get_or_insert_with(|| {
                format!("at {pc}: register {r} lent on one path, owned on another")
            });
        },
    );
    if !ok && code.borrowed.iter().any(|b| *b) {
        return Err("a borrowing body jumps back".into());
    }
    match met.or(err) {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

fn check_one<'f>(
    code: &Code,
    instr: &Instr,
    s: &[St],
    callee: &dyn Fn(u32) -> &'f [bool],
) -> Result<(), String> {
    let lent = |r: Reg| matches!(s[(r & !MOVE) as usize], St::Lent { .. });
    let not_lent = |r: Reg, what: &str| {
        if lent(r) {
            Err(format!("{what} of lent register {}", r & !MOVE))
        } else {
            Ok(())
        }
    };
    // A value-taking operand list: nothing lent moved.
    let kept = |o: &[Reg], lend: &[bool]| -> Result<(), String> {
        for (j, r) in o.iter().enumerate() {
            if lend.get(j) != Some(&true) && r & MOVE != 0 {
                not_lent(*r, "move to an owned position")?;
            }
        }
        Ok(())
    };
    let dst_free = |d: Reg| not_lent(d, "write over");
    let ends = |read: &[Reg]| -> Result<(), String> {
        for r in 0..s.len() as Reg {
            if lent(r) && !read.contains(&(r | MOVE)) {
                return Err(format!("frame ends holding lent register {r}"));
            }
        }
        Ok(())
    };
    match *instr {
        Instr::Move { dst, src } | Instr::Take { dst, src } => {
            not_lent(src, "copy or move")?;
            dst_free(dst)
        }
        Instr::Drop { reg } => not_lent(reg, "drop"),
        Instr::Field { dst, src, .. } => {
            not_lent(src, "counted field")?;
            dst_free(dst)
        }
        Instr::Unpack { src, fields, token } => {
            not_lent(src, "unpack")?;
            for p in ops(code, fields).as_chunks::<2>().0 {
                if p[1] != NO_REG {
                    dst_free(p[1])?;
                }
            }
            if token != NO_REG {
                dst_free(token)?;
            }
            Ok(())
        }
        Instr::DropReuse { src, token, .. } => {
            not_lent(src, "reuse")?;
            dst_free(token)
        }
        Instr::Peek { dst, src, .. } => {
            if !lent(src) {
                return Err("peek of an owned register".into());
            }
            if dst != src { dst_free(dst) } else { Ok(()) }
        }
        Instr::Lend { dst, src } => {
            if !lent(src) {
                return Err("lend of an owned register".into());
            }
            dst_free(dst)
        }
        Instr::Own { reg } => {
            if lent(reg) {
                Ok(())
            } else {
                Err("own of a register not lent".into())
            }
        }
        Instr::Forget { reg } => match s[reg as usize] {
            St::Lent { .. } | St::Empty => Ok(()),
            _ => Err("forget of an owned register".into()),
        },
        Instr::Return { src } => {
            not_lent(src, "return")?;
            ends(&[src | MOVE])
        }
        Instr::Call { g, args, .. } | Instr::TailCall { g, args } => {
            let tail = matches!(instr, Instr::TailCall { .. });
            let o = ops(code, args);
            let lend = callee(g);
            kept(o, lend)?;
            for (j, r) in o.iter().enumerate() {
                let reg = r & !MOVE;
                if lend.get(j) == Some(&true) && owned(s[reg as usize]) {
                    if tail {
                        return Err(format!("tail call lends owned register {reg}"));
                    }
                    if o.contains(&(reg | MOVE)) {
                        return Err(format!("call lends owned register {reg} and moves it"));
                    }
                }
            }
            match *instr {
                // A loan moved to a borrowed position leaves its register
                // as the call starts (`kept` refused it anywhere else), so
                // the result may go there: the register is empty by then.
                Instr::Call { dst, .. } if o.contains(&(dst | MOVE)) => Ok(()),
                Instr::Call { dst, .. } => dst_free(dst),
                _ => ends(o),
            }
        }
        Instr::Prim { dst, args, .. }
        | Instr::Pap { dst, args, .. }
        | Instr::Closure { dst, args, .. }
        | Instr::Ctor { dst, args, .. } => {
            kept(ops(code, args), &[])?;
            dst_free(dst)
        }
        Instr::CtorReuse {
            dst, args, token, ..
        } => {
            kept(ops(code, args), &[])?;
            not_lent(token, "reuse")?;
            dst_free(dst)
        }
        Instr::TailPrim { args, .. } => {
            let o = ops(code, args);
            kept(o, &[])?;
            ends(o)
        }
        Instr::Apply { dst, f, args } => {
            kept(&[f], &[])?;
            kept(ops(code, args), &[])?;
            dst_free(dst)
        }
        Instr::TailApply { f, args } => {
            let mut o = vec![f];
            o.extend_from_slice(ops(code, args));
            kept(&o, &[])?;
            ends(&o)
        }
        Instr::Const { dst, .. }
        | Instr::Captured { dst, .. }
        | Instr::Global { dst, .. }
        | Instr::StaticClosure { dst, .. }
        | Instr::NatPred { dst, .. }
        | Instr::IntOfNat { dst, .. }
        | Instr::IntNegSucc { dst, .. }
        | Instr::TextChars { dst, .. } => dst_free(dst),
        Instr::Switch { .. }
        | Instr::NatCase { .. }
        | Instr::IntCase { .. }
        | Instr::NumSwitch { .. }
        | Instr::JumpIfFalse { .. }
        | Instr::Test { .. }
        | Instr::Jump { .. }
        | Instr::Unreachable => Ok(()),
    }
}

#[cfg(test)]
mod tests;
