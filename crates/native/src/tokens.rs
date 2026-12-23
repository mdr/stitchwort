//! Reuse tokens (`stitchwort_rt::reuse`): where compiled code may rely on
//! what one holds.
//!
//! **What makes a token known.** A register holds a *token of size `n`* if
//! it is empty (`Erased`) or holds the only reference to a cell of exactly
//! `n` fields. Each way of making one settles that at run time:
//!
//! - `Unpack` keeps the cell only on the path where its count was 1, after
//!   the cell was made to fit the fields named (`Gen::fitted`); on the path
//!   where it was shared the token is empty. (Traced code,
//!   `Options::trace_refcounts`, unpacks in the runtime, which doesn't fit
//!   the cell; but it never relies on a known token, since there the runtime
//!   tests each token before it refills it.)
//! - `DropReuse` keeps the cell only if its count was 1 and it has the
//!   number of fields the instruction gives (`sw_drop_reuse`).
//! - A copy's last parameter is a token of the copy's size, since every
//!   call of it passes one, moved ([`known`] checks each call).
//!
//! It stays so until it is used, because no instruction between reads the
//! register: a second reference to the cell could only come from one that
//! did. [`known`] follows every register that holds a token along every
//! path, and forgets one that anything else reads or writes. So
//! `CtorReuse` on a token it still knows, of the constructor's size, tests
//! only whether it is empty.

use std::collections::{BTreeMap, BTreeSet};

use stitchwort_rt::code::{Code, Instr, MOVE, NO_REG, Ops, Reg};

use crate::n1::{ops, successors};

/// A token register's state; a register not followed holds anything.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum State {
    /// `Erased`: a token of every size.
    Empty,
    Of(u32),
}

type Held = BTreeMap<Reg, State>;

/// The `CtorReuse`s of a body whose token is known to be one of their
/// constructor's size. The body's last parameter is a token of size
/// `passed`, if it is a copy's. `takes` gives the size of the token a global
/// takes last, if it is a copy. An error is a call of a copy that isn't
/// passed a token of its size, which the copy's code relies on, or another
/// use of one.
pub fn known(
    code: &Code,
    passed: Option<u32>,
    takes: &dyn Fn(u32) -> Option<u32>,
) -> Result<BTreeSet<usize>, String> {
    let n = code.instrs.len();
    let mut found = BTreeSet::new();
    // Only a jump's target needs its state kept until it is reached.
    let mut waiting: BTreeMap<usize, Held> = BTreeMap::new();
    let start = passed.map(|size| (code.params - 1, State::Of(size)));
    waiting.insert(0, start.into_iter().collect());
    for pc in 0..n {
        let Some(mut held) = waiting.remove(&pc) else {
            continue;
        };
        step(code, pc, &mut held, takes, &mut found)?;
        for next in successors(code, pc) {
            if next <= pc {
                return Err(format!("instruction {pc} jumps back"));
            }
            match waiting.get_mut(&next) {
                Some(there) => meet(there, &held),
                None => {
                    waiting.insert(next, held.clone());
                }
            }
        }
    }
    Ok(found)
}

/// What holds whichever way an instruction is reached.
fn meet(a: &mut Held, b: &Held) {
    a.retain(|r, s| match (*s, b.get(r)) {
        (_, None) => false,
        (s, Some(t)) if s == *t => true,
        (State::Empty, Some(t)) => {
            *s = *t;
            true
        }
        (_, Some(State::Empty)) => true,
        _ => false,
    });
}

fn step(
    code: &Code,
    pc: usize,
    held: &mut Held,
    takes: &dyn Fn(u32) -> Option<u32>,
    found: &mut BTreeSet<usize>,
) -> Result<(), String> {
    let instr = code.instrs[pc];
    let fits = |held: &Held, r: Reg, size: u32| {
        matches!(held.get(&r), Some(State::Empty)) || held.get(&r) == Some(&State::Of(size))
    };
    let mut used = None;
    match instr {
        Instr::CtorReuse { args, token, .. } => {
            if fits(held, token, args.len) {
                found.insert(pc);
            }
            used = Some(token);
        }
        Instr::Call { g, args, .. } | Instr::TailCall { g, args } => {
            if let Some(size) = takes(g) {
                let args = ops(code, args);
                let last = args.last().copied().unwrap_or(0);
                let times = args.iter().filter(|r| **r & !MOVE == last & !MOVE);
                if last & MOVE == 0 || times.count() > 1 || !fits(held, last & !MOVE, size) {
                    return Err(format!(
                        "instruction {pc} calls a copy without a token of size {size}"
                    ));
                }
                used = Some(last & !MOVE);
            }
        }
        // As a function value it could be given anything.
        Instr::Global { g, .. } | Instr::Pap { g, .. } if takes(g).is_some() => {
            return Err(format!("instruction {pc} makes a value of a copy"));
        }
        // Any other register would only make the map larger: a body may drop
        // thousands, and the map is copied at each instruction.
        Instr::Drop { reg } if held.contains_key(&reg) => used = Some(reg),
        _ => {}
    }
    touched(code, instr, &mut |r| {
        held.remove(&r);
    });
    if let Some(token) = used {
        held.insert(token, State::Empty);
    }
    match instr {
        Instr::Unpack { fields, token, .. } if token != NO_REG => {
            held.insert(token, State::Of(fields.len / 2));
        }
        Instr::DropReuse { token, size, .. } => {
            held.insert(token, State::Of(size));
        }
        // A result written over the token it used.
        Instr::CtorReuse { dst, .. } | Instr::Call { dst, .. } if used == Some(dst) => {
            held.remove(&dst);
        }
        _ => {}
    }
    Ok(())
}

/// Every register an instruction reads or writes.
fn touched(code: &Code, instr: Instr, f: &mut dyn FnMut(Reg)) {
    let mut each = |regs: &[Reg], o: Option<Ops>| {
        for r in regs {
            if *r != NO_REG {
                f(r & !MOVE);
            }
        }
        for r in o.map_or(&[][..], |o| ops(code, o)) {
            f(r & !MOVE);
        }
    };
    // No wildcard: a new instruction must say what it touches.
    match instr {
        Instr::Move { dst, src }
        | Instr::Take { dst, src }
        | Instr::Field { dst, src, .. }
        | Instr::Peek { dst, src, .. }
        | Instr::Lend { dst, src }
        | Instr::NatPred { dst, src }
        | Instr::IntOfNat { dst, src }
        | Instr::IntNegSucc { dst, src }
        | Instr::TextChars { dst, src } => each(&[dst, src], None),
        Instr::DropReuse { src, token, .. } => each(&[src, token], None),
        Instr::Drop { reg } | Instr::Forget { reg } | Instr::Own { reg } => each(&[reg], None),
        Instr::Const { dst, .. }
        | Instr::Captured { dst, .. }
        | Instr::Global { dst, .. }
        | Instr::StaticClosure { dst, .. } => each(&[dst], None),
        Instr::Call { dst, args, .. }
        | Instr::Prim { dst, args, .. }
        | Instr::Pap { dst, args, .. }
        | Instr::Closure { dst, args, .. }
        | Instr::Ctor { dst, args, .. } => each(&[dst], Some(args)),
        Instr::CtorReuse {
            dst, args, token, ..
        } => each(&[dst, token], Some(args)),
        Instr::Apply { dst, f, args } => each(&[dst, f], Some(args)),
        Instr::TailApply { f, args } => each(&[f], Some(args)),
        Instr::TailCall { args, .. } | Instr::TailPrim { args, .. } | Instr::Test { args, .. } => {
            each(&[], Some(args))
        }
        Instr::Unpack { src, fields, token } => {
            each(&[src, token], None);
            for p in ops(code, fields).as_chunks::<2>().0 {
                each(&[p[1]], None);
            }
        }
        Instr::Switch { src, .. }
        | Instr::NatCase { src, .. }
        | Instr::IntCase { src, .. }
        | Instr::NumSwitch { src, .. }
        | Instr::Return { src } => each(&[src], None),
        Instr::JumpIfFalse { cond, .. } => each(&[cond], None),
        Instr::Jump { .. } | Instr::Unreachable => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A body of `instrs` whose operands are all of `ops`, with six
    /// registers, the first two its parameters.
    fn body(instrs: Vec<Instr>, ops: Vec<Reg>, tables: Vec<Box<[u32]>>) -> Code {
        Code {
            instrs,
            ops,
            tables,
            num_tables: Vec::new(),
            regs: 6,
            params: 2,
            borrowed: Box::default(),
        }
    }

    const TWO: Ops = Ops { start: 0, len: 2 };
    /// Fields 0 and 1 to registers 2 and 3.
    const FIELDS: Ops = Ops { start: 2, len: 4 };

    fn operands() -> Vec<Reg> {
        vec![2 | MOVE, 3 | MOVE, 0, 2, 1, 3, 4]
    }

    fn unpack() -> Instr {
        Instr::Unpack {
            src: 0,
            fields: FIELDS,
            token: 4,
        }
    }

    fn refill(args: Ops) -> Instr {
        Instr::CtorReuse {
            dst: 5,
            tag: 0,
            args,
            token: 4,
        }
    }

    fn known(code: &Code, passed: Option<u32>) -> Vec<usize> {
        let known = super::known(code, passed, &|_| None).expect("no copies called");
        known.into_iter().collect()
    }

    /// `unpack`, then `between`, then a constructor of two fields.
    fn known_after(between: &[Instr]) -> bool {
        let mut instrs = vec![unpack()];
        instrs.extend(between);
        instrs.extend([refill(TWO), Instr::Return { src: 5 }]);
        !known(&body(instrs, operands(), Vec::new()), None).is_empty()
    }

    #[test]
    fn a_token_is_known_until_something_reads_or_writes_it() {
        assert!(known_after(&[]));
        assert!(known_after(&[Instr::Const { dst: 5, k: 0 }]));
        // Dropped, it is empty.
        assert!(known_after(&[Instr::Drop { reg: 4 }]));
        // Read: the cell may be shared, or lent.
        assert!(!known_after(&[Instr::Move { dst: 1, src: 4 }]));
        assert!(!known_after(&[Instr::Lend { dst: 1, src: 4 }]));
        let args = Ops { start: 6, len: 1 };
        assert!(!known_after(&[Instr::Ctor {
            dst: 5,
            tag: 0,
            args
        }]));
        // Written: it may hold anything.
        assert!(!known_after(&[Instr::Const { dst: 4, k: 0 }]));
    }

    #[test]
    fn a_token_is_known_for_its_own_size_only() {
        let one = Ops { start: 0, len: 1 };
        let code = body(
            vec![unpack(), refill(one), Instr::Return { src: 5 }],
            operands(),
            Vec::new(),
        );
        assert_eq!(known(&code, None), []);
        let whole = |size| {
            let keep = Instr::DropReuse {
                src: 0,
                token: 4,
                size,
            };
            let code = vec![keep, refill(TWO), Instr::Return { src: 5 }];
            known(&body(code, operands(), Vec::new()), None)
        };
        assert_eq!(whole(2), [1]);
        assert_eq!(whole(3), []);
    }

    /// Two ways to the constructor: known only if each leaves a token of
    /// its size, or none.
    #[test]
    fn a_token_is_known_only_on_every_path() {
        let paths = |other: Instr| {
            let code = vec![
                Instr::Switch { src: 1, table: 0 },
                unpack(),
                Instr::Jump { target: 4 },
                other,
                refill(TWO),
                Instr::Return { src: 5 },
            ];
            known(&body(code, operands(), vec![Box::new([1, 3])]), None)
        };
        let keep = |size| Instr::DropReuse {
            src: 0,
            token: 4,
            size,
        };
        assert_eq!(paths(keep(2)), [4]);
        assert_eq!(paths(keep(3)), []);
        assert_eq!(paths(Instr::Const { dst: 4, k: 0 }), []);
        // Dropped on one path only.
        let code = vec![
            unpack(),
            Instr::JumpIfFalse { cond: 1, target: 3 },
            Instr::Drop { reg: 4 },
            refill(TWO),
            Instr::Return { src: 5 },
        ];
        assert_eq!(known(&body(code, operands(), Vec::new()), None), [3]);
    }

    /// A copy relies on its last argument, so a call that doesn't pass it a
    /// token of its size is refused.
    #[test]
    fn a_copy_is_always_given_a_token() {
        let call = |last: Reg, size: u32| {
            let mut ops = operands();
            ops.extend([2 | MOVE, last]);
            let args = Ops { start: 7, len: 2 };
            let code = body(vec![unpack(), Instr::TailCall { g: 9, args }], ops, vec![]);
            super::known(&code, None, &|g| (g == 9).then_some(size)).is_ok()
        };
        assert!(call(4 | MOVE, 2));
        assert!(!call(4, 2), "kept as well as passed");
        assert!(!call(4 | MOVE, 3), "another size");
        assert!(!call(3 | MOVE, 2), "a field");
        let twice = Ops { start: 6, len: 2 };
        let mut ops = operands();
        ops.push(4 | MOVE);
        let twice = Instr::TailCall { g: 9, args: twice };
        for instr in [twice, Instr::Global { dst: 5, g: 9 }] {
            let code = body(
                vec![unpack(), instr, Instr::Unreachable],
                ops.clone(),
                vec![],
            );
            assert!(
                super::known(&code, None, &|_| Some(2)).is_err(),
                "{instr:?}"
            );
        }
        // In the copy, its last parameter is one.
        let refill = Instr::CtorReuse {
            dst: 5,
            tag: 0,
            args: TWO,
            token: 1,
        };
        let code = body(vec![refill, Instr::Return { src: 5 }], operands(), vec![]);
        assert_eq!(known(&code, Some(2)), [0]);
        assert_eq!(known(&code, Some(3)), []);
        assert_eq!(known(&code, None), []);
    }
}
