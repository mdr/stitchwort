//! Lending copies: borrowing decided by the caller, not once for all.
//!
//! Whether a parameter is borrowed ([`crate::borrow`]) is one decision for
//! every caller, and a caller that hands over its own reference, at the
//! value's last use, makes the parameter owned: the function then frees the
//! value as it goes, and may be called in tail position. A caller that keeps
//! the value pays for that. It counts a reference for the call, and the
//! function, finding every cell it takes apart shared, counts one for each
//! field. So one call that hands over its tree, however seldom it runs, had
//! every lookup in a loop count references at every node (SW-7518).
//!
//! This pass gives such a function a second body, `f[lend]`, that borrows
//! what `f` owns. The callers are then sorted one by one: a call that hands
//! over nothing the copy borrows calls the copy, any other calls `f`, which
//! owns what it would if there were no copy.
//!
//! - **Which parameters.** Those that are owned only because of callers (not
//!   because `f` reuses the cell, say: [`by_callers`]), and that `f` takes
//!   apart, itself or in a function it passes them to
//!   ([`borrow::taken_apart`]). Lending any other would save one count a
//!   call, and a number handed over beside a tree that is lent would send the
//!   call to `f`.
//! - **Which functions.** Those where some call lends, that is, where the
//!   copy is called from a body that isn't a copy, or from a copy so called;
//!   and where the copy does borrow more. The inference itself is run with a
//!   copy of every candidate, and those not wanted are dropped, until none
//!   is. Capped as reuse's copies are ([`crate::reuse`]), but apart from them
//!   and after, so a program that reaches both caps grows by a quarter and then
//!   by a quarter of that, 56% in all. One cap for both would leave a program
//!   with many reuse copies none that lend.
//! - **Not copied:** a copy that takes a reuse token. A function that has
//!   such copies can have a lending one too.
//! - **Which calls.** Not decided here. A copy is an exact clone, which nothing in
//!   the IR names; [`borrow::apply`] infers again with the copies this pass
//!   left and chooses for each call.
//!
//! **Soundness.** A copy is a function like any other to the inference, the
//! rewrite and the check, so every rule for who drops what is the one that
//! held before. What is new is only which of two functions a call names, and
//! they have the same code, so results, steps and frames don't depend on it:
//!
//! 1. The callee's flags are read once the calls have been changed, by the
//!    caller's rewrite, by the check and by native code alike. No caller
//!    follows one body's flags and calls the other.
//! 2. A call is only ever moved from the copy to the original while the
//!    inference runs, and flags only from borrowed to owned, so it ends, with
//!    every call seen under its final choice.
//! 3. A call that is the last use of an owned value never lends that value to
//!    the copy, even if the value had another holder when it was read: that
//!    one may be gone.
//! 4. The flags start from those found with no copies
//!    ([`borrow::infer_lending`]), so no function, `f` or copy, borrows a
//!    parameter it would own if there were no copies, except the copy at the
//!    parameters it is there to lend. With 3, what the copies borrow and `f`
//!    alone would not is only what a caller goes on holding: no tail call is
//!    lost, no value that `f` would have freed as it went, or changed in place,
//!    is held until `f` returns, and peak memory doesn't rise.

use stitchwort_core::collections::{HashMap, HashSet};

use crate::borrow::{self, Func, Inference, Lender, Reason};
use crate::code::{Code, Instr};
use crate::ir::{Global, GlobalId, GlobalKind, Program, Reuse};
use crate::opt::size;
use crate::reuse::{MAX_COPIES, MAX_GROWTH, MIN_GROWTH, program_size};

/// What a lending copy's name adds to its original's.
pub const MARK: &str = "[lend]";

/// Makes the lending copies of `program`'s functions: how many.
pub fn apply(program: &mut Program) -> usize {
    let made = plan(program);
    let count = made.len();
    for (g, params) in made {
        let global = &program.globals[g as usize];
        let GlobalKind::Function {
            params: arity,
            body,
        } = &global.kind
        else {
            unreachable!("only functions are copied");
        };
        let copy = Global {
            name: format!("{}{MARK}", global.name).into(),
            def: global.def,
            kind: GlobalKind::Function {
                params: *arity,
                body: body.clone(),
            },
            reuse: Reuse::Lends {
                of: GlobalId(g),
                params,
            },
        };
        program.globals.push(copy);
    }
    count
}

/// Whether the parameter is owned because of what some callers do, not
/// because of what the function does with it.
fn by_callers(why: Reason) -> bool {
    !matches!(why, Reason::Reused | Reason::Merge | Reason::Fixed)
}

/// The functions worth a copy, and the parameters each copy borrows.
fn plan(program: &Program) -> Vec<(u32, Vec<u32>)> {
    let image = crate::code::compile_owning(program);
    #[cfg(feature = "apply-sites")]
    crate::apply_sites::forget_codes();
    let plain: Vec<bool> = image.pool.iter().map(|v| !v.owns()).collect();
    let (funcs, others) = borrow::bodies(program, &image, &plain);
    let others: Vec<&Code> = others.iter().map(|c| &image.codes[*c as usize]).collect();
    let n = funcs.len();
    let alone = borrow::infer(&funcs, &others, &plain);
    let apart = borrow::taken_apart(&funcs);
    let mut chosen: Vec<(u32, Vec<u32>)> = (0..n)
        .filter(|g| matches!(program.globals[*g].reuse, Reuse::None | Reuse::Copies(_)))
        .filter_map(|g| {
            let lends: Vec<u32> = (0..alone.reason[g].len())
                .filter(|p| apart[g][*p] && alone.reason[g][*p].is_some_and(by_callers))
                .map(|p| p as u32)
                .collect();
            (!lends.is_empty()).then_some((g as u32, lends))
        })
        .collect();
    let budget = (program_size(program) * MAX_GROWTH / 100).max(MIN_GROWTH);
    loop {
        let before = chosen.len();
        let copies: HashMap<u32, Lender> = (chosen.iter().zip(n as u32..))
            .map(|((g, lends), copy)| {
                let lends = lends.clone();
                (*g, Lender { copy, lends })
            })
            .collect();
        let mut all = funcs.clone();
        all.extend(chosen.iter().map(|(g, _)| {
            let f = funcs[*g as usize].as_ref().expect("a function");
            Some(Func {
                value_used: false,
                ..*f
            })
        }));
        let found = borrow::infer_lending(&all, &others, &plain, &copies, &alone);
        let called = called(&all, &others, n, &copies, &found);
        chosen.retain(|(g, lends)| {
            let c = copies[g].copy;
            let more = lends.iter().any(|p| {
                found.borrowed[c as usize][*p as usize] && !found.borrowed[*g as usize][*p as usize]
            });
            more && called.contains(&c)
        });
        if chosen.len() < before {
            continue;
        }
        let mut added = 0;
        let fit = (chosen.iter().take(MAX_COPIES))
            .take_while(|(g, _)| {
                if let GlobalKind::Function { body, .. } = &program.globals[*g as usize].kind {
                    added += size(&body.expr);
                }
                added <= budget
            })
            .count();
        if fit == chosen.len() {
            return chosen;
        }
        chosen.truncate(fit);
    }
}

/// The copies (numbered from `n`) called from the bodies that aren't copies,
/// or from one so called.
fn called(
    funcs: &[Option<Func>],
    others: &[&Code],
    n: usize,
    copies: &HashMap<u32, Lender>,
    found: &Inference,
) -> HashSet<u32> {
    let from = |me: usize, code: &Code| -> Vec<u32> {
        (code.instrs.iter().enumerate())
            .filter_map(|(pc, i)| match i {
                Instr::Call { g, .. } | Instr::TailCall { g, .. }
                    if !found.refused.contains(&(me as u32, pc as u32)) =>
                {
                    copies.get(g).map(|to| to.copy)
                }
                _ => None,
            })
            .collect()
    };
    let mut work: Vec<u32> = Vec::new();
    for (g, f) in funcs[..n].iter().enumerate() {
        if let Some(f) = f {
            work.extend(from(g, f.code));
        }
    }
    for (k, code) in others.iter().enumerate() {
        work.extend(from(funcs.len() + k, code));
    }
    let mut seen = HashSet::default();
    while let Some(c) = work.pop() {
        if seen.insert(c) {
            let f = funcs[c as usize].as_ref().expect("a copy");
            work.extend(from(c as usize, f.code));
        }
    }
    seen
}
