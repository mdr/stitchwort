//! Drops the globals nothing reaches, once the passes that add and drop
//! references to them have run.
//!
//! The optimiser leaves behind the copies it made and then didn't use
//! (a specialisation that was rejected, or superseded by a later one), and
//! handler removal and the `{Partial}` twins leave the originals they
//! replaced calls of. Lowering stops compiling them here, by keeping only
//! what the program's entry, the requested definitions and the marker
//! constants reach.
//!
//! A kind of reference this can't follow is kept: every [`Expr`] that
//! names a global, a closure or a [`Reuse`] link is traced, and nothing
//! reached by name from outside the program is dropped (`roots`).
//!
//! Globals are numbered by position, so dropping some renumbers the rest.
//! The one place a global's number is data and not an [`Expr`] is a direct
//! entry's index ([`PrimOp::DirectEntry`]), which lists a place per
//! function by number; it is rewritten to the new numbers.

use std::rc::Rc;

use stitchwort_core::DefId;

use crate::ir::{Expr, Global, GlobalId, GlobalKind, Lit, PrimOp, Program, Reuse};

/// Calls `f` on `e` and every expression in it.
fn each(e: &Expr, f: &mut impl FnMut(&Expr)) {
    crate::trmc::each(e, f);
}

/// Calls `f` on `e` and every expression in it, each after those inside it.
fn each_mut(e: &mut Expr, f: &mut impl FnMut(&mut Expr)) {
    match e {
        Expr::Local(_)
        | Expr::Captured(_)
        | Expr::Global(_)
        | Expr::Erased
        | Expr::Lit(_)
        | Expr::DoneK
        | Expr::Unreachable => {}
        Expr::Call(_, a)
        | Expr::Prim(_, a)
        | Expr::PartialApp(_, a)
        | Expr::Closure(_, a)
        | Expr::Ctor(_, _, a) => a.iter_mut().for_each(|x| each_mut(x, f)),
        Expr::Apply(g, a) => {
            each_mut(g, f);
            a.iter_mut().for_each(|x| each_mut(x, f));
        }
        Expr::Let(_, v, b) => {
            each_mut(v, f);
            each_mut(b, f);
        }
        Expr::Match(x, _, arms) => {
            each_mut(x, f);
            arms.iter_mut().for_each(|a| each_mut(&mut a.body, f));
        }
        Expr::NumSwitch(x, arms, d) => {
            each_mut(x, f);
            arms.iter_mut().for_each(|(_, b)| each_mut(b, f));
            each_mut(d, f);
        }
        Expr::If(c, a, b) => {
            each_mut(c, f);
            each_mut(a, f);
            each_mut(b, f);
        }
    }
    f(e);
}

fn body_of(global: &Global) -> Option<&Expr> {
    match &global.kind {
        GlobalKind::Function { body, .. } | GlobalKind::Constant { body } => Some(&body.expr),
        GlobalKind::Native(_) => None,
    }
}

/// Whether the pass is on: `STITCHWORT_PRUNE=0` turns it off, for
/// comparing sizes and for bisecting.
/// [`with_switch`] overrides it on one thread.
pub fn enabled() -> bool {
    SWITCH
        .get()
        .unwrap_or_else(|| std::env::var_os("STITCHWORT_PRUNE").is_none_or(|v| v != "0"))
}

thread_local! {
    static SWITCH: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

/// Runs `f` with the pass on or off on this thread whatever the
/// environment says: for tests that read the optimiser's copies off the
/// printed IR, which the pass drops once a caller has inlined them.
pub fn with_switch<R>(on: bool, f: impl FnOnce() -> R) -> R {
    let before = SWITCH.replace(Some(on));
    let result = f();
    SWITCH.set(before);
    result
}

/// Removes the globals that the program's entry, `roots` and the marker
/// constants don't reach, directly or through the closures they make.
/// Returns how many it removed.
pub fn apply(program: &mut Program, roots: &[DefId]) -> usize {
    let n = program.globals.len();
    let mut live_global = vec![false; n];
    let mut live_lambda = vec![false; program.lambdas.len()];
    let mut work: Vec<usize> = Vec::new();
    for (g, global) in program.globals.iter().enumerate() {
        if roots.contains(&global.def)
            || global
                .name
                .starts_with(crate::direct::handlers::BUDGET_NAME)
        {
            live_global[g] = true;
            work.push(g);
        }
    }
    // Lambdas to scan, found by the closures made in what is live.
    let mut lambdas: Vec<usize> = Vec::new();
    let found = |e: &Expr,
                 live_global: &mut Vec<bool>,
                 live_lambda: &mut Vec<bool>,
                 work: &mut Vec<usize>,
                 lambdas: &mut Vec<usize>| {
        each(e, &mut |e| match e {
            Expr::Global(g) | Expr::Call(g, _) | Expr::PartialApp(g, _) => {
                let g = g.0 as usize;
                if !live_global[g] {
                    live_global[g] = true;
                    work.push(g);
                }
            }
            Expr::Closure(l, _) => {
                let l = l.0 as usize;
                if !live_lambda[l] {
                    live_lambda[l] = true;
                    lambdas.push(l);
                }
            }
            _ => {}
        });
    };
    found(
        &program.entry.expr,
        &mut live_global,
        &mut live_lambda,
        &mut work,
        &mut lambdas,
    );
    loop {
        if let Some(g) = work.pop() {
            let global = &program.globals[g];
            if let Some(e) = body_of(global) {
                found(
                    e,
                    &mut live_global,
                    &mut live_lambda,
                    &mut work,
                    &mut lambdas,
                );
            }
            // A reuse link is a reference no expression carries.
            let mut linked: Vec<GlobalId> = Vec::new();
            match &global.reuse {
                Reuse::None => {}
                Reuse::Copies(copies) => linked.extend(copies.iter().map(|(_, c)| *c)),
                Reuse::Copy { of, .. } | Reuse::Lends { of, .. } => linked.push(*of),
            }
            for l in linked {
                let l = l.0 as usize;
                if !live_global[l] {
                    live_global[l] = true;
                    work.push(l);
                }
            }
        } else if let Some(l) = lambdas.pop() {
            let e = &program.lambdas[l].body.expr;
            found(
                e,
                &mut live_global,
                &mut live_lambda,
                &mut work,
                &mut lambdas,
            );
        } else {
            break;
        }
    }
    let dropped = live_global.iter().filter(|l| !**l).count();
    if dropped == 0 {
        return 0;
    }
    // The new numbers, in the old order.
    let mut new_of = vec![u32::MAX; n];
    let mut next = 0u32;
    for (g, live) in live_global.iter().enumerate() {
        if *live {
            new_of[g] = next;
            next += 1;
        }
    }
    let renumber = |e: &mut Expr| match e {
        Expr::Global(g) | Expr::Call(g, _) | Expr::PartialApp(g, _) => {
            *g = GlobalId(new_of[g.0 as usize]);
        }
        Expr::Prim(PrimOp::DirectEntry, args) => {
            if let Some(Expr::Lit(Lit::Text(index))) = args.get_mut(1) {
                *index = renumbered_index(index, &live_global);
            }
        }
        _ => {}
    };
    let mut kept = Vec::with_capacity(next as usize);
    for (g, mut global) in std::mem::take(&mut program.globals).into_iter().enumerate() {
        if !live_global[g] {
            continue;
        }
        match &mut global.kind {
            GlobalKind::Function { body, .. } | GlobalKind::Constant { body } => {
                each_mut(&mut body.expr, &mut { renumber });
            }
            GlobalKind::Native(_) => {}
        }
        global.reuse = match global.reuse {
            Reuse::None => Reuse::None,
            Reuse::Copies(copies) => Reuse::Copies(
                copies
                    .into_iter()
                    .map(|(size, c)| (size, GlobalId(new_of[c.0 as usize])))
                    .collect(),
            ),
            Reuse::Copy { of, size } => Reuse::Copy {
                of: GlobalId(new_of[of.0 as usize]),
                size,
            },
            Reuse::Lends { of, params } => Reuse::Lends {
                of: GlobalId(new_of[of.0 as usize]),
                params,
            },
        };
        kept.push(global);
    }
    program.globals = kept;
    for (l, lambda) in program.lambdas.iter_mut().enumerate() {
        if live_lambda[l] {
            each_mut(&mut lambda.body.expr, &mut { renumber });
        } else {
            // No closure of it is made, so its body is never run; it
            // can't name globals that are gone.
            lambda.body.expr = Expr::Unreachable;
        }
    }
    each_mut(&mut program.entry.expr, &mut { renumber });
    dropped
}

/// A direct entry's index with the places of the globals dropped taken out
/// (`crate::direct::handlers::place_in` describes the layout): eight hex
/// digits giving where the functions' part starts, four per lambda, then
/// four per function by its number.
fn renumbered_index(index: &Rc<str>, live_global: &[bool]) -> Rc<str> {
    let bytes = index.as_bytes();
    let Some(functions) = bytes
        .get(..8)
        .and_then(|h| std::str::from_utf8(h).ok())
        .and_then(|h| usize::from_str_radix(h, 16).ok())
    else {
        return index.clone();
    };
    let Some(lambdas) = bytes.get(..functions) else {
        return index.clone();
    };
    let mut out = String::from_utf8_lossy(lambdas).into_owned();
    for (g, live) in live_global.iter().enumerate() {
        let at = functions + g * 4;
        let Some(place) = bytes.get(at..at + 4) else {
            break;
        };
        if *live {
            out.push_str(&String::from_utf8_lossy(place));
        }
    }
    out.into()
}
