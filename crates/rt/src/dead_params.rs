//! Arguments for parameters nothing reads: a call passes [`Expr::Erased`]
//! instead of the variable it was given, so the variable's last use can
//! come earlier.
//!
//! A lifted `match`'s helper takes every variable its kernel body needs,
//! and the kernel body re-creates the `let`s it uses from the variables
//! they were computed from; the run body reads the `let` from a parameter
//! instead (`Elaborator::run_body` in the elaborator), so those variables
//! are passed and never read. One of them may be an array changed before
//! the call: `let told := changed.getOr key 0; let cleared := changed.set
//! key 0; match … | … => … told …` calls the helper with `changed` as well
//! as `told` and `cleared`, so `changed` is still held at the `set`, which
//! copies it, on every step of a loop (SW-6608). Passing `Erased` for it
//! makes the `set` its last use.
//!
//! - **Which parameters.** Those of a global function that its body never
//!   reads, except as a call's argument for a parameter that is also
//!   unread (a loop passing it on to itself): the greatest such set, found
//!   by iterating from "all of them".
//!   A parameter whose slot a `let` or an arm binds again is counted as
//!   read.
//! - **Which arguments.** Only a variable, a constant or a literal is
//!   replaced: evaluating one does nothing but read it. Any other argument
//!   is still evaluated, as it may do more (fail to end, ask for an
//!   operation).
//! - **Captures too.** A closure's captures are treated as a call's
//!   arguments: one its lambda never reads, except to pass on to an unread
//!   parameter or capture, is made `Erased`. A lambda inside a function
//!   whose lifted `match` helpers take every variable in scope captures
//!   them all; without this, a fold's callback in a search held the store
//!   it was folding over, and the store's array was copied at the first
//!   write of every branch (SW-6615).
//! - **Otherwise calls only.** A partial application, or a function value,
//!   still passes what it's given.
//!
//! Nothing a program computes changes: the parameter is never read, so its
//! value is never seen. Steps and frames are the same, since no call is
//! added or removed; only references are dropped earlier.

use crate::ir::{Expr, GlobalKind, Program, Slot};
use crate::trmc::each;

/// Passes `Erased` for every parameter nothing reads, at every call.
pub fn apply(program: &mut Program) {
    let Dead {
        params: dead,
        captures,
    } = unread(program);
    if dead.iter().chain(&captures).all(|d| d.iter().all(|&x| !x)) {
        return;
    }
    let mut erase = |e: &mut Expr| {
        let (unread, args) = match e {
            Expr::Call(g, args) => (&dead[g.0 as usize], args),
            Expr::Closure(l, caps) => (&captures[l.0 as usize], caps),
            _ => return,
        };
        if args.len() == unread.len() {
            for (arg, &unread) in args.iter_mut().zip(unread) {
                if unread && trivial(arg) {
                    *arg = Expr::Erased;
                }
            }
        }
    };
    for global in &mut program.globals {
        if let GlobalKind::Function { body, .. } | GlobalKind::Constant { body } = &mut global.kind
        {
            each_mut(&mut body.expr, &mut erase);
        }
    }
    for lambda in &mut program.lambdas {
        each_mut(&mut lambda.body.expr, &mut erase);
    }
    each_mut(&mut program.entry.expr, &mut erase);
}

/// What nothing reads: for each global, which of its parameters (none for
/// a constant or a native), and for each lambda, which of its captures.
struct Dead {
    params: Vec<Vec<bool>>,
    captures: Vec<Vec<bool>>,
}

fn unread(program: &Program) -> Dead {
    let params: Vec<Vec<bool>> = program
        .globals
        .iter()
        .map(|g| match &g.kind {
            GlobalKind::Function { params, body } => {
                let rebound = bound(&body.expr);
                (0..*params).map(|p| !rebound.contains(&p)).collect()
            }
            _ => Vec::new(),
        })
        .collect();
    let captures = program
        .lambdas
        .iter()
        .map(|l| vec![true; l.captures as usize])
        .collect();
    let mut dead = Dead { params, captures };
    loop {
        let mut changed = false;
        for (i, global) in program.globals.iter().enumerate() {
            let GlobalKind::Function { params, body } = &global.kind else {
                continue;
            };
            let mut read = Read::default();
            reads(&body.expr, *params, &dead, &mut read);
            for p in read.locals {
                if dead.params[i][p as usize] {
                    dead.params[i][p as usize] = false;
                    changed = true;
                }
            }
        }
        for (i, lambda) in program.lambdas.iter().enumerate() {
            let mut read = Read::default();
            reads(&lambda.body.expr, 0, &dead, &mut read);
            for c in read.captured {
                if let Some(d) = dead.captures[i].get_mut(c as usize)
                    && *d
                {
                    *d = false;
                    changed = true;
                }
            }
        }
        if !changed {
            return dead;
        }
    }
}

/// The parameters (slots below a bound) and captures an expression reads.
#[derive(Default)]
struct Read {
    locals: Vec<Slot>,
    captured: Vec<u32>,
}

/// Adds to `read` the parameters (slots below `params`) and the captures
/// that `e` reads, other than as an argument passed on to a parameter or
/// capture `dead` says is unread.
fn reads(e: &Expr, params: u32, dead: &Dead, read: &mut Read) {
    let passing = |unread: &[bool], args: &[Expr], read: &mut Read| {
        for (j, arg) in args.iter().enumerate() {
            let passed_on = args.len() == unread.len() && unread[j];
            if !(passed_on && matches!(arg, Expr::Local(_) | Expr::Captured(_))) {
                reads(arg, params, dead, read);
            }
        }
    };
    match e {
        Expr::Local(s) => {
            if *s < params {
                read.locals.push(*s);
            }
        }
        Expr::Captured(c) => read.captured.push(*c),
        Expr::Call(g, args) => passing(&dead.params[g.0 as usize], args, read),
        Expr::Closure(l, caps) => passing(&dead.captures[l.0 as usize], caps, read),
        _ => children(e, &mut |c| reads(c, params, dead, read)),
    }
}

/// The slots `e` binds: by a `let`, or as an arm's field.
fn bound(e: &Expr) -> Vec<Slot> {
    let mut out = Vec::new();
    each(e, &mut |e| match e {
        Expr::Let(s, _, _) => out.push(*s),
        Expr::Match(_, _, arms) => {
            out.extend(arms.iter().flat_map(|a| a.fields.iter().map(|f| f.1)))
        }
        _ => {}
    });
    out
}

/// An argument whose evaluation only reads a value.
fn trivial(e: &Expr) -> bool {
    matches!(
        e,
        Expr::Local(_) | Expr::Captured(_) | Expr::Global(_) | Expr::Lit(_) | Expr::Erased
    )
}

/// Calls `f` on each expression directly inside `e`.
fn children(e: &Expr, f: &mut impl FnMut(&Expr)) {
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
        | Expr::Ctor(_, _, a) => a.iter().for_each(f),
        Expr::Apply(g, a) => {
            f(g);
            a.iter().for_each(f);
        }
        Expr::Let(_, v, b) => {
            f(v);
            f(b);
        }
        Expr::Match(x, _, arms) => {
            f(x);
            arms.iter().for_each(|a| f(&a.body));
        }
        Expr::NumSwitch(x, arms, d) => {
            f(x);
            arms.iter().for_each(|(_, b)| f(b));
            f(d);
        }
        Expr::If(c, a, b) => {
            f(c);
            f(a);
            f(b);
        }
    }
}

/// Calls `f` on `e` and every expression in it, each after those inside
/// it.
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
