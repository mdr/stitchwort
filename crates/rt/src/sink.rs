//! Values built in the branches that read them.
//!
//! `let x = v; … if c then f x else e`, where `v` only allocates (a closure,
//! a partial application or a constructor), becomes
//! `… if c then (let x = v; f x) else e`: the other branch neither builds
//! nor frees `v`. Programs write this (`let same := { … }` before a test),
//! and the optimiser makes it: pushing a `bind` into the branches of
//! `if … then print else ()` names the continuation first, so as not to
//! copy it, and then only the branch that prints still reads the name.
//!
//! - **Which `let`s.** The value's parts are variables, constants or such
//!   values themselves (a literal list). Never a call or arithmetic: moving
//!   one may keep an array alive past a change to it, which then copies.
//! - **Where to.** Down through other `let`s, into the body or the value,
//!   whichever alone reads `x` (a handler twin's branches are often the
//!   value of a step), to a branch that doesn't test `x` and has an arm that
//!   doesn't read it (an impossible arm doesn't count); then a copy at the
//!   head of each arm that does, and on down from there. If every arm reads
//!   `x`, it stays: moving it would only copy code. Never into a lambda,
//!   which may run many times.
//! - **Not out of an emptied cell.** A constructor in a `match` arm that took
//!   apart a cell of as many fields, with no branch between, stays: it fills
//!   that cell ([`crate::code`], "Moves and reuse"), which is cheaper than
//!   carrying the cell to a later arm, or freeing it there.
//! - **Nothing is held longer.** What `v` captures was held from the outer
//!   `let` on, so no array gains a second holder; in the arms that don't
//!   read `x` it loses one.
//! - **Slots.** Everything between the `let` and the arm, and what the arm
//!   binds, was in the scope of `x`, and so has another slot than `x`'s and
//!   than those `v` reads ([`Program::validate`]). Copies in two arms share
//!   `x`'s slot, as sibling scopes do. So nothing is renamed.
//!
//! Runs after [`crate::direct`], whose twins have such `let`s of their own,
//! and after [`crate::opt::share_closed_data`], since a value it made a
//! constant isn't built at all; before [`crate::trmc`] and [`crate::reuse`],
//! which look at the constructors each branch builds. It moves no call, so
//! code that may run forever is safe with it. A constant in `v` is computed
//! when it is first read, though, and that may now be later or never: an open
//! goal among `v`'s parts stops only a run that reaches the arm.

use crate::ir::{Arm, Expr, GlobalKind, MatchKind, Program, Slot, TypeInfo};
use crate::opt::{MAX_NESTING, children_mut, nesting, reads, trivial};

pub fn apply(program: &mut Program) {
    let types = &program.types;
    for global in &mut program.globals {
        if let GlobalKind::Function { body, .. } = &mut global.kind {
            within(&mut body.expr, types);
        }
    }
    for lambda in &mut program.lambdas {
        within(&mut lambda.body.expr, types);
    }
}

/// [`walk`], unless `e` is nested too deeply to recurse into.
fn within(e: &mut Expr, types: &[TypeInfo]) {
    if nesting(e) <= MAX_NESTING {
        walk(e, 0, types);
    }
}

/// Inner `let`s first: once `y = [x]` is in its arm, `x` may follow.
/// `emptied` is how many fields the cell has that the arm `e` is in took
/// apart, 0 if `e` is in none.
fn walk(e: &mut Expr, emptied: usize, types: &[TypeInfo]) {
    match e {
        Expr::Match(x, kind, arms) => {
            walk(x, emptied, types);
            for arm in arms {
                let emptied = match kind {
                    MatchKind::Data(t) => types[t.0 as usize].ctors[arm.ctor as usize].fields.len(),
                    _ => 0,
                };
                walk(&mut arm.body, emptied, types);
            }
        }
        Expr::If(c, t, f) => {
            walk(c, emptied, types);
            walk(t, 0, types);
            walk(f, 0, types);
        }
        Expr::NumSwitch(x, arms, d) => {
            walk(x, emptied, types);
            for (_, body) in arms {
                walk(body, 0, types);
            }
            walk(d, 0, types);
        }
        _ => {
            for child in children_mut(e) {
                walk(child, emptied, types);
            }
        }
    }
    if let Expr::Let(x, value, body) = e
        && allocates(value)
        && !matches!(&**value, Expr::Ctor(_, _, parts) if parts.len() == emptied)
        && let Some(arms) = arms_to_sink_to(body, *x)
    {
        for arm in arms {
            place(arm, *x, value);
        }
        *e = std::mem::replace(&mut **body, Expr::Erased);
    }
}

/// Binds `x` to `value` in `e`, as far down as it goes.
fn place(e: &mut Expr, x: Slot, value: &Expr) {
    if let Some(arms) = arms_to_sink_to(e, x) {
        for arm in arms {
            place(arm, x, value);
        }
        return;
    }
    let body = std::mem::replace(e, Expr::Erased);
    *e = Expr::Let(x, Box::new(value.clone()), Box::new(body));
}

/// The arms that read `x` of the first branch in `e`, if `x`'s `let` can move
/// there and another arm doesn't read it.
fn arms_to_sink_to(e: &mut Expr, x: Slot) -> Option<Vec<&mut Expr>> {
    let (scrutinee, arms): (&Expr, Vec<&mut Expr>) = match e {
        Expr::Let(_, value, body) => {
            // The body is only searched for `x` once, not at each `let` on
            // the way down: a chain of them may be hundreds long.
            return if reads(value, x) == 0 {
                arms_to_sink_to(body, x)
            } else if reads(body, x) == 0 {
                arms_to_sink_to(value, x)
            } else {
                None
            };
        }
        Expr::If(c, t, f) => (&**c, vec![&mut **t, &mut **f]),
        Expr::Match(c, _, arms) => (&**c, arms.iter_mut().map(|Arm { body, .. }| body).collect()),
        Expr::NumSwitch(c, arms, d) => {
            let arms = arms.iter_mut().map(|(_, body)| body);
            (&**c, arms.chain(std::iter::once(&mut **d)).collect())
        }
        _ => return None,
    };
    if reads(scrutinee, x) > 0 {
        return None;
    }
    let (reading, others): (Vec<_>, Vec<_>) = arms.into_iter().partition(|arm| reads(arm, x) > 0);
    let spared = others.iter().any(|arm| !matches!(arm, Expr::Unreachable));
    (spared && !reading.is_empty()).then_some(reading)
}

/// Whether `e` builds a closure, partial application or constructor, from
/// variables, constants and other such values.
fn allocates(e: &Expr) -> bool {
    match e {
        Expr::Closure(_, parts) | Expr::PartialApp(_, parts) => parts.iter().all(part),
        Expr::Ctor(_, _, parts) => !parts.is_empty() && parts.iter().all(part),
        _ => false,
    }
}

fn part(e: &Expr) -> bool {
    trivial(e) || allocates(e)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{Body, CtorInfo, Global, GlobalId, Lambda, LambdaId, Lit, Reuse, TypeId};
    use stitchwort_core::{DataId, DefId};

    const X: Slot = 5;

    fn x() -> Expr {
        Expr::Local(X)
    }

    /// `let x = λ0[a]; body`, `a` a parameter.
    fn bound(body: Expr) -> Expr {
        let value = Expr::Closure(LambdaId(0), vec![Expr::Local(0)]);
        Expr::Let(X, Box::new(value), Box::new(body))
    }

    fn call(args: Vec<Expr>) -> Expr {
        Expr::Call(GlobalId(0), args)
    }

    fn other() -> Expr {
        call(vec![Expr::Local(1)])
    }

    fn iff(c: Expr, t: Expr, f: Expr) -> Expr {
        Expr::If(Box::new(c), Box::new(t), Box::new(f))
    }

    fn switch(arms: Vec<Expr>, d: Expr) -> Expr {
        let arms = (0u32..).zip(arms).map(|(n, e)| (n.into(), e)).collect();
        Expr::NumSwitch(Box::new(Expr::Local(2)), arms, Box::new(d))
    }

    /// A type of a constructor without fields and one with two.
    fn option() -> TypeInfo {
        let ctor = |name: &str, fields: usize| CtorInfo {
            name: name.into(),
            fields: vec!["field".into(); fields],
            #[cfg(feature = "value-census")]
            enum_fields: vec![false; fields],
        };
        TypeInfo {
            data: DataId(0),
            name: "Option".into(),
            record: false,
            ctors: vec![ctor("c0", 0), ctor("c1", 2)],
        }
    }

    /// `match p | c0 => first | c1 s7 => second`, `p` a parameter.
    fn matching(scrutinee: Expr, first: Expr, second: Expr) -> Expr {
        let arm = |ctor, fields, body| Arm { ctor, fields, body };
        let arms = vec![arm(0, vec![], first), arm(1, vec![(0, 7)], second)];
        Expr::Match(Box::new(scrutinee), MatchKind::Data(TypeId(0)), arms)
    }

    fn becomes(before: Expr, after: Expr) {
        let mut e = before;
        within(&mut e, &[option()]);
        assert_eq!(format!("{e:#?}"), format!("{after:#?}"));
    }

    fn unchanged(e: Expr) {
        becomes(e.clone(), e);
    }

    #[test]
    fn read_in_one_arm() {
        let test = || Expr::Local(1);
        becomes(
            bound(iff(test(), call(vec![x()]), other())),
            iff(test(), bound(call(vec![x()])), other()),
        );
    }

    #[test]
    fn read_in_two_arms_of_three() {
        becomes(
            bound(switch(vec![call(vec![x()]), other()], x())),
            switch(vec![bound(call(vec![x()])), other()], bound(x())),
        );
    }

    #[test]
    fn read_in_every_arm_stays() {
        unchanged(bound(switch(vec![call(vec![x()]), x()], x())));
        // An impossible arm saves nothing.
        unchanged(bound(iff(Expr::Local(1), x(), Expr::Unreachable)));
    }

    #[test]
    fn read_in_a_nested_branch() {
        // Past a `let` that doesn't read it, then down three branches.
        let nest = |inner: Expr| {
            let inner = Expr::Let(7, Box::new(other()), Box::new(inner));
            let tree = iff(
                Expr::Local(1),
                other(),
                switch(vec![other(), inner], other()),
            );
            Expr::Let(6, Box::new(other()), Box::new(tree))
        };
        becomes(
            bound(nest(iff(Expr::Local(6), call(vec![x()]), other()))),
            nest(iff(Expr::Local(6), bound(call(vec![x()])), other())),
        );
    }

    #[test]
    fn read_in_an_arm_that_binds_fields() {
        let p = || Expr::Local(1);
        let read = || call(vec![x(), Expr::Local(7)]);
        becomes(
            bound(matching(p(), other(), read())),
            matching(p(), other(), bound(read())),
        );
        // The match itself reads it.
        unchanged(bound(matching(x(), other(), read())));
        unchanged(bound(matching(call(vec![x()]), other(), read())));
    }

    #[test]
    fn a_constructor_that_can_fill_the_emptied_cell_stays() {
        let of = |parts: usize, body| {
            let value = Expr::Ctor(TypeId(0), 1, vec![Expr::Local(0); parts]);
            Expr::Let(X, Box::new(value), Box::new(body))
        };
        let branch = |arm| iff(Expr::Local(7), arm, other());
        let arm = |body| matching(Expr::Local(1), other(), body);
        // As a call's argument, too: nothing decides whether it is built.
        unchanged(arm(of(2, branch(x()))));
        unchanged(arm(call(vec![of(2, branch(x()))])));
        // Another size, another kind of value, or a branch between.
        becomes(arm(of(3, branch(x()))), arm(branch(of(3, x()))));
        becomes(arm(bound(branch(x()))), arm(branch(bound(x()))));
        becomes(
            arm(branch(of(2, branch(x())))),
            arm(branch(branch(of(2, x())))),
        );
    }

    #[test]
    fn a_partial_application_moves() {
        let pap = |body| {
            let value = Expr::PartialApp(GlobalId(2), vec![Expr::Local(0)]);
            Expr::Let(X, Box::new(value), Box::new(body))
        };
        becomes(
            pap(iff(Expr::Local(1), x(), other())),
            iff(Expr::Local(1), pap(x()), other()),
        );
    }

    #[test]
    fn functions_and_lambdas_are_changed_and_constants_are_not() {
        let before = || bound(iff(Expr::Local(1), x(), other()));
        let after = iff(Expr::Local(1), bound(x()), other());
        let body = || Body {
            frame: 8,
            expr: before(),
        };
        let global = |name: &str, kind| Global {
            name: name.into(),
            def: DefId(0),
            kind,
            reuse: Reuse::None,
        };
        let mut program = crate::opt::tests::program(vec![
            global(
                "f",
                GlobalKind::Function {
                    params: 3,
                    body: body(),
                },
            ),
            global("c", GlobalKind::Constant { body: body() }),
        ]);
        program.lambdas.push(Lambda {
            params: 3,
            captures: 0,
            body: body(),
            dispatch: false,
            origin: None,
        });
        apply(&mut program);
        let same = |e: &Expr, f: &Expr| assert_eq!(format!("{e:#?}"), format!("{f:#?}"));
        same(&program.lambdas[0].body.expr, &after);
        for (global, wanted) in program.globals.iter().zip([after, before()]) {
            match &global.kind {
                GlobalKind::Function { body, .. } | GlobalKind::Constant { body } => {
                    same(&body.expr, &wanted);
                }
                GlobalKind::Native(_) => unreachable!("not made here"),
            }
        }
    }

    #[test]
    fn read_in_a_branch_that_is_another_value() {
        let step = |arm| {
            let value = iff(Expr::Local(1), arm, other());
            Expr::Let(6, Box::new(value), Box::new(call(vec![Expr::Local(6)])))
        };
        becomes(bound(step(call(vec![x()]))), step(bound(call(vec![x()]))));
        // The code after it reads it as well.
        let value = iff(Expr::Local(1), x(), other());
        unchanged(bound(Expr::Let(
            6,
            Box::new(value),
            Box::new(call(vec![x()])),
        )));
    }

    #[test]
    fn read_before_the_branch_stays() {
        unchanged(bound(iff(call(vec![x()]), x(), other())));
        let branch = iff(Expr::Local(1), x(), other());
        let read = Expr::Let(6, Box::new(call(vec![x()])), Box::new(branch));
        unchanged(bound(read));
    }

    #[test]
    fn a_lambda_that_captures_it_reads_it_where_it_is_made() {
        let lambda = || Expr::Closure(LambdaId(1), vec![x()]);
        unchanged(bound(call(vec![lambda()])));
        becomes(
            bound(iff(Expr::Local(1), call(vec![lambda()]), other())),
            iff(Expr::Local(1), bound(call(vec![lambda()])), other()),
        );
    }

    #[test]
    fn a_value_that_only_another_value_reads_follows_it() {
        let pair = |a, b| Expr::Ctor(TypeId(0), 0, vec![a, b]);
        let list = pair(
            Expr::Local(0),
            pair(Expr::Local(1), Expr::Global(GlobalId(3))),
        );
        let both = |body: Expr| {
            let outer = Expr::Let(6, Box::new(pair(x(), x())), Box::new(body));
            Expr::Let(X, Box::new(list.clone()), Box::new(outer))
        };
        becomes(
            both(iff(Expr::Local(1), Expr::Local(6), other())),
            iff(Expr::Local(1), both(Expr::Local(6)), other()),
        );
    }

    #[test]
    fn only_allocations_move() {
        let to = |v: Expr| {
            let body = iff(Expr::Local(1), x(), Expr::Lit(Lit::Nat(0u32.into())));
            Expr::Let(X, Box::new(v), Box::new(body))
        };
        unchanged(to(other()));
        unchanged(to(Expr::Ctor(TypeId(0), 0, vec![other()])));
        unchanged(to(Expr::Ctor(TypeId(0), 0, vec![])));
    }
}
