//! `a && b`, `a || b` and `not a`, on `Bool`s or on propositions
//! (docs/syntax.md, "Expressions").
//!
//! Each has two readings:
//! - As a `Bool`: `a && b` is `if a then b else False` and `a || b` is
//!   `if a then True else b`, so `b` is only evaluated (and its operations
//!   only performed) when it's needed; `not a` is `Bool.not a`. Each operand
//!   is a condition, as `if` reads one: a `Bool`, or failing that a
//!   proposition with a decision procedure, decided. As in that `if`, when
//!   `a` is a proposition `b` is checked knowing that it holds (`a && b`) or
//!   doesn't (`a || b`), so `n != 0 && len % n == 0` finds `%`'s proof.
//! - As a proposition: `And a b`, `Or a b` and `Not a`, each operand a
//!   proposition.
//!
//! Where a proposition is expected (a type, as in `if h : p && q`), it's the
//! proposition. Otherwise (a `Bool` expected, or nothing known) the `Bool`
//! reading is tried first, and only if it fails, with everything it did
//! undone, the proposition, as `if c` does. If both fail, the `Bool`
//! reading's error is reported.

use std::rc::Rc;
use stitchwort_core::ProofMark;

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::force;
use stitchwort_core::{DefId, Icit, Sort, Term, Value};
use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::ast::{self, BinOp, Expr, MatchKind};

use crate::check::{Result, builtin_ctor, builtin_data, builtin_def, check, check_type};
use crate::silent::Place;
use crate::state::Conjunction;
use crate::{Ctx, Global};

/// One of the logical forms.
#[derive(Clone, Copy)]
pub(crate) enum Logic<'a> {
    And(&'a Expr, &'a Expr),
    Or(&'a Expr, &'a Expr),
    /// `not a`, with the library's `Bool.not`.
    Not(&'a Expr, Negation<'a>),
}

/// The `not` of [`Logic::Not`]: its name as written, and the definition.
#[derive(Clone, Copy)]
pub(crate) struct Negation<'a> {
    name: &'a ast::Name,
    id: DefId,
}

impl Negation<'_> {
    /// Notes the name for navigation, where the negation is elaborated: no
    /// call of it is. Not for `!a`, where no name is written.
    fn note(self, cx: &Ctx) {
        if !ast::OPERATOR_HEADS.contains(&self.name.text.as_str()) {
            cx.e.note_name(self.name);
        }
    }
}

impl Logic<'_> {
    fn symbol(self) -> &'static str {
        match self {
            Logic::And(..) => "&&",
            Logic::Or(..) => "||",
            Logic::Not(..) => "not",
        }
    }
}

/// `expr` as a logical form: `a && b`, `a || b`, or `not a` where `not` is
/// the library's (not a local variable or a declaration of the module's own
/// that happens to be called `not`).
pub(crate) fn classify<'a>(cx: &Ctx, expr: &'a Expr) -> Option<Logic<'a>> {
    match expr {
        Expr::Binary(BinOp::And, a, b, _) => Some(Logic::And(a, b)),
        Expr::Binary(BinOp::Or, a, b, _) => Some(Logic::Or(a, b)),
        Expr::App(f, a) if !matches!(**a, Expr::NamedArg(..)) => {
            let Expr::Var(name) = &**f else {
                return None;
            };
            if cx.lookup(&name.text).is_some() {
                return None;
            }
            match cx.e.named(&name.text) {
                Some((Global::Def(id), _))
                    if cx.g().env.registry().is_def(Builtin::BoolNot, *id) =>
                {
                    Some(Logic::Not(a, Negation { name, id: *id }))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// The addresses of `expr` and of the operands of the `∧`, `∨` and `¬` it
/// is made of, brackets looked through: a side of an `=` between
/// propositions, where a `Bool` isn't read as one (`Decl::not_coerced`).
pub(crate) fn equation_side(cx: &Ctx, expr: &Expr, out: &mut Vec<usize>) {
    out.push(std::ptr::from_ref(expr) as usize);
    match expr {
        Expr::Bracketed(inner, _) => equation_side(cx, inner, out),
        _ => match classify(cx, expr) {
            Some(Logic::And(a, b) | Logic::Or(a, b)) => {
                equation_side(cx, a, out);
                equation_side(cx, b, out);
            }
            Some(Logic::Not(a, _)) => equation_side(cx, a, out),
            None => {}
        },
    }
}

/// A condition, as `if c` reads it.
pub(crate) enum Condition {
    /// A `Bool`.
    Bool(Term),
    /// A proposition, and a decision procedure for it.
    Decided {
        prop: Term,
        decision: crate::bind::Decision,
    },
    /// A proposition whose decision has to wait (`check::decision_blocker`,
    /// step 4.3): a placeholder in it isn't filled yet, or an operator's
    /// dictionary in it isn't known yet. As a `Bool` it is a waiting
    /// decision; where the decision itself is needed as a term, it
    /// waits as a term ([`Condition::decided_now`]). `depth` is where the
    /// placeholder was seen, and where the waiting decision looks again.
    Waiting {
        prop: Term,
        depth: crate::check::Depth,
    },
    /// `a && b` read as the `Bool` `as_bool`, where `prop`, the conjunction
    /// of its operands, is decided by `decision` too: each operand is a
    /// decided proposition or a `Bool` `c`, read as `c = True`, one at least
    /// a proposition, and `b` was checked without `a`'s proof. For an `if`
    /// whose branches may use its proof (`if b != 0 && c != 0 then a % b`);
    /// anywhere else it's `as_bool`.
    Conjunction {
        as_bool: Term,
        prop: Term,
        decision: Term,
    },
}

/// One operand of a [`Condition::Conjunction`].
pub(crate) struct Conjunct {
    prop: Term,
    decision: Term,
    /// Whether it's a decided proposition, not a `Bool`'s `c = True`.
    decided: bool,
}

impl Conjunct {
    /// `condition` as an operand of a conjunction; `None` for one whose
    /// decision has to wait.
    fn of(cx: &Ctx, condition: &Condition) -> Result<Option<Conjunct>> {
        Ok(Some(match condition {
            Condition::Bool(c) => {
                let dec_true = builtin_def(cx, Builtin::DecTrue)?;
                Conjunct {
                    prop: true_prop(cx, c.clone())?,
                    decision: Term::app(Term::Def(dec_true), c.clone()),
                    decided: false,
                }
            }
            Condition::Decided { prop, decision } => Conjunct {
                prop: prop.clone(),
                decision: decision.clone().term(cx)?,
                decided: true,
            },
            Condition::Conjunction { prop, decision, .. } => Conjunct {
                prop: prop.clone(),
                decision: decision.clone(),
                decided: true,
            },
            Condition::Waiting { .. } => return Ok(None),
        }))
    }

    /// The right operand, checked under the left one's branch binder (the
    /// last of `level` variables in scope), in the scope outside it; `None`
    /// if it mentions the binder. Its decision stays under the binder, as
    /// the body of the function `Decidable.andThen` takes.
    fn outside_binder(self, cx: &Ctx, level: usize) -> Result<Option<Conjunct>> {
        let zonked = |term: &Term| -> Result<Term> {
            crate::unify::zonk_in(&cx.u(), level, term, &|_| true, &[]).map_err(|e| match e {
                crate::unify::ZonkError::Resource(e) => Diagnostic::from(e),
                crate::unify::ZonkError::Unsolved(_) => {
                    unreachable!("every unsolved metavariable is kept")
                }
            })
        };
        let prop = zonked(&self.prop)?;
        let decision = zonked(&self.decision)?;
        if prop.mentions(0) || decision.mentions(0) {
            return Ok(None);
        }
        Ok(Some(Conjunct {
            prop: prop.instantiate_var(&cx.g(), 0)?,
            decision,
            decided: self.decided,
        }))
    }
}

/// `a ∧ b`, decided by `Decidable.andThen`, if one operand at least is a
/// decided proposition. `b`'s decision is under one binder.
fn conjunction(cx: &Ctx, a: Conjunct, b: Conjunct) -> Result<Option<(Term, Term)>> {
    if !a.decided && !b.decided {
        return Ok(None);
    }
    let and = builtin_data(cx, Builtin::And)?;
    let prop = Term::data(and, vec![a.prop.clone(), b.prop.clone()]);
    let then = builtin_def(cx, Builtin::DecAndThen)?;
    let head = Term::app_icit(
        Term::app_icit(Term::Def(then), a.prop, Icit::Implicit),
        b.prop,
        Icit::Implicit,
    );
    let later = Term::Lam(
        "_".into(),
        Icit::Explicit,
        Rc::new(b.decision),
        ProofMark::Unknown,
    );
    Ok(Some((prop, Term::app(Term::app(head, a.decision), later))))
}

/// `c = True`, for a `Bool` `c`.
pub(crate) fn true_prop(cx: &Ctx, c: Term) -> Result<Term> {
    let bool_ty = Term::Data(builtin_data(cx, Builtin::Bool)?, Vec::new());
    let (d, t) = builtin_ctor(cx, Builtin::True)?;
    Ok(Term::Eq(
        Some(Rc::new(bool_ty)),
        Rc::new(c),
        Rc::new(Term::Ctor(d, t, Vec::new())),
    ))
}

/// The address of `a` in a condition `a && b`.
fn conjunction_lhs(cond: &Expr) -> Option<usize> {
    match cond {
        Expr::Binary(BinOp::And, a, _, _) => Some(std::ptr::from_ref(&**a) as usize),
        Expr::Bracketed(inner, _) => conjunction_lhs(inner),
        _ => None,
    }
}

impl Condition {
    /// A [`Condition::Waiting`] as a decision term, which waits
    /// (`check::decision_or_wait`): for an `if` whose branches may use its
    /// proof. Any other condition as it is.
    pub(crate) fn decided_now(
        self,
        cx: &mut Ctx,
        span: stitchwort_syntax::Span,
    ) -> Result<Condition> {
        match self {
            Condition::Waiting { prop, depth } => {
                let decision = crate::check::decision_or_wait(cx, span, &prop, depth)?;
                Ok(Condition::Decided { prop, decision })
            }
            other => Ok(other),
        }
    }
}

/// `cond` as a `Bool`; or if that fails, with everything it did undone, as a
/// proposition with a decision procedure. If both fail, the `Bool` reading's
/// error, unless `cond` is a proposition nothing decides. `what` is the
/// syntax taking the condition, for that error.
///
/// When the `Bool` reading's error is the one reported, the state is the
/// `Bool` reading's too. The local definitions it met (`local.rs`) may be
/// why it failed: a call of one is a frozen metavariable until it's lifted,
/// and the declaration is elaborated again once they're admitted, which
/// needs their drafts. Undoing the reading drops them, so if it made any,
/// it's done again.
pub(crate) fn condition(cx: &mut Ctx, cond: &Expr, what: &str) -> Result<Condition> {
    cx.g().machine.budget.nesting(crate::check::PASS)?;
    if let Some((name, value, body)) = cond.as_chain_let() {
        return chain_condition(cx, name, value, body, what);
    }
    let bool_ty = Value::Data(builtin_data(cx, Builtin::Bool)?, Vec::new().into());
    let snapshot = crate::undo::Snapshot::take(cx);
    // Keyed by address, which is safe because `cond` is borrowed for as
    // long as the key is set: no other syntax can be at that address
    // meanwhile (docs/proposals/syntax-node-ids.md §2).
    let outer =
        cx.e.decl
            .condition
            .replace(std::ptr::from_ref(cond) as usize);
    let outer_conjunction = (cx.e.decl.conjunction)
        .replace(conjunction_lhs(cond).map(|lhs| Conjunction { lhs, found: None }));
    let as_bool = check(cx, cond, &bool_ty);
    let conjunction = (cx.e.decl.conjunction.replace(outer_conjunction)).and_then(|c| c.found);
    cx.e.decl.condition.set(outer);
    let not_bool = match as_bool {
        Ok(as_bool) => {
            return Ok(match conjunction {
                Some((prop, decision)) => Condition::Conjunction {
                    as_bool,
                    prop,
                    decision,
                },
                None => Condition::Bool(as_bool),
            });
        }
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        Err(not_bool) => not_bool,
    };
    let drafted = snapshot.drafted_since(cx);
    let said = snapshot.restore_saying(cx);
    let before = crate::undo::Snapshot::take(cx);
    let read = match failed_in_operand(cond, &not_bool) {
        true => None,
        false => decided(cx, cond, what, &not_bool)?,
    };
    match read {
        Some(found) => Ok(found),
        None if drafted => {
            before.restore(cx);
            check(cx, cond, &bool_ty).map(Condition::Bool)
        }
        None => {
            said.again(cx);
            Err(not_bool)
        }
    }
}

/// A chain of comparisons with a middle operand that is computed
/// (`crate::chain`): the condition of its body, with the operand run once
/// by whatever runs the `Bool` or the decision, and put back in place in
/// the proposition the branches learn.
fn chain_condition(
    cx: &mut Ctx,
    name: &stitchwort_syntax::ast::Name,
    value: &Expr,
    body: &Expr,
    what: &str,
) -> Result<Condition> {
    // The condition's terms are under the variable; the decision is read
    // while the variable is in scope.
    let (inner, binding) = crate::chain::around(cx, name, value, |cx| {
        Ok(match condition(cx, body, what)? {
            Condition::Decided { prop, decision } => Condition::Decided {
                prop,
                decision: crate::bind::Decision::Plain(decision.term(cx)?),
            },
            other => other,
        })
    })?;
    Ok(match inner {
        Condition::Decided { prop, decision } => Condition::Decided {
            prop: binding.inline(cx, &prop)?,
            decision: crate::bind::Decision::Plain(binding.wrap(decision.term(cx)?)),
        },
        Condition::Waiting { prop, depth } => Condition::Waiting {
            prop: binding.inline(cx, &prop)?,
            depth,
        },
        Condition::Bool(c) => Condition::Bool(binding.wrap(c)),
        Condition::Conjunction {
            as_bool,
            prop,
            decision,
        } => Condition::Conjunction {
            as_bool: binding.wrap(as_bool),
            prop: binding.inline(cx, &prop)?,
            decision: binding.wrap(decision),
        },
    })
}

/// Whether `cond` is `a == b` and `not_bool` is about something inside one of
/// the operands: that is wrong whatever the condition is read as, since `==`
/// gives a `Bool` in both readings and its operands are checked without
/// reference to it. A second reading would double the work at each level of
/// `if f (if … == 0 then g else h) == 0 …` (SW-8195).
fn failed_in_operand(cond: &Expr, not_bool: &Diagnostic) -> bool {
    let Expr::Binary(BinOp::EqEq, a, b, _) = cond else {
        return false;
    };
    let Some(at) = not_bool.labels.first().map(|label| label.span) else {
        return false;
    };
    [a, b].into_iter().any(|operand| {
        let whole = operand.span();
        let within = whole.file == at.file && whole.start <= at.start && at.end <= whole.end;
        within && whole != at
    })
}

/// `cond` as a decided proposition, for [`condition`]; `None` if the `Bool`
/// reading's error `not_bool` is the one to report.
fn decided(
    cx: &mut Ctx,
    cond: &Expr,
    what: &str,
    not_bool: &Diagnostic,
) -> Result<Option<Condition>> {
    let Some((prop, Sort::Prop)) = crate::undo::attempt(cx, |cx| check_type(cx, cond))? else {
        return Ok(None);
    };
    if crate::check::decision_blocker(cx, &prop, crate::check::Depth::Written)?.is_some() {
        return Ok(Some(Condition::Waiting {
            prop,
            depth: crate::check::Depth::Written,
        }));
    }
    // No decision procedure. If the `Bool` reading already found an operand
    // nothing decides (`x < 3 && g = h`), that's the more precise error.
    // Otherwise say so at the condition, keeping the search's explanations
    // (its notes after the first).
    let snapshot = crate::undo::Snapshot::take(cx);
    let decision = match crate::bind::decide(cx, &prop) {
        Ok(decision) => decision,
        // A placeholder only its value shows, inside a `let`'s lambda
        // (`check b`, with `check := r => 3 ∈ r.items` and `r`'s type
        // found later), as `decide_to_bool` sees it where a condition
        // isn't read (D2035): the decision waits for it. Looked for only
        // once nothing decided it as written, since the value may be costly
        // to compute (`check::Depth::Written`).
        Err(e)
            if e.code == "E-AUTO-NONE"
                && crate::check::decision_blocker(cx, &prop, crate::check::Depth::Value)?
                    .is_some() =>
        {
            snapshot.restore(cx);
            return Ok(Some(Condition::Waiting {
                prop,
                depth: crate::check::Depth::Value,
            }));
        }
        Err(e)
            if e.code == "E-AUTO-NONE" && not_bool.kind == stitchwort_syntax::Kind::NoInstance =>
        {
            return Ok(None);
        }
        Err(mut e) if e.code == "E-AUTO-NONE" && !e.notes.is_empty() => {
            e.labels.clear();
            e.notes[0] = format!(
                "`{what}` takes a `Bool`, or a proposition with a decision procedure: an \
                 `instance` returning `Decidable …`"
            );
            return Err(e.with_label(cond.span(), "this is a proposition, and nothing decides it"));
        }
        Err(e) => return Err(crate::check::effectful_equation_note(cx, cond, &prop, e)?),
    };
    Ok(Some(Condition::Decided { prop, decision }))
}

/// `expr` as a `Bool`: a decided proposition is `Decidable.holds` of its
/// decision.
pub(crate) fn bool_operand(cx: &mut Ctx, expr: &Expr, what: &str) -> Result<Term> {
    let condition = condition(cx, expr, what)?;
    condition_bool(cx, expr, condition)
}

/// [`bool_operand`], with the proposition `expr` states, if it was read as
/// one.
pub(crate) fn stated_operand(
    cx: &mut Ctx,
    expr: &Expr,
    what: &str,
) -> Result<(Term, Option<Term>)> {
    let condition = condition(cx, expr, what)?;
    let prop = match &condition {
        Condition::Decided { prop, .. } | Condition::Waiting { prop, .. } => Some(prop.clone()),
        Condition::Bool(_) | Condition::Conjunction { .. } => None,
    };
    Ok((condition_bool(cx, expr, condition)?, prop))
}

/// [`bool_operand`] of the condition `expr` reads as.
fn condition_bool(cx: &mut Ctx, expr: &Expr, condition: Condition) -> Result<Term> {
    let term = match condition {
        Condition::Bool(term) | Condition::Conjunction { as_bool: term, .. } => term,
        Condition::Decided { prop, decision } => decision.into_bool(cx, prop)?,
        Condition::Waiting { prop, depth } => {
            let bool_ty = Value::Data(builtin_data(cx, Builtin::Bool)?, Vec::new().into());
            crate::check::decide_or_wait(cx, expr.span(), &prop, &bool_ty, depth)?
        }
    };
    crate::probe::record_truth(cx, expr, &term);
    Ok(term)
}

/// The `Bool` reading.
fn as_bool(cx: &mut Ctx, logic: Logic) -> Result<Term> {
    let what = logic.symbol();
    let (a, b) = match logic {
        Logic::Not(a, not) => {
            not.note(cx);
            let a = bool_operand(cx, a, what)?;
            return Ok(Term::app(Term::Def(not.id), a));
        }
        Logic::And(a, b) | Logic::Or(a, b) => (a, b),
    };
    let and = matches!(logic, Logic::And(..));
    let bool_ty = Term::Data(builtin_data(cx, Builtin::Bool)?, Vec::new());
    let constant = |cx: &mut Ctx, which| -> Result<Term> {
        let (d, c) = builtin_ctor(cx, which)?;
        Ok(Term::Ctor(d, c, Vec::new()))
    };
    // The condition `logic::condition` is reading: what it decides as a
    // conjunction is found on the way.
    let wanted = and
        && (cx.e.decl.conjunction.borrow().as_ref())
            .is_some_and(|c| c.lhs == std::ptr::from_ref(a) as usize);
    if !wanted {
        return short_circuit(
            cx,
            and,
            a,
            what,
            bool_ty,
            &mut |cx| bool_operand(cx, b, what),
            &constant,
            None,
        );
    }
    let mut lhs = None;
    // `b` as a conjunct, with the level of the binder it was checked under.
    // Taking it out of the binder zonks it, and in a chain `a && (b && (c
    // && …))` each level's `b` holds the whole tail: zonked at every level,
    // that is quadratic in the chain's length, and cubic in steps, since
    // each unknown's solution is applied to every variable in scope. So it's
    // taken out only if the conjunction is wanted: one side at least is a
    // decided proposition (`conjunction`), which a chain of `Bool`s never
    // is (SW-3726).
    let mut rhs = None;
    let term = short_circuit(
        cx,
        and,
        a,
        what,
        bool_ty,
        &mut |cx| {
            let condition = condition(cx, b, what)?;
            rhs = Conjunct::of(cx, &condition)?.map(|part| (part, cx.level()));
            condition_bool(cx, b, condition)
        },
        &constant,
        Some(&mut lhs),
    )?;
    let rhs = match (&lhs, rhs) {
        (Some(l), Some((r, level))) if l.decided || r.decided => r.outside_binder(cx, level)?,
        _ => None,
    };
    if let (Some(lhs), Some(rhs)) = (lhs, rhs)
        && let Some(found) = conjunction(cx, lhs, rhs)?
        && let Some(slot) = cx.e.decl.conjunction.borrow_mut().as_mut()
    {
        slot.found = Some(found);
    }
    Ok(term)
}

/// `a && b` (if `and`) or `a || b`, with `a` a condition and branches of
/// type `result`: `rhs` elaborates `b`, and `constant` the `True` or `False`
/// branch, each under the branch's binder. The `Bool` reading has `Bool`
/// branches; a `b` that performs operations has computations as branches.
/// `lhs`, if given, is set to `a` as a [`Conjunct`] when `b` didn't need its
/// proof.
#[allow(clippy::too_many_arguments)]
pub(crate) fn short_circuit(
    cx: &mut Ctx,
    and: bool,
    a: &Expr,
    what: &str,
    result: Term,
    rhs: &mut dyn FnMut(&mut Ctx) -> Result<Term>,
    constant: &dyn Fn(&mut Ctx, Builtin) -> Result<Term>,
    lhs_part: Option<&mut Option<Conjunct>>,
) -> Result<Term> {
    let lhs = a;
    let unit = Value::Data(builtin_data(cx, Builtin::Unit)?, Vec::new().into());
    let ite = builtin_def(cx, Builtin::IfThenElse)?;
    let ite = Term::app_icit(Term::Def(ite), result.clone(), Icit::Implicit);
    // `b` is checked as the branch of `if a` that needs it: assuming `a`
    // (in `a && b`) or `Not a` (in `a || b`) when `a` is a proposition, so
    // `n != 0 && len % n == 0` finds `%`'s proof; or, for a `Bool` `a`, an
    // unused proof of `Unit`, as the branches of `Bool.ifThenElse` take.
    let condition = condition(cx, a, what)?;
    let part = match lhs_part {
        Some(slot) => Some((slot, Conjunct::of(cx, &condition)?)),
        None => None,
    };
    let (head, a, b) = match condition {
        Condition::Bool(a) | Condition::Conjunction { as_bool: a, .. } => {
            if let Some((slot, part)) = part {
                *slot = part;
            }
            crate::probe::record_truth(cx, lhs, &a);
            let before = cx.e.attempt.obligations.borrow().len();
            let mark = cx.mark();
            let b = crate::silent::under(cx, Place::Left, lhs, &a, |cx| {
                cx.bind("_", unit.clone());
                rhs(cx)
            });
            cx.reset(mark);
            let b = b?;
            // A negated test is a `Bool`, which tells `b` nothing: if what
            // `b` asks `auto` for fails, the message says so where the
            // test's outcome would have settled it (SW-7691).
            if matches!(classify(cx, lhs), Some(Logic::Not(..))) && needs_proofs(cx, before)? {
                let (d, c) = builtin_ctor(cx, if and { Builtin::True } else { Builtin::False })?;
                let outcome = Term::Eq(
                    Some(Rc::new(Term::Data(d, Vec::new()))),
                    Rc::new(a.clone()),
                    Rc::new(Term::Ctor(d, c, Vec::new())),
                );
                let beside = Rc::new(crate::auto::Beside {
                    left: cx.eval(&a)?,
                    and,
                    named: false,
                    known_without_name: false,
                    negated: Some(cx.eval(&outcome)?),
                    outer: Vec::new(),
                });
                for ob in (cx.e.attempt.obligations.borrow_mut().iter_mut()).skip(before) {
                    ob.beside.get_or_insert_with(|| Rc::clone(&beside));
                }
            }
            (ite, a, b)
        }
        condition @ (Condition::Decided { .. } | Condition::Waiting { .. }) => {
            // A decision that waits is made here, as a term, only if `b`
            // needs `a`'s proof (`elimDec`, below); as the `Bool` of `if a
            // then b else False` it waits (`check::decide_or_wait`).
            let (prop, decision, depth) = match condition {
                Condition::Decided { prop, decision } => {
                    (prop, Some(decision), crate::check::Depth::Written)
                }
                Condition::Waiting { prop, depth } => (prop, None, depth),
                Condition::Bool(_) | Condition::Conjunction { .. } => {
                    unreachable!("matched above")
                }
            };
            // The assumption's type is `a`'s value, and the evaluator is
            // strict: evaluating `cost < 5` computes `cost`. So `b` is
            // checked first with the assumption's type left as `Unit`, and
            // `a` is evaluated only if `b` turns out to need it: it asked
            // for an auto argument's proof (a search that is still to
            // come), it left a goal open (which lists what is known there),
            // or it didn't check, as where a proof written in it
            // (`arithmetic`) rests on `a`. Then that check is undone and `b`
            // is checked again assuming `a`, as a branch of `if a` is.
            // Giving the recorded obligations the real type afterwards
            // isn't enough: a proof lifted into a helper of its own
            // (arithmetic's `i < xs.length` from `¬(xs.length ≤ i)`) takes
            // the variable with the type its unknown was made under, the
            // `Unit`, and the kernel refuses the helper (SW-7628).
            let before = cx.e.attempt.obligations.borrow().len();
            let goals = cx.e.pending_goals();
            let first = crate::undo::transaction(cx, |cx| {
                let mark = cx.mark();
                cx.bind("_", unit.clone());
                let b = rhs(cx);
                cx.reset(mark);
                match b {
                    Ok(_) if cx.e.pending_goals() > goals => Ok(None),
                    Ok(_) if needs_proofs(cx, before)? => Ok(None),
                    Ok(b) => Ok(Some(b)),
                    Err(e) if crate::undo::fatal(&e) => Err(e),
                    Err(_) => Ok(None),
                }
            })?;
            let (b, used) = match first {
                Some(b) => (b, false),
                None => {
                    let assumption = assumption(cx, &prop, and)?;
                    let mark = cx.mark();
                    cx.guard_facts.push(cx.level());
                    cx.bind("_", assumption);
                    let b = rhs(cx).and_then(|b| {
                        let used =
                            needs_proofs(cx, before)? || crate::lift::uses_innermost(cx, &b)?;
                        Ok((b, used))
                    });
                    cx.reset(mark);
                    b?
                }
            };
            if used {
                // `if _ : a then b else False`, as `if` makes it: `elimDec`.
                let elim = builtin_def(cx, Builtin::ElimDec)?;
                let decision = match decision {
                    Some(decision) => decision,
                    None => crate::check::decision_or_wait(cx, lhs.span(), &prop, depth)?,
                };
                if let Ok(truth) = decision.clone().into_bool(cx, prop.clone()) {
                    crate::probe::record_truth(cx, lhs, &truth);
                }
                let head = Term::app_icit(
                    Term::app_icit(Term::Def(elim), prop, Icit::Implicit),
                    result,
                    Icit::Implicit,
                );
                (head, decision.term(cx)?, b)
            } else {
                // Nothing in `b` used the assumption, so it's `if a then b
                // else False` on the decision's `Bool`: the same term as
                // `Bool.and (… .holds) b` reads, so the library's facts
                // about `&&` on `Bool`s apply to it.
                let truth = match decision {
                    Some(decision) => decision.into_bool(cx, prop)?,
                    None => {
                        let bool_ty =
                            Value::Data(builtin_data(cx, Builtin::Bool)?, Vec::new().into());
                        crate::check::decide_or_wait(cx, lhs.span(), &prop, &bool_ty, depth)?
                    }
                };
                crate::probe::record_truth(cx, lhs, &truth);
                if let Some((slot, part)) = part {
                    *slot = part;
                }
                (ite, truth, b)
            }
        }
    };
    let mark = cx.mark();
    cx.bind("_", unit.clone());
    let fixed = constant(cx, if and { Builtin::False } else { Builtin::True });
    cx.reset(mark);
    let (then, otherwise) = if and { (b, fixed?) } else { (fixed?, b) };
    let branch = |body| {
        Term::Lam(
            "_".into(),
            Icit::Explicit,
            Rc::new(body),
            ProofMark::Unknown,
        )
    };
    Ok(Term::app(
        Term::app(Term::app(head, a), branch(then)),
        branch(otherwise),
    ))
}

/// What `b` may assume in `a && b` (`a`) or `a || b` (`Not a`), for the
/// proposition `a`.
fn assumption(cx: &mut Ctx, prop: &Term, and: bool) -> Result<Value> {
    let prop_value = cx.eval(prop)?;
    if and {
        return Ok(prop_value);
    }
    let not = cx.eval(&Term::Def(builtin_def(cx, Builtin::Not)?))?;
    Ok(stitchwort_core::value::apply(&cx.g(), not, prop_value)?)
}

/// Whether an obligation recorded since the first `before` needs a proof:
/// an auto argument (not an instance to find), whose search sees the
/// hypotheses in scope.
fn needs_proofs(cx: &Ctx, before: usize) -> Result<bool> {
    let goals: Vec<Value> = cx.e.attempt.obligations.borrow()[before..]
        .iter()
        .map(|ob| ob.goal.clone())
        .collect();
    for goal in &goals {
        if crate::interfaces::interface_goal(cx.e, goal)?.is_none() {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The proposition reading.
///
/// Each operand is a proposition, and a `Bool` operand `b` is read as `b =
/// True` on its own (`check::bool_as_prop`), so `a ∧ b` on two `Bool`s is
/// `a = True ∧ b = True`, never the test `(a && b) = True`: an operator
/// written where a proposition is expected is always the logical one
/// (D3486, docs/proposals/bool-as-proposition.md §4.3). This is the one
/// place that rule is made; the printer's half of it is
/// `Printer::bare_test` in `stitchwort_core::pretty`.
///
/// A statement's chain of `∨` stands on this frame and
/// [`crate::check::check_type_defaulting`]'s at each operand, so what comes
/// before and after an operand is out of line (SW-8538).
#[inline(never)]
pub(crate) fn as_prop(cx: &mut Ctx, logic: Logic) -> Result<Term> {
    let (left, right, and) = match logic {
        Logic::Not(a, not) => {
            not.note(cx);
            let a = operand(cx, logic, a)?;
            return Ok(Term::app(Term::Def(builtin_def(cx, Builtin::Not)?), a));
        }
        Logic::And(a, b) => (a, b, true),
        Logic::Or(a, b) => (a, b, false),
    };
    let a = operand(cx, logic, left)?;
    let before = cx.e.attempt.obligations.borrow().len();
    let around = crate::silent::enter(cx, Place::Side { and }, left, &a);
    let b = operand(cx, logic, right);
    cx.silent = around;
    joined(cx, and, left, a, b?, before)
}

/// An operand of `logic`, a proposition.
fn operand(cx: &mut Ctx, logic: Logic, e: &Expr) -> Result<Term> {
    match crate::check::check_type_defaulting(cx, e, Sort::Prop) {
        Ok((term, Sort::Prop)) => Ok(term),
        Ok(_) => Err(not_a_proposition(logic, e)),
        Err(err) => Err(err),
    }
}

#[cold]
#[inline(never)]
fn not_a_proposition(logic: Logic, e: &Expr) -> Diagnostic {
    let what = logic.symbol();
    Diagnostic::error("E-TYPE-MISMATCH", "expected a proposition")
        .with_label(e.span(), "this is a type of data, not a proposition")
        .with_note(format!("`{what}` here is on propositions"))
}

/// `a ∧ b`, or `a ∨ b`, of its elaborated sides; `left` is `a` as written, and
/// `before` how many obligations there were before `b`.
#[inline(never)]
fn joined(cx: &mut Ctx, and: bool, left: &Expr, a: Term, b: Term, before: usize) -> Result<Term> {
    // Each side is a proposition on its own: what the right side
    // asks `auto` for is proved without the left, and the message,
    // if that fails, says so where the left would have settled it.
    if needs_proofs(cx, before)? {
        let beside = Rc::new(crate::auto::Beside {
            left: cx.eval(&a)?,
            and,
            named: false,
            known_without_name: crate::silent::known_without_name(cx, left, &a),
            negated: None,
            outer: Vec::new(),
        });
        for ob in (cx.e.attempt.obligations.borrow_mut().iter_mut()).skip(before) {
            // Asked in the right side of an `∧` or `∨` inside this
            // right side: this left is one more before it.
            ob.beside = Some(match ob.beside.take() {
                Some(inner) if inner.negated.is_none() => {
                    let mut inner = (*inner).clone();
                    inner.outer.push((beside.left.clone(), and));
                    inner.known_without_name &= beside.known_without_name;
                    Rc::new(inner)
                }
                Some(inner) => inner,
                None => Rc::clone(&beside),
            });
        }
    }
    let d = builtin_data(cx, if and { Builtin::And } else { Builtin::Or })?;
    Ok(Term::data(d, vec![a, b]))
}

/// With nothing expected: the `Bool` reading, or failing that the
/// proposition.
pub(crate) fn infer(cx: &mut Ctx, logic: Logic) -> Result<(Term, Value)> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let not_bool = match as_bool(cx, logic) {
        Ok(term) => {
            let bool_data = builtin_data(cx, Builtin::Bool)?;
            return Ok((term, Value::Data(bool_data, Vec::new().into())));
        }
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        Err(not_bool) => not_bool,
    };
    let said = snapshot.restore_saying(cx);
    match crate::undo::attempt(cx, |cx| as_prop(cx, logic))? {
        Some(term) => Ok((term, Value::Sort(Sort::Prop))),
        None => {
            said.again(cx);
            Err(not_bool)
        }
    }
}

/// Against `expected`: a `Bool`, a proposition where a type is expected, and
/// otherwise as `infer` finds it.
pub(crate) fn check_against(cx: &mut Ctx, logic: Logic, expected: &Value) -> Result<Term> {
    let bool_data = builtin_data(cx, Builtin::Bool)?;
    let (term, found) = match force(&cx.g(), expected.clone())? {
        Value::Data(d, _) if d == bool_data => return as_bool(cx, logic),
        Value::Sort(Sort::Prop) => return as_prop(cx, logic),
        Value::Sort(_) => (as_prop(cx, logic)?, Value::Sort(Sort::Prop)),
        _ => infer(cx, logic)?,
    };
    crate::check::compare(cx, term, &found, expected)
}

/// Whether a `decreasing` definition's body is being elaborated, where a
/// plain `if` gives its branches its condition
/// (docs/proposals/decreasing-with-hypothesis.md, stage 1).
pub(crate) fn in_decreasing(cx: &Ctx) -> bool {
    cx.e.decl.decreasing.borrow().is_some()
}

/// In a declaration's own type, a `match` or an `if` (which of them, by
/// name) with an arm that states an equation: where nothing says whether the
/// arms are `Bool`s or propositions, the first one checked does. Or a `let`
/// with an equation in what follows it, which nothing says that of either.
pub(crate) fn branching_statement(cx: &Ctx, written: &Expr) -> Option<&'static str> {
    if cx.e.unit.module.phase != crate::module::Phase::Signature {
        return None;
    }
    let (name, mut arms): (_, Vec<&Expr>) = match written {
        Expr::Let { body, .. } => ("let", vec![after_lets(body)]),
        Expr::Match { kind, alts, .. } => (
            match kind {
                MatchKind::Let => "let",
                _ => "match",
            },
            alts.iter().filter_map(|a| a.body.as_ref()).collect(),
        ),
        Expr::If {
            then, otherwise, ..
        } => ("if", vec![then, otherwise]),
        _ => return None,
    };
    while let Some(arm) = arms.pop() {
        match arm {
            Expr::Binary(BinOp::Eq | BinOp::Ne(_), ..) => return Some(name),
            Expr::Bracketed(inner, _) => arms.push(inner),
            Expr::Binary(BinOp::And | BinOp::Or, a, b, _) => arms.extend([&**a, &**b]),
            Expr::App(_, a) if classify(cx, arm).is_some() => arms.push(a),
            Expr::Match { alts, .. } => arms.extend(alts.iter().filter_map(|a| a.body.as_ref())),
            Expr::If {
                then, otherwise, ..
            } => arms.extend([&**then, &**otherwise]),
            _ => {}
        }
    }
    None
}

/// What follows the `let`s that `body` starts with.
fn after_lets(mut body: &Expr) -> &Expr {
    while let Expr::Let { body: inner, .. } | Expr::Bracketed(inner, _) = body {
        body = inner;
    }
    body
}

/// `error`, for a failed proof of `a = b`, with a note if one side is `True`
/// and the statement being proved has a `match` that was read as a `Bool`
/// ([`crate::state::Decl::bool_statement`]).
pub(crate) fn with_bool_statement_note(
    cx: &Ctx,
    error: Diagnostic,
    a: &Value,
    b: &Value,
) -> Diagnostic {
    let Some((name, at)) = cx.e.decl.bool_statement.get() else {
        return error;
    };
    let truth = cx.g().env.registry().data(Builtin::Bool);
    let is_true = |v: &Value| {
        // `False` is the first constructor.
        matches!(force(&cx.g(), v.clone()), Ok(Value::Ctor(d, 1, _)) if Some(d) == truth)
    };
    if !is_true(a) && !is_true(b) {
        return error;
    }
    if name == "let" {
        return error
            .with_note(
                "what follows the `let` in this theorem's statement was read as a `Bool`, as \
                 `p ∧ q` is where `p` and `q` can be decided, so each `=` in it is the test `==`, \
                 and the statement says that the test gives `True`. To state the equations \
                 themselves, say that the statement is a proposition: `(let … := …; …: Prop)`",
            )
            .with_bool_statement(at);
    }
    let whole = if name == "if" {
        "(if … then … else …: Prop)"
    } else {
        "(match … with …: Prop)"
    };
    error.with_note(format!(
        "the `{name}` in this theorem's statement was read as a `Bool`, so each `=` in it is the \
         test `==`, and the statement says that the test gives `True`. An arm such as `p ∧ q` is \
         a `Bool` where `p` and `q` can be decided, and the other arms follow it. To state the \
         equations themselves, say that the statement is a proposition: `{whole}`"
    ))
    .with_bool_statement(at)
}
