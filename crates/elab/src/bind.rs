//! Binding instead of evaluating (docs/proposals/checker-evaluation.md,
//! option (a)).
//!
//! The evaluator is strict, so putting an argument's value into a type
//! computes the argument completely, and the kernel, checking the result,
//! computes it again. Where only the type of a use of the argument is
//! needed, and that type doesn't depend on the argument's value, the use is
//! elaborated with a variable in its place, and the program is
//! `(x => use x) arg`: exactly how a pure `let` is elaborated. Neither the
//! elaborator nor the kernel then computes `arg` (the kernel's application
//! rule computes an argument only if the function's type mentions it), and
//! at run time `arg` is computed once, before the use, as it was before:
//! application is strict, so nothing is reordered, repeated or dropped.
//!
//! Where the type might depend on the argument (it mentions the variable at
//! all, even inside a stuck call `F x`), everything the attempt did is
//! undone and the caller does what it did before.

use std::rc::Rc;
use stitchwort_core::ProofMark;

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{eval, force, unused};
use stitchwort_core::{DataId, DefId, Icit, Name, Term, Value};

use crate::check::{Ctx, Result, builtin_ctor, builtin_data, builtin_def};

/// The most nodes a term may have for [`cheap`] or [`stuck`] to accept it.
const SMALL: usize = 64;

/// Whether computing `term` costs nothing worth avoiding: it's small and
/// built from variables, literals and constructors only (a text literal,
/// `Some 3`). Binding those would only make the program longer.
pub(crate) fn cheap(term: &Term) -> bool {
    let mut nodes = term.subterms();
    nodes.by_ref().take(SMALL).all(|(t, _)| {
        matches!(
            t,
            Term::Loc(..)
                | Term::Var(_)
                | Term::Nat(_)
                | Term::Chars(_)
                | Term::Sort(_)
                | Term::Refl
                | Term::Ctor(..)
        )
    }) && nodes.next().is_none()
}

/// Whether `term`, in the scope of the first `outer` variables of `cx`, is
/// a variable for a `let` whose value isn't [`cheap`]. Such a variable is
/// cheap to write but not to compute: the kernel computes a `let`'s value
/// when a type it evaluates mentions the variable, and its evaluator is
/// strict. So `let x := solve input; x == 42` decided as
/// `holds {x = 42} (Nat.decEq x 42)` computes `solve input` while it's
/// type-checked; bound, `(y => holds {y = 42} (Nat.decEq y 42)) x`, the
/// types mention only `y` (SW-412: day 9's real-input test spent 2 minutes
/// in the kernel).
fn costly_let(cx: &Ctx, outer: usize, term: &Term) -> bool {
    let Term::Var(index) = term.strip_loc() else {
        return false;
    };
    let Some(level) = outer.checked_sub(index + 1) else {
        return false;
    };
    matches!(cx.lets.get(level), Some(Some(def)) if !cheap(&def.value))
}

/// `use arg`, for `arg : dom` (already checked), elaborated without
/// computing `arg`: `(name => use name) arg`, if the use's type doesn't
/// depend on `arg`. `use` elaborates the use, given the term standing for
/// the argument, and gives it with its type; `whole` gives the type of the
/// use's term from that type, if they differ (an operation's result type,
/// and its computation type). The result is the term and the use's type.
///
/// `None` (with everything undone) if `arg` is cheap anyway, or the type
/// might depend on it, or `use` fails with the variable (the caller then
/// elaborates it with `arg`, and reports any error from that).
pub(crate) fn bind_argument(
    cx: &mut Ctx,
    name: &str,
    dom: &Value,
    arg: &Term,
    use_: impl FnOnce(&mut Ctx, Term) -> Result<(Term, Value)>,
    whole: impl FnOnce(&Ctx, &Value) -> Result<Value>,
) -> Result<Option<(Term, Value)>> {
    if cheap(arg) {
        return Ok(None);
    }
    crate::undo::transaction(cx, |cx| {
        let mark = cx.mark();
        cx.bind_hidden(name.into(), dom.clone());
        let (inner, ty) = match use_(cx, Term::Var(0)) {
            Ok(found) => found,
            Err(e) if crate::undo::fatal(&e) => return Err(e),
            Err(_) => return Ok(None),
        };
        let ty_term = cx.quote_unfolded(&ty)?;
        if ty_term.mentions(0) {
            return Ok(None);
        }
        let whole_term = cx.quote_unfolded(&whole(cx, &ty)?)?;
        if whole_term.mentions(0) {
            return Ok(None);
        }
        cx.reset(mark);
        let lam = Term::Lam(
            name.into(),
            Icit::Explicit,
            Rc::new(inner),
            ProofMark::Unknown,
        );
        let pi = Term::Pi(
            name.into(),
            Icit::Explicit,
            Rc::new(cx.quote_folded(dom)?),
            Rc::new(whole_term),
            ProofMark::Unknown,
        );
        // The use's type, outside the binder: it doesn't mention it.
        let mut env = cx.env.clone();
        env.push(unused());
        let ty = eval(&cx.g(), &env, &ty_term)?;
        Ok(Some((
            Term::app(Term::Ann(Rc::new(lam), Rc::new(pi)), arg.clone()),
            ty,
        )))
    })
}

/// A decision procedure for a proposition: a term of type `Decidable prop`.
#[derive(Clone)]
pub(crate) enum Decision {
    /// Found for the proposition as it is.
    Plain(Term),
    /// Found for the proposition with its operands bound as variables
    /// (`bound_decision`).
    Bound(Bound),
    /// One whose test is written another way than as `Decidable.holds` of
    /// it: `holds : Bool` is what `Decidable.holds decision` computes to
    /// (`s.contains x` for `Bool.decTrue (s.contains x)`).
    Tested { holds: Term, decision: Term },
}

/// A decision found with the proposition's operands bound as variables:
/// inside `binders`, `decision : Decidable prop`.
#[derive(Clone)]
pub(crate) struct Bound {
    /// Each binder's name and type, the type in the scope of the binders
    /// before it.
    binders: Vec<(Name, Term)>,
    /// The operands, in the outer scope, in source order.
    operands: Vec<Term>,
    /// The proposition, with the operands replaced by the binders.
    prop: Term,
    decision: Term,
    /// For each operand, whether it is to be put in place of its binder: the
    /// kernel computing it costs nothing worth binding it to avoid
    /// ([`stuck`]), and its type mentions no operand that stays bound.
    in_place: Vec<bool>,
}

impl Bound {
    /// `(x… => body) operands…`, where `body : ty` inside the binders, but
    /// with each `in_place` operand put in place of its binder, so goals and
    /// messages show `(n % 2).decEq 1`, not an applied lambda (SW-7027). The
    /// search still saw the variables.
    fn apply(self, cx: &Ctx, body: Term, ty: Term) -> Result<Term> {
        let g = cx.g();
        let keep_all = keeps_binders(&body, &self.operands);
        let (mut body, mut ty) = (body, ty);
        let mut bound = Vec::new();
        // Innermost binder first; operand `i` is outside binders `i..`.
        let parts = self
            .binders
            .into_iter()
            .zip(self.operands)
            .zip(self.in_place);
        for (i, (((x, dom), operand), in_place)) in
            parts.enumerate().collect::<Vec<_>>().into_iter().rev()
        {
            if in_place && !keep_all {
                let operand = operand.shift(&g, i, 0)?;
                body = body.instantiate(&g, &operand)?;
                ty = ty.instantiate(&g, &operand)?;
            } else {
                body = Term::Lam(x.clone(), Icit::Explicit, Rc::new(body), ProofMark::Unknown);
                ty = Term::Pi(
                    x,
                    Icit::Explicit,
                    Rc::new(dom),
                    Rc::new(ty),
                    ProofMark::Unknown,
                );
                bound.push(operand);
            }
        }
        if bound.is_empty() {
            return Ok(body);
        }
        Ok(bound
            .into_iter()
            .rev()
            .fold(Term::Ann(Rc::new(body), Rc::new(ty)), Term::app))
    }
}

impl Decision {
    /// A term of type `Decidable prop`, in the outer scope:
    /// `(x… => d) operands…`, or `d` with the operands in place
    /// ([`Bound::apply`]).
    pub(crate) fn term(self, cx: &Ctx) -> Result<Term> {
        match self {
            Decision::Plain(d) | Decision::Tested { decision: d, .. } => Ok(d),
            Decision::Bound(b) => {
                let decidable = builtin_data(cx, Builtin::Decidable)?;
                let ty = Term::data(decidable, vec![b.prop.clone()]);
                let d = b.decision.clone();
                b.apply(cx, d, ty)
            }
        }
    }

    /// `Decidable.holds {prop} d`, in the outer scope. With the operands
    /// bound, the whole of it goes under the binders,
    /// `(x… => holds {prop'} d) operands…`, so that its type, `Bool`,
    /// doesn't mention them and the kernel doesn't compute them either;
    /// but the [`stuck`] ones are put in place.
    pub(crate) fn into_bool(self, cx: &Ctx, prop: Term) -> Result<Term> {
        let to_bool = Term::Def(builtin_def(cx, Builtin::Holds)?);
        let bool_ty = Term::data(builtin_data(cx, Builtin::Bool)?, Vec::new());
        let of = |prop: Term, d: Term| {
            // The standard decision of `m <= n` is `Bool.decTrue (Nat.leq m n)`,
            // and its `Bool` is `Nat.leq m n` itself: written that way, it
            // prints and computes as the comparison, not as `holds (decTrue …)`
            // (SW-206 item 4).
            if let Some(direct) = comparison(cx, &d) {
                return direct;
            }
            Term::app(Term::app_icit(to_bool.clone(), prop, Icit::Implicit), d)
        };
        Ok(match self {
            Decision::Plain(d) => of(prop, d),
            Decision::Tested { holds, .. } => holds,
            Decision::Bound(b) => {
                let body = of(b.prop.clone(), b.decision.clone());
                b.apply(cx, body, bool_ty)?
            }
        })
    }
}

/// The comparison a standard decision stands for, as the `Bool` it decides:
/// `Nat.decLessEq m n` is `Nat.leq m n`, `Nat.decLessThan m n` is
/// `Nat.leq (Succ m) n`, the `Int` ones are `Int.leq m n` and
/// `Int.less m n`, and the `Float` ones `Float.leq m n` and
/// `Float.less m n` (one native call each in the runtimes).
fn comparison(cx: &Ctx, d: &Term) -> Option<Term> {
    comparison_in(&cx.g(), d)
}

/// [`comparison`], given the definitions.
pub(crate) fn comparison_in(g: &stitchwort_core::Ev, d: &Term) -> Option<Term> {
    let (head, args) = d.spine();
    let Term::Def(id) = head else {
        return None;
    };
    let reg = &g.env.registry();
    let [m, n] = args[..] else {
        return None;
    };
    let (m, n) = (m.clone(), n.clone());
    let is = |b| reg.loaded_def(b) == Some(*id);
    let (leq, succ) = if is(Builtin::DecLessEqNat) {
        (Builtin::Leq, false)
    } else if is(Builtin::DecLessThanNat) {
        (Builtin::Leq, true)
    } else if is(Builtin::DecLessEqInt) {
        (Builtin::IntLeq, false)
    } else if is(Builtin::DecLessThanInt) {
        (Builtin::IntLess, false)
    } else if is(Builtin::FloatDecLessEq) {
        (Builtin::FloatLeq, false)
    } else if is(Builtin::FloatDecLessThan) {
        (Builtin::FloatLess, false)
    } else {
        return None;
    };
    let m = if succ {
        let (nat, c) = reg.ctor(Builtin::Succ)?;
        Term::Ctor(nat, c, vec![Rc::new(m)])
    } else {
        m
    };
    Some(Term::app(Term::app(Term::Def(reg.loaded_def(leq)?), m), n))
}

/// A decision procedure for `prop` (a term in the current scope). The
/// search is first made with the proposition's operands bound as variables
/// (`200000 = 5` is searched as `x = y`), so it doesn't compute them and its
/// solutions mention the variables, not the computed values. Some
/// procedures apply only to particular values (one deciding `n = 0`), so if
/// that search finds nothing, everything it did is undone and the search is
/// made on the computed proposition, as before; its error, if any, is the
/// one reported.
pub(crate) fn decide(cx: &mut Ctx, prop: &Term) -> Result<Decision> {
    if let Some(bound) = crate::undo::transaction(cx, |cx| bound_decision(cx, prop))? {
        return Ok(Decision::Bound(bound));
    }
    let value = cx.eval(prop)?;
    Ok(Decision::Plain(decide_written(cx, prop, &value)?))
}

/// `Float.decLessEq x y` for `Float.LessEq x y` as written, and
/// `Float.decLessThan x y` for `Float.LessThan x y`: what `x <= y` and
/// `x < y` on `Float` are once the instance is known. The search finds them
/// too, but on the computed proposition, where an operand that is a literal
/// has already turned `Float.less` into `Int.less` of order keys, and it
/// decides that instead, as `Int`s (bigints in JS).
fn float_decider(cx: &Ctx, prop: &Term) -> Option<Term> {
    let reg = &cx.g().env.registry();
    let (head, args) = prop.strip_loc().spine();
    let Term::Def(id) = head.strip_loc() else {
        return None;
    };
    let [x, y] = args[..] else {
        return None;
    };
    let decider = if reg.loaded_def(Builtin::FloatLessEq) == Some(*id) {
        Builtin::FloatDecLessEq
    } else if reg.loaded_def(Builtin::FloatLessThan) == Some(*id) {
        Builtin::FloatDecLessThan
    } else {
        return None;
    };
    Some(Term::app(
        Term::app(Term::Def(reg.loaded_def(decider)?), x.clone()),
        y.clone(),
    ))
}

/// A decision of `prop` (`value` is its value): a relation method applied to
/// a dictionary as written, `Ord.lessThan [ord := d] x y`, by its decider
/// from the same dictionary (docs/proposals/interfaces.md §5.16 step 2); an
/// equation as written, `x = y`, through its type's `DecEq` instance (step
/// 3); anything else by the search (`auto.rs`, which also makes step 2 on
/// what `prop` computes to).
fn decide_written(cx: &mut Ctx, prop: &Term, value: &Value) -> Result<Term> {
    if let Some(decision) = crate::interfaces::written_relation_decider(cx.e, prop) {
        return Ok(decision);
    }
    if let Some(decision) = float_decider(cx, prop) {
        return Ok(decision);
    }
    if let Term::Eq(Some(ty), a, b) = prop.strip_loc()
        && crate::interfaces::dec_eq(cx.e).is_some()
    {
        let ty = cx.eval(ty)?;
        // The operands as written, not read back from their values: a
        // `let`-bound variable would be written out as its value (SW-345).
        return crate::interfaces::decide_eq_of(cx, &ty, (**a).clone(), (**b).clone());
    }
    crate::auto::decide(cx, value, 0)
}

/// A proposition's structure down to its operands: the operands are data
/// (not types or propositions) and not cheap.
enum Shape {
    /// A part kept as it is, in the outer scope.
    Kept(Term),
    /// The `i`th operand.
    Operand(usize),
    /// The `i`th operand, bound as a function of `()` ([`operand`]).
    Delayed(usize),
    Eq(Rc<Term>, Box<Shape>, Box<Shape>),
    App(Box<Shape>, Box<Shape>, Icit),
    /// `p ∧ q`, `p ∨ q` or `p ↔ q`.
    Joined(DataId, Vec<Shape>),
}

impl Shape {
    /// The proposition inside `n` binders, one per operand.
    fn build(&self, cx: &Ctx, n: usize) -> Result<Term> {
        Ok(match self {
            Shape::Kept(t) => t.shift(&cx.g(), n, 0)?,
            Shape::Operand(i) => Term::Var(n - 1 - i),
            Shape::Delayed(i) => {
                let (unit, trivial) = builtin_ctor(cx, Builtin::Trivial)?;
                Term::app(Term::Var(n - 1 - i), Term::Ctor(unit, trivial, Vec::new()))
            }
            Shape::Eq(ty, a, b) => Term::Eq(
                Some(Rc::new(ty.shift(&cx.g(), n, 0)?)),
                Rc::new(a.build(cx, n)?),
                Rc::new(b.build(cx, n)?),
            ),
            Shape::App(f, a, icit) => Term::app_icit(f.build(cx, n)?, a.build(cx, n)?, *icit),
            Shape::Joined(d, sides) => Term::data(
                *d,
                sides
                    .iter()
                    .map(|side| side.build(cx, n))
                    .collect::<Result<_>>()?,
            ),
        })
    }
}

/// The search of [`decide`] with the operands bound, for
/// [`crate::undo::transaction`]: `None` if `prop` has no operand worth
/// binding, or the search finds nothing.
fn bound_decision(cx: &mut Ctx, prop: &Term) -> Result<Option<Bound>> {
    let mark = cx.mark();
    let outer = cx.env.clone();
    let mut found = Operands::default();
    let shape = shape(cx, &outer, prop, false, &mut found)?;
    let n = found.operands.len();
    if n == 0 {
        return Ok(None);
    }
    let prop = shape.build(cx, n)?;
    let value = cx.eval(&prop)?;
    let decision = match decide_written(cx, &prop, &value) {
        Ok(decision) => decision,
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        Err(_) => return Ok(None),
    };
    // The search leaves its solved unknowns in what it finds; filled in, only
    // a real unknown keeps the binders ([`keeps_binders`]).
    let (prop, decision) = if found.in_place.contains(&true) {
        let filled = |term: &Term| cx.e.zonk_keeping(term, cx.level(), &|_| true);
        (filled(&prop)?, filled(&decision)?)
    } else {
        (prop, decision)
    };
    cx.reset(mark);
    // An operand that may not be needed was bound as it is, to be put in
    // place; left bound, it would always be computed.
    if found.in_place_only
        && (keeps_binders(&prop, &found.operands) || keeps_binders(&decision, &found.operands))
    {
        return Ok(None);
    }
    Ok(Some(Bound {
        binders: found.binders,
        operands: found.operands,
        prop,
        decision,
        in_place: found.in_place,
    }))
}

/// Whether `operand` (in the scope of the first `outer` variables of `cx`)
/// is stuck on a variable: the
/// kernel evaluating it stops where it meets an open variable, one bound
/// by a parameter or pattern, not a `let` (the kernel computes a `let`'s
/// value). It must mention an open variable, have at most [`SMALL`] nodes,
/// and be built from open variables, literals, constructors and types, and
/// calls headed by a definition or variable with an argument that mentions
/// an open variable (`n % 2`, `Some (xs.length + 1)`). A definition alone is
/// allowed only inside such a call: a constant on its own (`part1`, `Some
/// part1`) is computed by the kernel, so it stays bound, as does a closed
/// call (`solve input`) (SW-412).
fn stuck(cx: &Ctx, outer: usize, operand: &Term) -> bool {
    let open_var = |ix: usize| ix < outer && !matches!(cx.lets.get(outer - 1 - ix), Some(Some(_)));
    fn on_var(term: &Term, open_var: &dyn Fn(usize) -> bool) -> bool {
        term.subterms().any(|(t, under)| match t {
            Term::Var(i) => *i >= under && open_var(*i - under),
            _ => false,
        })
    }
    /// `in_call`: `term` is inside a call that has an argument on an open
    /// variable, so a definition here is only computed once that call is.
    ///
    /// Depth: one frame for each level of `term`, which has at most
    /// [`SMALL`] nodes (checked before the walk).
    fn walk(term: &Term, in_call: bool, open_var: &dyn Fn(usize) -> bool) -> bool {
        match term.strip_loc() {
            Term::Var(i) => open_var(*i),
            Term::Def(_) => in_call,
            Term::Nat(_) | Term::Chars(_) | Term::Sort(_) | Term::Refl => true,
            Term::Ctor(_, _, args) | Term::Data(_, args) => {
                args.iter().all(|a| walk(a, in_call, open_var))
            }
            app @ Term::App(..) => {
                let (head, args) = app.spine();
                matches!(head.strip_loc(), Term::Def(_) | Term::Var(_))
                    && args.iter().any(|a| on_var(a, open_var))
                    && walk(head, true, open_var)
                    && args.iter().all(|a| walk(a, true, open_var))
            }
            _ => false,
        }
    }
    operand.subterms().take(SMALL + 1).count() <= SMALL
        && on_var(operand, &open_var)
        && walk(operand, false, &open_var)
}

/// Whether `body`, under `n` binders, must keep them: it matches on one
/// (a `match`'s scrutinee must stay a variable), or it has an unknown,
/// which is applied to the binders. Put in place, an operand would be an
/// unknown's argument, which solving it computes and reads back: the
/// written `b <= a + 3` would come out as `b <= 3 + a` (SW-7037). Or it
/// takes a field of one that is a constructor: the kernel can't infer the
/// type of a constructor written there.
fn keeps_binders(body: &Term, operands: &[Term]) -> bool {
    let n = operands.len();
    body.subterms().any(|(t, under)| match t {
        Term::Case(i, ..) | Term::NumCase(i, ..) => (under..under + n).contains(i),
        Term::Meta(_) => true,
        Term::Proj(_, _, of) => match of.strip_loc() {
            Term::Var(i) => (i.checked_sub(under).filter(|i| *i < n))
                .is_some_and(|i| matches!(operands[n - 1 - i].strip_loc(), Term::Ctor(..))),
            _ => false,
        },
        _ => false,
    })
}

/// The operands [`shape`] has bound so far, in source order.
#[derive(Default)]
struct Operands {
    /// As [`Bound::binders`].
    binders: Vec<(Name, Term)>,
    /// As [`Bound::operands`].
    operands: Vec<Term>,
    /// As [`Bound::in_place`].
    in_place: Vec<bool>,
    /// Whether an `in_place` operand may not be needed at run time, so must
    /// be put in place, not bound.
    in_place_only: bool,
    /// Whether an `∧`, `∨` or `↔` has been looked into.
    joined: bool,
}

/// `prop`'s [`Shape`], binding each operand found (in `cx`, and in `found`)
/// as it goes. `outer` is the environment `prop` is in. Only equations,
/// applications of definitions, `∧`, `∨` and `↔` are looked into; anything
/// else is kept. `skippable`: at run time `prop` may not be decided at all,
/// as the right side of an `∧` whose left side is false isn't.
fn shape(
    cx: &mut Ctx,
    outer: &[Value],
    prop: &Term,
    skippable: bool,
    found: &mut Operands,
) -> Result<Shape> {
    let g = cx.g();
    match prop.strip_loc() {
        Term::Eq(Some(ty), a, b) => {
            let dom = eval(&g, outer, ty)?;
            let a = operand(cx, outer.len(), &dom, a, false, skippable, found)?;
            let b = operand(cx, outer.len(), &dom, b, false, skippable, found)?;
            Ok(Shape::Eq(ty.clone(), Box::new(a), Box::new(b)))
        }
        term @ Term::App(..) => {
            let (head, args) = term.spine();
            let Term::Def(id) = head.strip_loc() else {
                return Ok(Shape::Kept(term.clone()));
            };
            let mut ty = crate::kernel::def_ty(&g, *id)?;
            let skippable = skippable || (found.joined && may_skip(cx, *id));
            let before = found.operands.len();
            let mut built = Shape::Kept(head.clone());
            for arg in args {
                let Value::Pi(_, icit, dom, cod, _) = force(&g, ty)? else {
                    return Ok(Shape::Kept(term.clone()));
                };
                let bound = found.operands.len();
                let part = match force(&g, (*dom).clone())? {
                    // A proposition or type: looked into.
                    Value::Sort(_) => shape(cx, outer, arg, skippable, found)?,
                    // Its type may mention an operand bound before it, which
                    // it must then be typed by.
                    _ if icit == Icit::Explicit || bound > before => {
                        let follows = bound > before;
                        operand(cx, outer.len(), &dom, arg, follows, skippable, found)?
                    }
                    _ => Shape::Kept(arg.clone()),
                };
                let now = found.operands.len();
                ty = if now > bound {
                    cod.apply(&g, cx.eval(&part.build(cx, now)?)?)?
                } else {
                    cod.apply_lazy(&g, || eval(&g, outer, arg))?
                };
                built = Shape::App(Box::new(built), Box::new(part), icit);
            }
            Ok(built)
        }
        Term::Data(d, sides) if sides.len() == 2 => {
            let reg = g.env.registry();
            // `↔` needs both sides whatever the left one is.
            let skips = reg.is_data(Builtin::And, *d) || reg.is_data(Builtin::Or, *d);
            if !skips && !reg.is_data(Builtin::Iff, *d) {
                return Ok(Shape::Kept(prop.clone()));
            }
            found.joined = true;
            let left = shape(cx, outer, &sides[0], skippable, found)?;
            let right = shape(cx, outer, &sides[1], skippable || skips, found)?;
            Ok(Shape::Joined(*d, vec![left, right]))
        }
        _ => Ok(Shape::Kept(prop.clone())),
    }
}

/// Whether definition `id` is itself an `∧` or `∨` of its parameters
/// (`Both p q := p ∧ q`), so may not need one of its arguments.
fn may_skip(cx: &Ctx, id: DefId) -> bool {
    let g = cx.g();
    let def = g.def(id);
    let Some(body) = def.computing_body() else {
        return false;
    };
    let mut body = body.strip_loc();
    while let Term::Lam(_, _, inner, _) = body {
        body = inner.strip_loc();
    }
    let reg = g.env.registry();
    matches!(body, Term::Data(d, _) if reg.is_data(Builtin::And, *d) || reg.is_data(Builtin::Or, *d))
}

/// An operand `arg : dom` of a proposition, in the scope of the first
/// `outer` variables: bound as the next variable, unless it's cheap.
/// `follows`: `dom` may mention an operand bound already. If it does, a cheap
/// one is bound too, since in the proposition with that operand bound it
/// would have another type.
///
/// Application is strict, so a bound operand is always computed. One that
/// is `skippable` (see [`shape`]) must not be: it is put in place if it can
/// be ([`Bound::in_place`]), and otherwise bound as `() => arg`, and called where it's used.
fn operand(
    cx: &mut Ctx,
    outer: usize,
    dom: &Value,
    arg: &Term,
    follows: bool,
    skippable: bool,
    found: &mut Operands,
) -> Result<Shape> {
    // A number literal waiting for its type (K4) is kept as a literal is:
    // its placeholder becomes the literal (step 4.3).
    let cheap = cheap(arg) && !costly_let(cx, outer, arg);
    if (cheap && !follows) || crate::queue::waiting_literal(cx.e, arg) {
        return Ok(Shape::Kept(arg.clone()));
    }
    let i = found.operands.len();
    let mut dom_term = cx.quote_or_written(dom)?;
    let typed_by: Vec<usize> = (0..i).filter(|j| dom_term.mentions(i - 1 - j)).collect();
    if cheap && typed_by.is_empty() {
        return Ok(Shape::Kept(arg.clone()));
    }
    let name: Name = format!("%{i}").as_str().into();
    let in_place = stuck(cx, outer, arg) && typed_by.iter().all(|&j| found.in_place[j]);
    let (ty, operand, shape) = if skippable && !in_place {
        let g = cx.g();
        let unit = Term::data(builtin_data(cx, Builtin::Unit)?, Vec::new());
        dom_term = Term::Pi(
            "_".into(),
            Icit::Explicit,
            Rc::new(unit),
            Rc::new(dom_term.shift(&g, 1, 0)?),
            ProofMark::Unknown,
        );
        let delayed = Term::Lam(
            "_".into(),
            Icit::Explicit,
            Rc::new(arg.shift(&g, 1, 0)?),
            ProofMark::Unknown,
        );
        (cx.eval(&dom_term)?, delayed, Shape::Delayed(i))
    } else {
        found.in_place_only |= skippable;
        (dom.clone(), arg.clone(), Shape::Operand(i))
    };
    found.binders.push((name.clone(), dom_term));
    cx.bind_hidden(name, ty);
    found.operands.push(operand);
    found.in_place.push(in_place);
    Ok(shape)
}
