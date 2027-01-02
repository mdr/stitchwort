//! Which of its failures a `cases` reports (SW-8888).
//!
//! `cases` makes several tries ([`crate::cases`]), and when all fail there is
//! an error for each. Which tries ran out of steps, and which were cut short,
//! can change with a few steps more or fewer. What the reader is told mustn't,
//! so it goes by what the failures say. The order of preference:
//!
//! 0. A case left open that shows that the goal is false
//!    ([`crate::cases`]'s `refuted`): no try is made after it.
//! 1. A part of the goal that nothing can prove, whatever is split next
//!    ([`CasesFailure::Unprovable`], found by [`settled`]). Of several, the
//!    first try's, which follows the goal as it is written. The notes that a
//!    later try was cut short are left out: with all its steps it would have
//!    failed too.
//! 2. A case left open, with nothing left to split ([`CasesFailure::Open`]):
//!    what the latest such try says.
//! 3. Running out of cases or steps ([`CasesFailure::RanOut`]). Of several, the
//!    first that names a part it left open before ([`CasesFailure::RanOutOpen`]),
//!    also before a case left open whose goal wasn't all known
//!    ([`CasesFailure::OpenUnknown`]).
//!
//! 1, and which of 3, is chosen here ([`Failures::report`]), once every try has
//! failed. 2 and 3 are told apart as the tries go (`cases::later_error`, `cases::all_tries`).
//!
//! Only the words are chosen. What the callers of a `cases` go by, and which
//! try is made next, is the error's *kind*, so the kind stays that of the error
//! the tries came to. An error that isn't `cases`' own, such as the one of the
//! term after `then`, stays as it is.

use std::cell::RefCell;
use std::sync::OnceLock;

use num_bigint::BigUint;
use stitchwort_core::value::{Elim, Head, conv, eval, force};
use stitchwort_core::{DataId, Sort, Term, Value};
use stitchwort_core::{Ev, native};
use stitchwort_syntax::{CasesFailure, Diagnostic};

use crate::check::{Ctx, Result};

/// What the failed tries of one `cases` say, as far as [the order](self) needs
/// it.
#[derive(Default)]
pub(crate) struct Failures {
    unprovable: RefCell<Option<Diagnostic>>,
    ran_out_open: RefCell<Option<Diagnostic>>,
    /// What the near try left open, as the message of a note.
    near: RefCell<Option<Diagnostic>>,
    /// The error about a case that shows that the goal is false.
    refuted: RefCell<Option<Diagnostic>>,
}

impl Failures {
    /// A try failed with `error`, about a case that shows that the goal is false
    /// if `refuted`.
    pub(crate) fn note(&self, error: &Diagnostic, refuted: bool) {
        if refuted {
            (self.refuted.borrow_mut()).get_or_insert_with(|| error.clone());
        }
        let first = match error.cases_failure() {
            Some(CasesFailure::Unprovable) => &self.unprovable,
            Some(CasesFailure::RanOutOpen) => &self.ran_out_open,
            _ => return,
        };
        first.borrow_mut().get_or_insert_with(|| error.clone());
    }

    /// The error that every further try would come to, where a case showed that
    /// the goal is false.
    pub(crate) fn refuted(&self) -> Option<Diagnostic> {
        self.refuted.borrow().clone()
    }

    /// Takes [`Failures::refuted`] over from `tried`, those of a try whose other
    /// errors aren't reported.
    pub(crate) fn take_refuted(&self, tried: &Failures) {
        if let Some(error) = tried.refuted() {
            self.note(&error, true);
        }
    }

    /// The near try failed with `error`: where it left a case open, that is a
    /// note on an error that says little else.
    pub(crate) fn note_near(&self, error: Diagnostic) {
        if error.cases_failure() == Some(CasesFailure::Open) {
            *self.near.borrow_mut() = Some(error);
        }
    }

    /// The error to report where the tries came to `error`.
    pub(crate) fn report(&self, error: Diagnostic) -> Diagnostic {
        if crate::undo::fatal(&error) {
            return error;
        }
        if let Some(refuted) = self.refuted() {
            return refuted;
        }
        if error.cases_failure().is_none() {
            return error;
        }
        let says_little = matches!(
            error.cases_failure(),
            Some(CasesFailure::RanOut | CasesFailure::OpenUnknown)
        );
        let ran_out_open = self.ran_out_open.take().filter(|_| says_little);
        match self.unprovable.take().or(ran_out_open) {
            Some(telling) => {
                crate::trace::error_replaced(&telling, &error);
                telling.with_kind(error.kind)
            }
            None => match self.near.take().filter(|_| says_little) {
                Some(near) => error.with_note(near.message.clone()),
                None => error,
            },
        }
    }
}

/// How deep [`Look::apart`] looks into two values, and [`endless_type`] into a
/// type.
const DEPTH: usize = 16;

/// What [`settled`] finds of the proofs of a part of an open case's goal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Proof {
    /// There is none.
    None,
    /// There is none, unless what a computation gave in this case is something
    /// that it never gives: a lemma might say so, and no split does.
    OnlyIfImpossible,
    /// Not known: there may be one that `cases` didn't find.
    Maybe,
}

impl Proof {
    /// Whether nothing that `cases` does leads to one.
    pub(crate) fn settled(self) -> bool {
        self != Proof::Maybe
    }
}

/// A part of an open case's goal that is a call of a variable, `rule m`, and
/// what its note says of it.
pub(crate) struct ByVariable {
    /// The part, and the level of the variable.
    pub(crate) part: Value,
    pub(crate) predicate: usize,
    /// The part and the variable as they are shown.
    pub(crate) shown: String,
    pub(crate) name: String,
    /// A fact in scope about the variable: what it is called, and what it says.
    pub(crate) fact: String,
    /// The definition that asks this of every such variable.
    pub(crate) asked_by: Option<String>,
}

impl ByVariable {
    /// The note on the part, which claims no more than `proof` says.
    pub(crate) fn note(&self, proof: Proof) -> String {
        let ByVariable {
            shown, name, fact, ..
        } = self;
        let about_another = format!(
            "`{name}` is a variable, so only a fact about `{name}` can, and what is in scope is \
             about another value, `{fact}`"
        );
        let note = match proof {
            Proof::None => format!("nothing proves `{shown}`: {about_another}"),
            Proof::OnlyIfImpossible => format!(
                "nothing proves `{shown}`, unless this case can't happen: {about_another}. The \
                 case says what a computation gave, and only a theorem about that computation \
                 could show that it never does"
            ),
            Proof::Maybe => format!(
                "`cases` didn't find a proof of `{shown}`: `{name}` is a variable, so one has to \
                 come from a fact about `{name}`, such as `{fact}` if the two are about the same \
                 value, or from facts that can't all be true"
            ),
        };
        match &self.asked_by {
            Some(definition) => format!(
                "{note}. `{definition}` asks this of every `{name}`: `stitchwort doc {definition}` \
                 says when that can be proved"
            ),
            None => note,
        }
    }
}

/// Whether a split can lead to a proof of `part`, where it is a
/// part of an open case's goal that is `P a`, with `P` the variable at level
/// `predicate`, which is no fact in scope.
///
/// If not, there is none in some case that the splits make.
///
/// Only a fact about `P` proves that, since `P` may be anything, such as "is
/// not `a`". So it is certain where nothing speaks against that `P`:
/// - what is in scope is facts `P b`, the equations of the splits made, and
///   values. An implication or a `∀` might give `P a`; and any other
///   proposition might make `a` and `b` the same (`n ≤ m` and `m ≤ n`), or say
///   that the case can't happen. So might a value that holds a proof, or one of
///   a type that has none, such as a function to `Empty`: each value's type has
///   some value whatever the others are ([`free`]);
/// - in none of those facts is `b` the same as `a` in every case still to come
///   ([`Look::apart`]);
/// - nothing in `part` waits for a call that is sealed here, which a theorem of
///   its home may say more of.
///
/// The equation of a split can say that `a` is what a computation gave. Such a
/// computation waits for nothing that `cases` can split, or the case wouldn't
/// have been left open: so however much is split, `a` stays unknown.
///
/// A lemma may say more of the computation, even that it never gives what the case
/// says, which `cases` can't find: [`Proof::OnlyIfImpossible`].
///
/// `facts` are the levels of the variables that can be referred to.
pub(crate) fn settled(cx: &Ctx, part: &Value, predicate: usize, facts: &[usize]) -> Result<Proof> {
    let g = cx.g();
    let mut known = Vec::new();
    let mut computed = false;
    for level in (0..cx.level()).filter(|&l| crate::cases::is_equation(cx, l)) {
        if let Value::Eq(_, a, b) = force(&g, cx.types[level].clone())? {
            for side in [&a, &b] {
                match seen(&g, side)? {
                    Seen::Unknown(level, path) => known.push((level, path)),
                    Seen::Other => computed = true,
                    Seen::Made(..) | Seen::Number(..) => {}
                }
            }
        }
    }
    let mut given = Vec::new();
    for &level in facts {
        let ty = &cx.types[level];
        if let Some(arguments) = arguments(&g, ty, predicate)? {
            given.push(arguments);
        } else if !crate::cases::is_equation(cx, level)
            && (crate::cases::is_proposition(cx, ty)? || !free(cx, ty)?)
        {
            return Ok(Proof::Maybe);
        }
    }
    let Some(wanted) = arguments(&g, part, predicate)? else {
        return Ok(Proof::Maybe);
    };
    if !crate::seals::waits_at(cx, part)?.is_empty() {
        return Ok(Proof::Maybe);
    }
    let look = Look { cx, known };
    for given in &given {
        let mut differ = false;
        for (a, b) in wanted.iter().zip(given) {
            differ = differ || look.apart(a, b, DEPTH)?;
        }
        if !differ {
            return Ok(Proof::Maybe);
        }
    }
    Ok(match computed {
        true => Proof::OnlyIfImpossible,
        false => Proof::None,
    })
}

/// Whether a variable of type `ty` may be something whatever the other variables
/// of the context are: `ty` has a value, and mentions no variable but types and
/// predicates.
fn free(cx: &Ctx, ty: &Value) -> Result<bool> {
    let g = cx.g();
    let written = stitchwort_core::value::quote_as_written(&g, cx.level(), ty)?;
    for (term, under) in written.subterms() {
        if let Term::Var(i) = term
            && let Some(level) = (i.checked_sub(under)).map(|i| cx.level() - 1 - i)
            && gives(&g, cx.level(), &cx.types[level])?.is_none()
        {
            return Ok(false);
        }
    }
    has_value(&g, cx.level(), ty, DEPTH, Some(cx))
}

/// `Type` or `Prop` where `ty` is that, or the type of functions to it.
fn gives(g: &Ev, mut level: usize, ty: &Value) -> Result<Option<Sort>> {
    let mut ty = force(g, ty.clone())?;
    while let Value::Pi(_, _, _, to, mark) = &ty {
        ty = force(g, to.open(g, level, mark)?)?;
        level += 1;
    }
    Ok(match ty {
        Value::Sort(sort) => Some(sort),
        _ => None,
    })
}

/// Whether the variable at `level`, or what it gives, is a type and not a
/// proposition. No if it isn't one of the context's.
fn is_type_variable(cx: &Ctx, level: usize) -> Result<bool> {
    let Some(ty) = cx.types.get(level) else {
        return Ok(false);
    };
    Ok(gives(&cx.g(), cx.level(), ty)?.is_some_and(|sort| sort != Sort::Prop))
}

/// Whether `ty` surely has a value, as far as `depth` types in one another tell.
/// With the context of a theorem as `about`, a type that it is about every one
/// of may have one, which is enough, and proofs aren't looked for.
///
/// Depth: at most `depth` frames, one for each type in another.
pub(crate) fn has_value(
    g: &Ev,
    level: usize,
    ty: &Value,
    depth: usize,
    about: Option<&Ctx>,
) -> Result<bool> {
    g.machine.budget.step()?;
    if depth == 0 {
        return Ok(false);
    }
    match force(g, ty.clone())? {
        Value::Sort(_) => Ok(true),
        Value::Neutral(Head::Var(level, ..), _) => match about {
            Some(cx) => is_type_variable(cx, level),
            None => Ok(false),
        },
        Value::Eq(_, a, b) if about.is_none() => Ok(conv(g, level, &a, &b)?),
        Value::Pi(_, _, _, to, mark) => {
            let to = to.open(g, level, mark)?;
            has_value(g, level + 1, &to, depth - 1, about)
        }
        Value::Data(d, _) => {
            let data = g.data(d);
            if (about.is_some() && data.sort() == Sort::Prop) || !data.indices().is_empty() {
                return Ok(false);
            }
            'ctors: for (c, ctor) in data.ctors().iter().enumerate() {
                for field in 0..ctor.fields.len() {
                    let has = match field_type(g, ty, c, field)? {
                        Some(ty) => has_value(g, level, &ty, depth - 1, about)?,
                        None => false,
                    };
                    if !has {
                        continue 'ctors;
                    }
                }
                return Ok(true);
            }
            Ok(false)
        }
        _ => Ok(false),
    }
}

/// The arguments of `ty` if it is a call of the variable at `predicate`.
fn arguments(g: &Ev, ty: &Value, predicate: usize) -> Result<Option<Vec<Value>>> {
    let Value::Neutral(Head::Var(level, ..), spine) = force(g, ty.clone())? else {
        return Ok(None);
    };
    if level != predicate {
        return Ok(None);
    }
    Ok(spine
        .iter()
        .map(|elim| match elim {
            Elim::App(value, _) => Some(value.clone()),
            Elim::J { .. } | Elim::Proj(..) => None,
        })
        .collect())
}

/// What [`Look`] sees of a value.
enum Seen {
    /// A constructor's, with its fields.
    Made(DataId, usize, Vec<Value>),
    /// A number: this many more than the value, or than nothing.
    Number(BigUint, Option<Value>),
    /// A variable, or a field of one (the path to it, from the variable out).
    Unknown(usize, Vec<usize>),
    /// A computation that waits, a function or a proof: nothing is known.
    Other,
}

fn seen(g: &Ev, value: &Value) -> Result<Seen> {
    Ok(match force(g, value.clone())? {
        Value::Ctor(d, c, fields) if g.data(d).sort() != Sort::Prop => {
            Seen::Made(d, c, fields.to_vec())
        }
        Value::Neutral(Head::Var(level, _, mark), spine) if !mark.is_proof() => {
            let path: Option<Vec<usize>> = (spine.iter())
                .map(|elim| match elim {
                    Elim::Proj(_, field) => Some(*field),
                    Elim::App(..) | Elim::J { .. } => None,
                })
                .collect();
            path.map_or(Seen::Other, |path| Seen::Unknown(level, path))
        }
        number @ (Value::Nat(_) | Value::NatAdd(..)) => {
            let (more, than) = native::view(g, &number)?;
            Seen::Number(more, than)
        }
        Value::Chars(chars) if let Some(text) = &g.env.builtins().text => {
            let (ctor, fields) = stitchwort_core::chars::split(text, &chars);
            Seen::Made(text.list, ctor, fields)
        }
        _ => Seen::Other,
    })
}

/// How two values are compared in an open case.
struct Look<'a, 'e> {
    cx: &'a Ctx<'e>,
    /// The variables, and fields of them, that a split says what they are.
    known: Vec<(usize, Vec<usize>)>,
}

impl Look<'_, '_> {
    /// Whether `a` and `b`, as far as they are known, differ in some case
    /// however their variables are split: at some place one is made by another
    /// constructor than the other, or one is unknown, may have any of
    /// endlessly many values ([`Look::endless`]), and the other is another one.
    ///
    /// Depth: at most `depth` frames, one for each constructor around the place,
    /// and one for a number there.
    fn apart(&self, a: &Value, b: &Value, depth: usize) -> Result<bool> {
        let g = self.cx.g();
        g.machine.budget.step()?;
        match (seen(&g, a)?, seen(&g, b)?) {
            (Seen::Made(d, c, xs), Seen::Made(e, k, ys)) => {
                if d != e || c != k {
                    return Ok(d == e);
                }
                if depth == 0 {
                    return Ok(false);
                }
                for (x, y) in xs.iter().zip(&ys) {
                    if self.apart(x, y, depth - 1)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            (Seen::Made(d, _, fields), Seen::Unknown(level, path))
            | (Seen::Unknown(level, path), Seen::Made(d, _, fields)) => {
                if g.data(d).ctors().len() > 1 {
                    return self.endless(level, &path);
                }
                // A record against its fields.
                for (i, field) in fields.iter().enumerate() {
                    if let Seen::Unknown(other, at) = seen(&g, field)?
                        && !(other == level && at.split_last() == Some((&i, &path[..])))
                        && self.endless(other, &at)?
                    {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            (Seen::Unknown(x, at), Seen::Unknown(y, there)) => Ok(
                (x, &at) != (y, &there) && (self.endless(x, &at)? || self.endless(y, &there)?)
            ),
            (Seen::Number(a, x), Seen::Number(b, y)) => {
                let both = a.clone().min(b.clone());
                let (a, b) = (a - &both, b - &both);
                match (&x, &y) {
                    (None, None) => Ok(a != b),
                    // At least so many, and fewer.
                    (None, Some(_)) if b != BigUint::ZERO => Ok(true),
                    (Some(_), None) if a != BigUint::ZERO => Ok(true),
                    _ if depth == 0 => Ok(false),
                    _ => {
                        let (a, b) = (native::from_view(a, x), native::from_view(b, y));
                        self.apart(&a, &b, depth - 1)
                    }
                }
            }
            // Of zero and the others, as of any two constructors.
            (Seen::Number(..), Seen::Unknown(level, path))
            | (Seen::Unknown(level, path), Seen::Number(..)) => self.endless(level, &path),
            _ => Ok(false),
        }
    }

    /// Whether the variable at `level`, or the field of it that `path` leads to,
    /// may have any of endlessly many values. (`cases` splits one that may have
    /// a few, so it isn't in a case left open.)
    fn endless(&self, level: usize, path: &[usize]) -> Result<bool> {
        if self
            .known
            .iter()
            .any(|(l, at)| *l == level && path.starts_with(at))
        {
            return Ok(false);
        }
        let g = self.cx.g();
        let mut ty = self.cx.types[level].clone();
        for &field in path {
            if holds_proof(self.cx, &ty)? {
                return Ok(false);
            }
            let Some(next) = field_type(&g, &ty, 0, field)? else {
                return Ok(false);
            };
            ty = next;
        }
        endless_type(self.cx, ty, DEPTH)
    }
}

/// The type of field `field` of constructor `ctor` of `ty`, unless it goes by
/// the fields before it.
fn field_type(g: &Ev, ty: &Value, ctor: usize, field: usize) -> Result<Option<Value>> {
    let Value::Data(d, args) = force(g, ty.clone())? else {
        return Ok(None);
    };
    let data = g.data(d);
    let Some((_, ty)) = (data.ctors().get(ctor)).and_then(|ctor| ctor.fields.get(field)) else {
        return Ok(None);
    };
    if (0..field).any(|earlier| ty.mentions(earlier)) {
        return Ok(None);
    }
    // Nothing in it reads what stands for the fields before it.
    let env: Vec<Value> = (args[..data.params().len()].iter().cloned())
        .chain(std::iter::repeat_n(Value::Refl, field))
        .collect();
    Ok(Some(eval(g, &env, ty)?))
}

/// Whether `ty` has no end of values: it is recursive, or a field is of such a
/// type, or it is a type that the theorem is about every one of. No few facts
/// are about all the values of such a type. Not one that holds a proof, which
/// may leave it only a few.
///
/// Depth: at most `depth` frames, one for each type in another.
fn endless_type(cx: &Ctx, ty: Value, depth: usize) -> Result<bool> {
    let g = &cx.g();
    g.machine.budget.step()?;
    let d = match force(g, ty.clone())? {
        Value::Neutral(Head::Var(level, ..), _) => return is_type_variable(cx, level),
        Value::Data(d, _) => d,
        _ => return Ok(false),
    };
    let data = g.data(d);
    if data.sort() == Sort::Prop || !data.indices().is_empty() {
        return Ok(false);
    }
    if depth == 0 || holds_proof(cx, &ty)? {
        return Ok(false);
    }
    if crate::cases::is_recursive(data) {
        return Ok(true);
    }
    for (c, ctor) in data.ctors().iter().enumerate() {
        for field in 0..ctor.fields.len() {
            if let Some(ty) = field_type(g, &ty, c, field)?
                && endless_type(cx, ty, depth - 1)?
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// Whether a field of the type `ty` is a proof, or of a type that goes by the
/// fields before it, which may be one.
fn holds_proof(cx: &Ctx, ty: &Value) -> Result<bool> {
    let g = &cx.g();
    let Value::Data(d, _) = force(g, ty.clone())? else {
        return Ok(false);
    };
    for (c, ctor) in g.data(d).ctors().iter().enumerate() {
        for field in 0..ctor.fields.len() {
            let proof = match field_type(g, ty, c, field)? {
                Some(ty) => match force(g, ty)? {
                    Value::Eq(..) => true,
                    Value::Data(d, _) => g.data(d).sort() == Sort::Prop,
                    Value::Neutral(Head::Var(level, ..), _) => !is_type_variable(cx, level)?,
                    // A function may give one.
                    Value::Pi(..) => true,
                    _ => false,
                },
                None => true,
            };
            if proof {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// How many of its steps a try of `cases` has, and how many of those that the
/// last tries share, in per cent (`STITCHWORT_CASES_STEPS`, `100` or `100,105`):
/// to show that what a `cases` that fails reports doesn't hang on a few.
fn per_cent() -> (u64, u64) {
    static PER_CENT: OnceLock<(u64, u64)> = OnceLock::new();
    *PER_CENT.get_or_init(|| {
        let set = std::env::var("STITCHWORT_CASES_STEPS").unwrap_or_default();
        let (one, shared) = set.split_once(',').unwrap_or((&set, &set));
        (one.parse().unwrap_or(100), shared.parse().unwrap_or(100))
    })
}

/// `steps`, the limit of one try, as [`per_cent`] has it.
pub(crate) fn of_one_try(steps: u64) -> u64 {
    steps / 100 * per_cent().0
}

/// `steps`, those that the last tries share, as [`per_cent`] has it.
pub(crate) fn of_the_last_tries(steps: u64) -> u64 {
    steps / 100 * per_cent().1
}

#[cfg(test)]
mod tests {
    use super::*;
    use stitchwort_syntax::Kind;

    fn open(message: &str) -> Diagnostic {
        Diagnostic::error("E-CASES", message).with_cases_failure(CasesFailure::Open)
    }

    fn ran_out(message: &str) -> Diagnostic {
        Diagnostic::cases_budget(message).with_cases_failure(CasesFailure::RanOut)
    }

    /// What is reported where the tries failed with `noted` and came to `last`.
    fn reported(noted: &[&Diagnostic], last: Diagnostic) -> (String, Kind) {
        let said = Failures::default();
        noted.iter().for_each(|error| said.note(error, false));
        let error = said.report(last);
        (error.message.clone(), error.kind)
    }

    #[test]
    fn what_nothing_can_prove_is_reported_whatever_the_other_tries_came_to() {
        let first = ran_out("first").with_cases_failure(CasesFailure::Unprovable);
        let second = open("second").with_cases_failure(CasesFailure::Unprovable);
        // The kind, which the callers go by, is that of the last error.
        for (last, kind) in [
            (open("only stuck"), Kind::Other),
            (ran_out("only ran out"), Kind::CasesBudget),
            (second.clone(), Kind::Other),
        ] {
            let noted = [&ran_out("a"), &first, &open("b"), &second];
            assert_eq!(reported(&noted, last), ("first".to_string(), kind));
        }
    }

    #[test]
    fn without_such_a_part_the_error_is_the_one_the_tries_came_to() {
        let noted = [&ran_out("a"), &open("b")];
        assert_eq!(reported(&noted, open("c")), ("c".to_string(), Kind::Other));
    }

    #[test]
    fn running_out_after_a_part_stayed_open_is_said_before_running_out() {
        let part = ran_out("part").with_cases_failure(CasesFailure::RanOutOpen);
        let unknown = open("unknown").with_cases_failure(CasesFailure::OpenUnknown);
        for (last, told, kind) in [
            (ran_out("a"), "part", Kind::CasesBudget),
            (unknown, "part", Kind::Other),
            (open("known"), "known", Kind::Other),
        ] {
            let noted = [&ran_out("b"), &part];
            assert_eq!(reported(&noted, last), (told.to_string(), kind));
        }
    }

    #[test]
    fn an_error_of_the_term_after_then_stays() {
        let unprovable = open("a").with_cases_failure(CasesFailure::Unprovable);
        let own = Diagnostic::error("E-TYPE-MISMATCH", "own");
        assert_eq!(
            reported(&[&unprovable], own),
            ("own".to_string(), Kind::Other)
        );
    }
}
