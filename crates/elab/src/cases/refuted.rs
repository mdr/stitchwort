//! Whether the case that a try of a `cases` left open shows that the goal is
//! false (SW-9370, docs/proposals/cases-order.md, "A false goal").
//!
//! A try goes on after its first open case, and others follow it, each with all
//! its steps: for a goal that is true, one of them may close what this one left
//! open. For one that is false none can, and values show that it is: if every
//! fact in scope holds at them and the goal doesn't, a proof of the goal there
//! would prove something false. So the `cases` stops, and that case is what it
//! reports.
//!
//! The values are looked for in the open case, whose splits say what the values
//! have to be for the goal to be open. What is left to choose is few small
//! values, and a fact `f x = Some y` gives `y` once `x` is chosen. Everything is
//! then decided as `cases` decides a case, with no variable left. What counts is
//! the goal that the `cases` was asked for and the facts around it: where nothing
//! decides one of them, or its test doesn't compute, or no value is made here for
//! a variable, the values show nothing. Then every try is made.
//!
//! [`crate::counterexample`] looks for the same of a whole theorem once it has
//! failed, in more steps and among more values. It can't be asked in the middle
//! of a check, nor about a goal inside a proof.

use std::cell::RefCell;
use std::rc::Rc;

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{conv, eval, force};
use stitchwort_core::{BigUint, DataId, ProofMark, Sort, Term, Value};

use super::{Last, Run, is_proposition};
use crate::auto::Marks;
use crate::check::{Ctx, Result};
use crate::matching::free_levels;
use crate::undo::Snapshot;

/// The evaluation steps of one look.
const STEPS: u64 = 100_000;

/// How many cases that one try leaves open are looked at: the first can be one
/// that never happens.
const LOOKS: usize = 3;

/// How many values of each type are tried: few of each first.
const WIDTHS: [usize; 3] = [2, 4, 8];

/// How deep a value is in others.
const DEPTH: usize = 6;

/// The most variables and facts a case has to be looked at.
const MOST_LEVELS: usize = 200;

/// Whether values show that `goal`, which `run` leaves open in this case, is
/// false. On the side: its steps are nobody's, and it leaves nothing behind.
#[inline(never)]
pub(super) fn shows_false(cx: &mut Ctx, run: &Run, goal: &Value) -> bool {
    if run.looks.get() >= LOOKS
        // A later try comes to cases that the first or the near one has shown.
        || run.thrifty
        || !run.or_first
        || run.last != Last::No
        || run.outer.is_some()
        // `t` may use what is only assumed, which may be false.
        || run.body.is_some() && cx.e.any_assumption()
        || cx.level() > MOST_LEVELS
    {
        return false;
    }
    run.looks.set(run.looks.get() + 1);
    let e = cx.e;
    let g = cx.g();
    let budget = &g.machine.budget;
    let snapshot = Snapshot::take(cx);
    let marks = Marks::of(e);
    let mut steps = STEPS;
    let found = crate::known_arms::uncounted_note(e, || {
        budget.aside(budget.limits(), || {
            crate::check::within_read_work(&g, || {
                budget.limited(&mut steps, || look(cx, run, goal))
            })
        })
    });
    snapshot.restore(cx);
    marks.put_back(e);
    match found {
        Ok(found) => found.flatten().unwrap_or(false),
        Err(error) => {
            crate::trace::error_dropped(&error, "read on the side");
            crate::undo::recovered(cx);
            false
        }
    }
}

fn look(cx: &mut Ctx, run: &Run, goal: &Value) -> Result<bool> {
    let Some(search) = Search::of(cx, run.asked.0.len(), goal)? else {
        return Ok(false);
    };
    for width in WIDTHS {
        if let Some(values) = search.solve(vec![None; search.levels.len()], width)? {
            return search.refutes(&values, &run.asked);
        }
        search.closed.borrow_mut().clear();
        search.made.borrow_mut().clear();
    }
    Ok(false)
}

/// What a variable of the context is, its terms in the context.
enum Role {
    /// A value of this type, to be chosen.
    Chosen(Term),
    /// This value.
    Is(Term),
    /// A proof of this, which has to hold, and how to decide it; without that it
    /// is asked at the values.
    Fact(Term, Option<Decision>),
    /// A proof of this, which nothing decides: a fact of the case's own, as it
    /// then only isn't used to look ([`Search::refutes`] asks for the others).
    Undecided(Term),
}

impl Role {
    fn term(&self) -> &Term {
        match self {
            Role::Chosen(term) | Role::Is(term) | Role::Fact(term, _) | Role::Undecided(term) => {
                term
            }
        }
    }
}

/// How a proposition of the case is decided at any values: found once, as
/// finding it takes far more steps than computing it.
struct Decision {
    decision: Term,
    /// The proposition's proof where the decision says yes.
    proof: Term,
}

/// What is known of how to decide a proposition before its variables have values.
enum Found {
    Decision(Decision),
    /// There is a decision, but it uses facts that the proposition doesn't
    /// mention, such as the one that it is the type of.
    ByFacts,
    Nothing,
}

impl Found {
    fn of(cx: &mut Ctx, prop: &Value, mentions: &[usize]) -> Result<Found> {
        let n = cx.level();
        Ok(match Decision::of(cx, prop)? {
            None => Found::Nothing,
            Some(found) => {
                let own = free_levels(&found.decision, n);
                match own.iter().all(|level| mentions.contains(level)) {
                    true => Found::Decision(found),
                    false => Found::ByFacts,
                }
            }
        })
    }
}

impl Decision {
    fn of(cx: &mut Ctx, prop: &Value) -> Result<Option<Decision>> {
        let decision = crate::undo::attempt(cx, |cx| crate::auto::decide(cx, prop, 0))?;
        decision
            .map(|decision| {
                let proof = crate::auto::from_yes(cx, prop, decision.clone())?;
                Ok(Decision { decision, proof })
            })
            .transpose()
    }
}

struct Level {
    role: Role,
    /// The variables its term mentions, by level.
    mentions: Vec<usize>,
}

/// The values chosen so far, by level.
type Chosen = Vec<Option<Value>>;

/// The values to choose from, the smallest first.
type Values = Rc<[Value]>;

struct Search<'a, 'e> {
    cx: &'a Ctx<'e>,
    levels: Vec<Level>,
    /// How many of them are around the `cases`.
    around: usize,
    goal: Term,
    goal_decision: Option<Decision>,
    goal_mentions: Vec<usize>,
    /// Numbers that the case mentions, and those after them.
    numbers: Vec<BigUint>,
    /// The values of the variables whose types mention no other, by level.
    closed: RefCell<Vec<(usize, Values)>>,
    /// The values of the types with no arguments, by how deep they may be.
    made: RefCell<Vec<((DataId, usize), Values)>>,
}

impl<'a, 'e> Search<'a, 'e> {
    /// The search for values of the variables of `cx`, the first `around` of
    /// them from outside the `cases`, or `None` if no values would say anything:
    /// a fact from there, or the goal, can't be decided at any.
    fn of(cx: &'a mut Ctx<'e>, around: usize, goal: &Value) -> Result<Option<Self>> {
        let n = cx.level();
        let mut levels = Vec::with_capacity(n);
        for level in 0..n {
            let ty = cx.types[level].clone();
            let written = cx.quote_folded(&ty)?;
            let mut mentions = free_levels(&written, n);
            let role = if !crate::matching::is_var(&cx.env[level], level) {
                let value = cx.quote_folded(&cx.env[level])?;
                mentions = free_levels(&value, n);
                Role::Is(value)
            } else if is_proposition(cx, &ty)? {
                // Two sides that compute to the same need no procedure.
                let found = match written.strip_loc() {
                    Term::Eq(..) => Found::ByFacts,
                    _ => Found::of(cx, &ty, &mentions)?,
                };
                match found {
                    Found::Decision(decision) => Role::Fact(written, Some(decision)),
                    Found::ByFacts => Role::Fact(written, None),
                    Found::Nothing if level < around => return Ok(None),
                    Found::Nothing => Role::Undecided(written),
                }
            } else {
                Role::Chosen(written)
            };
            levels.push(Level { role, mentions });
        }
        let written = cx.quote_folded(goal)?;
        let goal_mentions = free_levels(&written, n);
        let goal_decision = match Found::of(cx, goal, &goal_mentions)? {
            Found::Decision(decision) => Some(decision),
            Found::ByFacts => None,
            Found::Nothing if matches!(written.strip_loc(), Term::Eq(..)) || is_void(cx, goal)? => {
                None
            }
            Found::Nothing => return Ok(None),
        };
        let goal = written;
        let mut numbers: Vec<BigUint> = (0..3u32).map(BigUint::from).collect();
        let terms = levels.iter().map(|level| level.role.term());
        for term in std::iter::once(&goal).chain(terms) {
            for (part, _) in term.subterms() {
                if let Term::Nat(n) = part {
                    for n in [(**n).clone(), &**n + 1u32] {
                        if !numbers.contains(&n) {
                            numbers.push(n);
                        }
                    }
                }
            }
        }
        Ok(Some(Search {
            cx,
            levels,
            around,
            goal,
            goal_decision,
            goal_mentions,
            numbers,
            closed: RefCell::new(Vec::new()),
            made: RefCell::new(Vec::new()),
        }))
    }

    /// Whether `values`, at which this case is open, make the goal false that
    /// the `cases` was asked for, and every fact around it true. The case's own
    /// goal can be a part of that one, which another part might prove, and its
    /// facts are what the splits made of them.
    fn refutes(&self, values: &Chosen, (types, goal): &(Vec<Value>, Value)) -> Result<bool> {
        for ty in types {
            let ty = self.at(values, &self.cx.quote_folded(ty)?)?;
            if is_proposition(self.cx, &ty)? && self.holds(&ty)?.is_none() {
                return Ok(false);
            }
        }
        let goal = self.at(values, &self.cx.quote_folded(goal)?)?;
        self.fails(&goal)
    }

    /// Values, with those `chosen`, that make every fact true and the goal
    /// false, if there are any among `width` of each type.
    ///
    /// Depth: one frame for each variable a value is chosen for, at most
    /// [`MOST_LEVELS`].
    fn solve(&self, mut chosen: Chosen, width: usize) -> Result<Option<Chosen>> {
        let mut goal_open = true;
        loop {
            let mut more = false;
            // The latest facts first: a split leaves less of them to compute.
            for (at, level) in self.levels.iter().enumerate().rev() {
                if chosen[at].is_some() {
                    continue;
                }
                let ready = self.known(&chosen, &level.mentions);
                match &level.role {
                    Role::Is(value) if ready => {
                        chosen[at] = Some(self.at(&chosen, value)?);
                        more = true;
                    }
                    Role::Fact(fact, decision) if ready => {
                        let proof = match decision {
                            Some(found) => match self.says(&chosen, found)? {
                                Some(true) => Some(self.at(&chosen, &found.proof)?),
                                _ => None,
                            },
                            None => self.holds(&self.at(&chosen, fact)?)?,
                        };
                        let Some(proof) = proof else {
                            return Ok(None);
                        };
                        chosen[at] = Some(proof);
                        more = true;
                    }
                    Role::Fact(fact, _) => match self.gives(&mut chosen, fact)? {
                        Some(found) => more |= found,
                        None => return Ok(None),
                    },
                    Role::Is(_) | Role::Chosen(_) | Role::Undecided(_) => {}
                }
            }
            if goal_open && self.known(&chosen, &self.goal_mentions) {
                if !self.goal_fails(&chosen)? {
                    return Ok(None);
                }
                goal_open = false;
            }
            if !more {
                break;
            }
        }
        let Some(next) = self.next(&chosen) else {
            let all = !goal_open && chosen[..self.around].iter().all(Option::is_some);
            return Ok(all.then_some(chosen));
        };
        let Role::Chosen(ty) = &self.levels[next].role else {
            return Ok(None);
        };
        if !self.known(&chosen, &self.levels[next].mentions) {
            return Ok(None);
        }
        for value in self.values_of(&chosen, next, ty, width)?.iter() {
            let mut with = chosen.clone();
            with[next] = Some(value.clone());
            let found = self.solve(with, width)?;
            if found.is_some() {
                return Ok(found);
            }
        }
        Ok(None)
    }

    /// The values to choose from for the variable `level`, of the type `ty`.
    fn values_of(&self, chosen: &Chosen, level: usize, ty: &Term, width: usize) -> Result<Values> {
        let of_closed = self.levels[level].mentions.is_empty();
        let known = (self.closed.borrow().iter())
            .find(|(at, _)| *at == level)
            .map(|(_, values)| values.clone());
        if let Some(values) = known {
            return Ok(values);
        }
        let values = self.values(&self.at(chosen, ty)?, DEPTH, width)?;
        if of_closed {
            self.closed.borrow_mut().push((level, values.clone()));
        }
        Ok(values)
    }

    fn known(&self, chosen: &Chosen, mentions: &[usize]) -> bool {
        mentions.iter().all(|&level| chosen[level].is_some())
    }

    /// `term` at the values `chosen`, which are all that it mentions.
    fn at(&self, chosen: &Chosen, term: &Term) -> Result<Value> {
        let env: Vec<Value> = (chosen.iter())
            .map(|value| value.clone().unwrap_or(Value::Refl))
            .collect();
        Ok(eval(&self.cx.g(), &env, term)?)
    }

    /// The variable to choose a value for next: one that no equation will give
    /// once another is chosen, if there is one.
    fn next(&self, chosen: &Chosen) -> Option<usize> {
        let mut given = Vec::new();
        for level in &self.levels {
            let Term::Eq(_, l, r) = level.role.term().strip_loc() else {
                continue;
            };
            for (side, other) in [(l, r), (r, l)] {
                let is_pattern = pattern(side);
                if is_pattern && (matches!(side.strip_loc(), Term::Var(_)) || !pattern(other)) {
                    given.extend(free_levels(side, self.levels.len()));
                }
            }
        }
        let open =
            |at: &usize| chosen[*at].is_none() && matches!(self.levels[*at].role, Role::Chosen(_));
        (0..self.levels.len())
            .filter(open)
            .find(|at| !given.contains(at))
            .or_else(|| (0..self.levels.len()).find(open))
    }

    /// Chooses what the equation `fact` says of variables with no value yet,
    /// where the other side is known: whether it chose any, or `None` if the
    /// sides can't be equal.
    fn gives(&self, chosen: &mut Chosen, fact: &Term) -> Result<Option<bool>> {
        let Term::Eq(_, l, r) = fact.strip_loc() else {
            return Ok(Some(false));
        };
        let n = self.levels.len();
        for (side, other) in [(l, r), (r, l)] {
            if !pattern(side) || !self.known(chosen, &free_levels(other, n)) {
                continue;
            }
            let value = self.at(chosen, other)?;
            return self.matches(chosen, side, value);
        }
        Ok(Some(false))
    }

    /// As [`Search::gives`], for a side and what it has to be.
    fn matches(&self, chosen: &mut Chosen, side: &Term, value: Value) -> Result<Option<bool>> {
        let g = self.cx.g();
        let n = self.levels.len();
        let mut found = false;
        let mut pending = vec![(side, value)];
        while let Some((side, value)) = pending.pop() {
            match side.strip_loc() {
                Term::Var(ix) => {
                    let level = n - 1 - ix;
                    if chosen[level].is_none() && matches!(self.levels[level].role, Role::Chosen(_))
                    {
                        chosen[level] = Some(value);
                        found = true;
                    }
                }
                Term::Ctor(d, c, fields) => match force(&g, value)? {
                    Value::Ctor(e, k, values) if *d == e && *c == k => {
                        pending.extend(fields.iter().map(|f| &**f).zip(values.iter().cloned()));
                    }
                    Value::Ctor(..) => return Ok(None),
                    // A number, or a text: the fact is decided once all is known.
                    _ => {}
                },
                _ => {}
            }
        }
        Ok(Some(found))
    }

    /// What `found` says at the values `chosen`, if it computes there.
    fn says(&self, chosen: &Chosen, found: &Decision) -> Result<Option<bool>> {
        let g = self.cx.g();
        let Value::Ctor(_, 0, fields) = force(&g, self.at(chosen, &found.decision)?)? else {
            return Ok(None);
        };
        let Some(test) = fields.first() else {
            return Ok(None);
        };
        let registry = g.env.registry();
        Ok(match force(&g, test.clone())? {
            Value::Ctor(d, c, _) => {
                let is = |ctor| registry.ctor(ctor) == Some((d, c));
                match (is(Builtin::True), is(Builtin::False)) {
                    (true, _) => Some(true),
                    (_, true) => Some(false),
                    _ => None,
                }
            }
            _ => None,
        })
    }

    /// A proof of the proposition `fact`, which mentions no variable, if it is
    /// decided and true.
    fn holds(&self, fact: &Value) -> Result<Option<Value>> {
        let g = self.cx.g();
        let fact = force(&g, fact.clone())?;
        if let Value::Eq(_, l, r) = &fact
            && conv(&g, 0, l, r)?
        {
            return Ok(Some(Value::Refl));
        }
        let mut closed = Ctx::new(self.cx.e, self.cx.span);
        let found = Decision::of(&mut closed, &fact)?;
        found
            .filter(|found| matches!(self.says(&Vec::new(), found), Ok(Some(true))))
            .map(|found| self.at(&Vec::new(), &found.proof))
            .transpose()
    }

    /// Whether the goal is decided and false at the values `chosen`.
    fn goal_fails(&self, chosen: &Chosen) -> Result<bool> {
        if let Some(found) = &self.goal_decision {
            return Ok(self.says(chosen, found)? == Some(false));
        }
        self.fails(&self.at(chosen, &self.goal)?)
    }

    /// Whether the proposition `goal`, which mentions no variable, is decided and
    /// false.
    fn fails(&self, goal: &Value) -> Result<bool> {
        if is_void(self.cx, goal)? {
            return Ok(true);
        }
        let mut closed = Ctx::new(self.cx.e, self.cx.span);
        let found = Decision::of(&mut closed, goal)?;
        found.map_or(Ok(false), |found| {
            Ok(self.says(&Vec::new(), &found)? == Some(false))
        })
    }

    /// Up to `width` values of the type `ty`, which mentions no variable, the
    /// smallest first: more of a number, and one of each constructor at least.
    /// None if it isn't known how to make one.
    ///
    /// Depth: `depth` frames, one for each value in another.
    fn values(&self, ty: &Value, depth: usize, width: usize) -> Result<Values> {
        let g = self.cx.g();
        g.machine.budget.step()?;
        if depth == 0 {
            return Ok(Rc::default());
        }
        let registry = g.env.registry();
        Ok(match force(&g, ty.clone())? {
            Value::Sort(Sort::Type(0)) => match registry.data(Builtin::Nat) {
                Some(nat) => Rc::new([eval(&g, &[], &Term::Data(nat, Vec::new()))?]),
                None => Rc::default(),
            },
            Value::Data(d, _) if registry.is_data(Builtin::Nat, d) => {
                let few = self.numbers.iter().take(2 * width);
                few.map(|n| Value::Nat(Rc::new(n.clone()))).collect()
            }
            Value::Data(d, args) => {
                let known = (self.made.borrow().iter())
                    .find(|(of, _)| args.is_empty() && *of == (d, depth))
                    .map(|(_, values)| values.clone());
                if let Some(values) = known {
                    return Ok(values);
                }
                let values: Values = self.values_of_data(d, &args, depth, width)?.into();
                if args.is_empty() {
                    self.made.borrow_mut().push(((d, depth), values.clone()));
                }
                values
            }
            Value::Pi(x, icit, _, to, mark) => {
                let to = to.open(&g, 0, mark)?;
                if !free_levels(&self.cx.quote_folded(&to)?, self.cx.level()).is_empty() {
                    return Ok(Rc::default());
                }
                let mut all = Vec::new();
                for value in self.values(&to, depth - 1, width)?.iter() {
                    let value = Rc::new(self.cx.quote_folded(value)?);
                    let constant = Term::Lam(x.clone(), icit, value, ProofMark::Unknown);
                    all.push(eval(&g, &[], &constant)?);
                }
                all.into()
            }
            _ => Rc::default(),
        })
    }

    /// [`Search::values`] of the data type `d` at `args`.
    ///
    /// Depth: a part of [`Search::values`], as deep as that.
    fn values_of_data(
        &self,
        d: DataId,
        args: &[Value],
        depth: usize,
        width: usize,
    ) -> Result<Vec<Value>> {
        let g = self.cx.g();
        let data = g.data(d);
        if data.sort() == Sort::Prop || !data.indices().is_empty() {
            return Ok(Vec::new());
        }
        let mut all: Vec<(usize, Value)> = Vec::new();
        for (c, ctor) in data.ctors().iter().enumerate() {
            // The fields so far, after the type's own arguments, and how far
            // down their lists they are.
            let mut made: Vec<(usize, Vec<Value>)> = vec![(0, args.to_vec())];
            for (i, ((_, ty), sort)) in ctor.fields.iter().zip(&ctor.field_sorts).enumerate() {
                let of_fields = free_levels(ty, args.len() + i);
                let of_fields = of_fields.iter().any(|&level| level >= args.len());
                let mut same = None;
                let mut longer = Vec::new();
                for (rank, fields) in made {
                    let values = match &same {
                        Some(values) => Rc::clone(values),
                        None => {
                            let ty = eval(&g, &fields, ty)?;
                            match sort {
                                Sort::Prop => self.holds(&ty)?.into_iter().collect(),
                                _ => self.values(&ty, depth - 1, width)?,
                            }
                        }
                    };
                    if !of_fields {
                        same = Some(Rc::clone(&values));
                    }
                    for (j, value) in values.iter().enumerate() {
                        let mut fields = fields.clone();
                        fields.push(value.clone());
                        longer.push((rank + j, fields));
                    }
                }
                longer.sort_by_key(|(rank, _)| *rank);
                longer.truncate(2 * width);
                made = longer;
            }
            let fields = ctor.fields.len();
            let whole = Term::ctor(d, c, (0..fields).rev().map(Term::Var).collect());
            for (rank, fields) in made.into_iter().take(width) {
                all.push((rank, eval(&g, &fields, &whole)?));
            }
        }
        all.sort_by_key(|(rank, _)| *rank);
        all.truncate(width.max(data.ctors().len()));
        Ok(all.into_iter().map(|(_, value)| value).collect())
    }
}

fn is_void(cx: &Ctx, goal: &Value) -> Result<bool> {
    let g = cx.g();
    Ok(matches!(
        force(&g, goal.clone())?,
        Value::Data(d, _) if g.env.registry().is_data(Builtin::Void, d)
    ))
}

/// Whether `side` is made of variables and constructors alone.
fn pattern(side: &Term) -> bool {
    side.subterms().all(|(part, _)| {
        matches!(
            part,
            Term::Var(_) | Term::Ctor(..) | Term::Loc(..) | Term::Nat(_) | Term::Chars(_)
        )
    })
}
