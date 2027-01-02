//! Values for a type with a proof about its fields that few values fit
//! (docs/proposals/counterexample-values.md): `{ code: Text, known: code == "EUR"
//! || code == "GBP" }`.
//!
//! The proof fields are run on fields that aren't known yet. One that can't go
//! on waits for an unknown, which is then taken apart: into each constructor,
//! or, for a number, into the numbers that what is left of the proof field
//! mentions. So no shape of proof field is looked for, and what is found is
//! only a proposal: [`Inputs::build`] tests it as it does any other value.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use super::{Field, Inputs, Plan, Sums, char_term, list_term, number};
use stitchwort_core::budget::Limits;
use stitchwort_core::native::view;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{
    Elim, Head, Spine, apply, body_seen, conv, eval, force, quote_at_most, same_term,
};
use stitchwort_core::{BigUint, DefId, Term, Value};

/// A type is one that few values fit if fewer than this are among the first
/// [`FIRST_TRIED`] of its first [`FIRST_SIZES`] sizes, each tested in
/// [`ATTEMPT_STEPS`] and all of them in [`FIRST_STEPS`].
const FEW: usize = 8;
const FIRST_TRIED: usize = 300;
const FIRST_SIZES: usize = 9;
const FIRST_STEPS: u64 = 60_000;

/// The most patterns a type is given.
const MAX_PATTERNS: usize = 32;

/// The most attempts looked at for one type.
const MAX_ATTEMPTS: usize = 1000;

/// The evaluation steps that looking at one attempt may take, and all of a
/// type's together.
const ATTEMPT_STEPS: u64 = 50_000;
const ALL_STEPS: u64 = 250_000;

/// The most unknowns of one attempt: what a value of this size is made of is
/// larger than what a counterexample should be.
const MAX_UNKNOWNS: usize = 400;

/// The most numbers tried for one unknown.
const MAX_NUMBERS: usize = 16;

/// The most nodes read back of what is left of a proof field.
const REST_NODES: u64 = 2000;

/// How deep the calls that wait for one another are followed.
const MAX_WAITS: usize = 1000;

/// What is known of one unknown.
#[derive(Clone)]
enum Known {
    Nothing,
    /// A closed value.
    Is(Term),
    /// A constructor, with the unknown that each of its fields is; `None` for a
    /// proof field.
    Made(usize, Vec<Option<usize>>),
    /// What an equation gave it, over the unknowns that there were then, of
    /// which it mentions only later ones than itself.
    Equals(Term, usize),
}

/// A proof field that is to hold: field `field` of constructor `ctor` of plan
/// `plan`, whose fields before it are `before`.
#[derive(Clone)]
struct Goal {
    plan: usize,
    ctor: usize,
    field: usize,
    before: Vec<Option<usize>>,
    /// The unknown that it waited for when it was last run.
    waits: Option<usize>,
}

/// Unknowns, by their levels, and what is to hold of them. The first is the
/// value itself.
#[derive(Clone)]
struct Attempt {
    plans: Vec<usize>,
    known: Vec<Known>,
    goals: Vec<Goal>,
    /// Whether the last choice made a value of a recursive type larger.
    grown: bool,
}

/// What an attempt costs: one for each time it grows, and this for each choice
/// that was open and passed over on the way to it. So a few longer lists are
/// tried before another choice is, and every choice before much longer ones.
const PASSED_OVER: usize = 4;

/// Where running an attempt's proof fields ended.
enum Ended {
    /// One of them doesn't hold.
    Fails,
    /// Each holds, whatever the unknowns left are.
    Holds,
    /// An equation gives this unknown.
    Learnt(usize, Known),
    /// One of them waits for this unknown, and these are the numbers to try if
    /// it is one.
    Waits(usize, Numbers),
}

/// Numbers to try for an unknown.
#[derive(Default)]
struct Numbers {
    /// Those that it is being compared with.
    near: Vec<BigUint>,
    /// The others, the likeliest first.
    others: Vec<BigUint>,
}

/// Values of a type: a value with holes, which any values of their plans may
/// fill.
pub(super) struct Pattern {
    attempt: Attempt,
    holes: Vec<Hole>,
    /// The value, where it has no holes.
    whole: Option<Term>,
}

/// An unknown that may be anything of its plan or, with `least`, any number from
/// there on.
#[derive(Clone)]
struct Hole {
    level: usize,
    least: Option<BigUint>,
}

impl Pattern {
    /// The plans of its holes.
    pub(super) fn holes(&self) -> Vec<usize> {
        (self.holes.iter())
            .map(|hole| self.attempt.plans[hole.level])
            .collect()
    }
}

/// `value`'s first `arity` arguments, if it is applied to as many.
fn arguments(spine: &Spine, arity: usize) -> Option<Vec<Value>> {
    let args: Option<Vec<Value>> = (spine.iter().take(arity))
        .map(|elim| match elim {
            Elim::App(v, _) => Some(v.clone()),
            Elim::J { .. } | Elim::Proj(..) => None,
        })
        .collect();
    args.filter(|args| args.len() == arity)
}

impl Inputs<'_> {
    /// The patterns of plan `plan`, if few of its values fit its proof fields.
    pub(super) fn find_patterns(&self, plan: usize) -> Vec<Pattern> {
        let Plan::Data { ctors, .. } = &self.plans[plan] else {
            return Vec::new();
        };
        let proofs = |c: &Vec<Field>| c.iter().any(|f| matches!(f, Field::Proof { .. }));
        if !ctors.iter().any(proofs) || self.has_part(plan, plan) {
            return Vec::new();
        }
        let Some(made) = self.the_few(plan, ctors.len()) else {
            return Vec::new();
        };
        let before = self.g.machine.budget.work_left();
        let mut found = Vec::new();
        for attempt in self.search_patterns(plan) {
            let mut pattern = Pattern {
                holes: self.holes_of(&attempt),
                attempt,
                whole: None,
            };
            let Some(value) = self.filled(plan, &pattern) else {
                continue;
            };
            if before - self.g.machine.budget.work_left() < ALL_STEPS {
                self.loosen(plan, &mut pattern);
            }
            // One that only gives what is made without it adds nothing.
            let loose = pattern.holes.iter().any(|hole| hole.least.is_some());
            if !loose && made.iter().any(|m| same_term(m, &value)) {
                continue;
            }
            if pattern.holes.is_empty() {
                pattern.whole = Some(value);
            }
            found.push(pattern);
        }
        found
    }

    /// The values of plan `plan`, of `ctors` constructors, among the first ones
    /// made without looking at its proof fields; `None` if they aren't few.
    fn the_few(&self, plan: usize, ctors: usize) -> Option<Vec<Term>> {
        let budget = &self.g.machine.budget;
        let before = budget.work_left();
        let mut made: Vec<Term> = Vec::new();
        let mut tried = 0;
        let least = self.least_total(&[plan]);
        for size in least..least + FIRST_SIZES {
            for c in 0..ctors {
                let fields = self.data_fields(plan, c);
                let Some(left) = size.checked_sub(usize::from(!fields.is_empty())) else {
                    continue;
                };
                let mut sums = Sums::default();
                self.products(&fields, left, FIRST_TRIED, &mut sums, &mut |parts| {
                    tried += 1;
                    made.extend(self.aside(|| self.build(plan, c, parts)));
                    made.len() < FEW
                        && tried < FIRST_TRIED
                        && before - budget.work_left() < FIRST_STEPS
                });
                if made.len() >= FEW {
                    return None;
                }
            }
            if tried >= FIRST_TRIED || before - budget.work_left() >= FIRST_STEPS {
                break;
            }
        }
        Some(made)
    }

    /// Runs `f` within [`ATTEMPT_STEPS`], which count as the search's.
    fn aside<T>(&self, f: impl FnOnce() -> Option<T>) -> Option<T> {
        let budget = &self.g.machine.budget;
        let (done, taken) = {
            let _attempt = budget.attempt(Limits {
                work: ATTEMPT_STEPS.min(budget.work_left()),
                ..budget.limits()
            });
            let before = budget.work_left();
            let done = f();
            (done, before - budget.work_left())
        };
        budget.spend(taken).ok()?;
        done
    }

    /// `pattern` with the smallest values in its holes.
    fn filled(&self, plan: usize, pattern: &Pattern) -> Option<Term> {
        let smallest =
            |plan: usize| (0..FIRST_SIZES).find_map(|size| self.tier(plan, size).first().cloned());
        let parts: Option<Vec<Term>> = pattern.holes().into_iter().map(smallest).collect();
        let parts = parts?;
        self.aside(|| self.fill(plan, pattern, parts))
    }

    /// Makes a hole of each number of `pattern` that larger ones fit as well: of
    /// `2000 ≤ weight`, 2000 is found, and any number from there on will do.
    fn loosen(&self, plan: usize, pattern: &mut Pattern) {
        for level in self.within_value(&pattern.attempt) {
            let Known::Is(term) = &pattern.attempt.known[level] else {
                continue;
            };
            let (Plan::Nat, Term::Nat(n)) = (&self.plans[pattern.attempt.plans[level]], term)
            else {
                continue;
            };
            let from = |least: BigUint| Hole {
                level,
                least: Some(least),
            };
            let n = (**n).clone();
            let fits = [1u32, 5].into_iter().all(|more| {
                let mut larger = Pattern {
                    attempt: pattern.attempt.clone(),
                    holes: pattern.holes.clone(),
                    whole: None,
                };
                larger.holes.push(from(&n + more));
                self.filled(plan, &larger).is_some()
            });
            if fits {
                pattern.holes.push(from(n));
            }
        }
    }

    /// The value of plan `plan` that `pattern` is with `parts` in its holes, if
    /// it passes the type's proof fields.
    pub(super) fn fill(&self, plan: usize, pattern: &Pattern, parts: Vec<Term>) -> Option<Term> {
        if let Some(whole) = &pattern.whole {
            return Some(whole.clone());
        }
        let mut attempt = pattern.attempt.clone();
        for (hole, part) in pattern.holes.iter().zip(parts) {
            let part = match (&hole.least, &part) {
                (Some(least), Term::Nat(more)) => number(least + &**more),
                _ => part,
            };
            attempt.known[hole.level] = Known::Is(part);
        }
        let values = self.values(&attempt)?;
        let Known::Made(c, fields) = &attempt.known[0] else {
            return None;
        };
        let parts = (fields.iter().flatten())
            .map(|field| self.term_of(&attempt, &values, *field))
            .collect::<Option<Vec<Term>>>()?;
        self.build(plan, *c, parts)
    }

    /// Attempts at a value of plan `plan` that hold, the cheapest first
    /// ([`PASSED_OVER`]). Of equal ones, those that go on with what was chosen
    /// last come first, until a value is whole, and then the other choices that
    /// have waited longest, since those give values the least alike.
    fn search_patterns(&self, plan: usize) -> Vec<Attempt> {
        let budget = &self.g.machine.budget;
        let before = budget.work_left();
        let mut found: Vec<Attempt> = Vec::new();
        let first = Attempt {
            plans: vec![plan],
            known: vec![Known::Nothing],
            goals: Vec::new(),
            grown: false,
        };
        // The choices still to look at of each unknown, the next one last; and
        // for each, what it costs, whether none of them was looked at yet, and
        // where they are.
        let mut waiting: Vec<Vec<Attempt>> = Vec::new();
        let mut order: BinaryHeap<(Reverse<usize>, bool, Reverse<usize>)> = BinaryHeap::new();
        let add = |choices: Vec<Attempt>,
                   cost: usize,
                   fresh: bool,
                   order: &mut BinaryHeap<_>,
                   waiting: &mut Vec<_>| {
            if !choices.is_empty() {
                order.push((Reverse(cost), fresh, Reverse(waiting.len())));
                waiting.push(choices);
            }
        };
        let all = self.choices(&first, 0, &Numbers::default());
        add(all, 0, true, &mut order, &mut waiting);
        let mut looks = 0;
        while let Some((Reverse(cost), _, Reverse(at))) = order.pop() {
            let mut choices = std::mem::take(&mut waiting[at]);
            // One that fails at once was never open, so the next costs no more.
            while let Some(mut attempt) = choices.pop() {
                looks += 1;
                if looks > MAX_ATTEMPTS
                    || found.len() >= MAX_PATTERNS
                    || before - budget.work_left() > ALL_STEPS
                    || budget.exhausted().is_some()
                {
                    return found;
                }
                let grown = usize::from(attempt.grown);
                let next = match self.look_on(&mut attempt) {
                    None | Some(Ended::Fails | Ended::Learnt(..)) => continue,
                    Some(Ended::Holds) => {
                        found.push(attempt);
                        Vec::new()
                    }
                    Some(Ended::Waits(level, numbers)) => self.choices(&attempt, level, &numbers),
                };
                add(choices, cost + PASSED_OVER, false, &mut order, &mut waiting);
                add(next, cost + grown, true, &mut order, &mut waiting);
                break;
            }
        }
        found
    }

    /// [`Inputs::look`], again each time that an equation gives an unknown.
    fn look_on(&self, attempt: &mut Attempt) -> Option<Ended> {
        loop {
            match self.aside(|| self.look(attempt))? {
                Ended::Learnt(level, known) => attempt.known[level] = known,
                ended => return Some(ended),
            }
        }
    }

    /// `attempt` with each thing that unknown `level` may be, the likeliest
    /// last.
    fn choices(&self, attempt: &Attempt, level: usize, numbers: &Numbers) -> Vec<Attempt> {
        let plan = attempt.plans[level];
        let with = |known: Known| {
            let mut next = attempt.clone();
            next.known[level] = known;
            next.grown = false;
            next
        };
        let values = |values: Vec<Term>| {
            (values.into_iter())
                .map(|value| with(Known::Is(value)))
                .collect()
        };
        let mut choices: Vec<Attempt> = match &self.plans[plan] {
            Plan::Pending | Plan::Failed => Vec::new(),
            Plan::Nat => values(numbers.all().cloned().map(number).collect()),
            Plan::Int { int } => values(
                (numbers.all())
                    .flat_map(|n| {
                        let positive = Term::ctor(*int, 0, vec![number(n.clone())]);
                        let negative = (*n > BigUint::from(0u32))
                            .then(|| Term::ctor(*int, 1, vec![number(n - 1u32)]));
                        std::iter::once(positive).chain(negative)
                    })
                    .collect(),
            ),
            Plan::Char { char_ } => {
                let named = |numbers: &[BigUint]| -> Vec<char> {
                    let codes = numbers.iter().filter_map(|n| u32::try_from(n).ok());
                    codes.filter_map(char::from_u32).collect()
                };
                // Plain ones before those that are only mentioned, and before
                // one past ASCII, which is a bound of a class such as the blank
                // ones more often than what a text is to have.
                let near = named(&numbers.near);
                let mut chars: Vec<char> = Vec::new();
                for c in (near.iter().filter(|c| c.is_ascii()).copied())
                    .chain(['a', '0', ' '])
                    .chain(near.iter().copied())
                    .chain(named(&numbers.others))
                {
                    if !chars.contains(&c) {
                        chars.push(c);
                    }
                }
                values(chars.into_iter().map(|c| char_term(*char_, c)).collect())
            }
            Plan::Float { .. } | Plan::Fin { .. } | Plan::Vec { .. } | Plan::Map { .. } => values(
                (0..FIRST_SIZES)
                    .flat_map(|size| self.tier(plan, size).iter().cloned().collect::<Vec<_>>())
                    .take(FEW)
                    .collect(),
            ),
            Plan::Data { ctors, .. } => {
                let grows = |c: &usize| {
                    (self.data_fields(plan, *c).iter())
                        .any(|f| *f == plan || self.has_part(*f, plan))
                };
                let mut order: Vec<usize> = (0..ctors.len()).collect();
                order.sort_by_key(|c| grows(c));
                (order.into_iter())
                    .filter_map(|c| {
                        let mut next = with(Known::Nothing);
                        next.grown = grows(&c);
                        let mut fields: Vec<Option<usize>> = Vec::new();
                        for (j, field) in ctors[c].iter().enumerate() {
                            match field {
                                Field::Data(part) => {
                                    fields.push(Some(next.plans.len()));
                                    next.plans.push(*part);
                                    next.known.push(Known::Nothing);
                                }
                                Field::Proof { .. } => {
                                    next.goals.push(Goal {
                                        plan,
                                        ctor: c,
                                        field: j,
                                        before: fields.clone(),
                                        waits: None,
                                    });
                                    fields.push(None);
                                }
                            }
                        }
                        next.known[level] = Known::Made(c, fields);
                        (next.plans.len() <= MAX_UNKNOWNS).then_some(next)
                    })
                    .collect()
            }
        };
        choices.reverse();
        choices
    }

    /// The unknowns left that the value has in it.
    fn holes_of(&self, attempt: &Attempt) -> Vec<Hole> {
        let all = self.within_value(attempt).into_iter();
        all.filter(|level| matches!(attempt.known[*level], Known::Nothing))
            .map(|level| Hole { level, least: None })
            .collect()
    }

    /// The unknowns that the value has in it, in order.
    fn within_value(&self, attempt: &Attempt) -> Vec<usize> {
        let mut seen = vec![false; attempt.known.len()];
        let mut pending = vec![0];
        while let Some(level) = pending.pop() {
            if std::mem::replace(&mut seen[level], true) {
                continue;
            }
            match &attempt.known[level] {
                Known::Nothing | Known::Is(_) => {}
                Known::Made(_, fields) => pending.extend(fields.iter().flatten()),
                Known::Equals(term, size) => pending.extend(mentioned(term, *size)),
            }
        }
        (0..seen.len()).filter(|level| seen[*level]).collect()
    }

    /// Each unknown's value, as far as it is known: one that isn't is a
    /// variable.
    fn values(&self, attempt: &Attempt) -> Option<Vec<Value>> {
        let g = self.g;
        let count = attempt.known.len();
        let mut values: Vec<Value> = (0..count).map(Value::var_unmarked).collect();
        // What one is mentions only later ones.
        for level in (0..count).rev() {
            let value = match &attempt.known[level] {
                Known::Nothing => continue,
                Known::Is(term) => eval(g, &[], term).ok()?,
                Known::Made(c, fields) => {
                    let Plan::Data { data, .. } = &self.plans[attempt.plans[level]] else {
                        return None;
                    };
                    let fields: Vec<Value> = (fields.iter())
                        .map(|f| f.map_or(Value::Refl, |f| values[f].clone()))
                        .collect();
                    Value::Ctor(*data, *c, fields.into())
                }
                Known::Equals(term, size) => eval(g, &values[..*size], term).ok()?,
            };
            values[level] = value;
        }
        Some(values)
    }

    /// Unknown `level` of `attempt`, with no unknowns left in it, as the search
    /// writes a value of its plan.
    ///
    /// Depth: an unknown's parts are later ones, of at most [`MAX_UNKNOWNS`].
    fn term_of(&self, attempt: &Attempt, values: &[Value], level: usize) -> Option<Term> {
        let plan = attempt.plans[level];
        match &attempt.known[level] {
            Known::Nothing => None,
            Known::Is(term) => Some(term.clone()),
            Known::Equals(..) => self.written(plan, &values[level], 0),
            Known::Made(c, fields) => {
                let Plan::Data { data, .. } = &self.plans[plan] else {
                    return None;
                };
                let fields = (fields.iter())
                    .map(|field| match field {
                        Some(field) => self.term_of(attempt, values, *field),
                        None => Some(Term::Refl),
                    })
                    .collect::<Option<Vec<Term>>>()?;
                Some(Term::ctor(*data, *c, fields))
            }
        }
    }

    /// `value` of plan `plan`, something computed, as the search writes one:
    /// `None` for a type whose values are written as calls.
    ///
    /// Depth: `depth`, at most [`MAX_UNKNOWNS`].
    fn written(&self, plan: usize, value: &Value, depth: usize) -> Option<Term> {
        if depth > MAX_UNKNOWNS {
            return None;
        }
        let g = self.g;
        let in_full = |value: &Value| match force(g, value.clone()).ok()? {
            Value::Chars(chars) => Some(stitchwort_core::chars::step(
                g.env.builtins().text.as_ref()?,
                &chars,
            )),
            other => Some(other),
        };
        let nat = |value: &Value| match view(g, value).ok()? {
            (n, None) => Some(n),
            _ => None,
        };
        match &self.plans[plan] {
            Plan::Nat => Some(number(nat(value)?)),
            Plan::Int { int } => match in_full(value)? {
                Value::Ctor(_, c, fields) => {
                    Some(Term::ctor(*int, c, vec![number(nat(fields.first()?)?)]))
                }
                _ => None,
            },
            Plan::Char { char_ } => match in_full(value)? {
                Value::Ctor(_, _, fields) => {
                    let code = u32::try_from(nat(fields.first()?)?).ok()?;
                    Some(char_term(*char_, char::from_u32(code)?))
                }
                _ => None,
            },
            Plan::Data {
                data,
                list: Some(elem),
                ..
            } => {
                let mut items = Vec::new();
                let mut rest = in_full(value)?;
                while let Value::Ctor(_, 1, fields) = &rest {
                    g.machine.budget.step().ok()?;
                    items.push(self.written(*elem, fields.first()?, depth + 1)?);
                    rest = in_full(fields.get(1)?)?;
                }
                matches!(rest, Value::Ctor(_, 0, _)).then(|| list_term(*data, items))
            }
            Plan::Data { data, ctors, .. } => match in_full(value)? {
                Value::Ctor(_, c, fields) => {
                    let fields = (ctors.get(c)?.iter().zip(fields.iter()))
                        .map(|(kind, field)| match kind {
                            Field::Data(part) => self.written(*part, field, depth + 1),
                            Field::Proof { .. } => Some(Term::Refl),
                        })
                        .collect::<Option<Vec<Term>>>()?;
                    Some(Term::ctor(*data, c, fields))
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// Runs the proof fields of `attempt`, and takes those that hold away.
    fn look(&self, attempt: &mut Attempt) -> Option<Ended> {
        let values = self.values(attempt)?;
        let unknown = |attempt: &Attempt, goal: &Goal| {
            (goal.waits).filter(|level| matches!(attempt.known[*level], Known::Nothing))
        };
        let mut learnt: Option<Ended> = None;
        // What the first of those left said, if it was run.
        let mut first: Option<Ended> = None;
        let mut left = Vec::new();
        for mut goal in std::mem::take(&mut attempt.goals) {
            // One that waits for what is still unknown can't get further.
            if unknown(attempt, &goal).is_none() {
                match self.run_goal(attempt, &goal, &values)? {
                    Ended::Fails => return Some(Ended::Fails),
                    Ended::Holds => continue,
                    ended @ Ended::Learnt(..) => {
                        learnt.get_or_insert(ended);
                    }
                    Ended::Waits(level, numbers) => {
                        goal.waits = Some(level);
                        if left.is_empty() {
                            first = Some(Ended::Waits(level, numbers));
                        }
                    }
                }
            }
            left.push(goal);
        }
        attempt.goals = left;
        if learnt.is_some() {
            return learnt;
        }
        // What a value is made of comes before the numbers and characters in it:
        // a text is as long as it must be before its characters are chosen, not
        // one choice at a time.
        let made = |goal: &&Goal| {
            (goal.waits).is_some_and(|l| matches!(self.plans[attempt.plans[l]], Plan::Data { .. }))
        };
        if let Some(level) = attempt.goals.iter().find(made).and_then(|goal| goal.waits) {
            return Some(Ended::Waits(level, Numbers::default()));
        }
        if first.is_some() {
            return first;
        }
        // Run again, for the numbers that it says now.
        match attempt.goals.first() {
            None => Some(Ended::Holds),
            Some(goal) => match self.run_goal(attempt, goal, &values)? {
                Ended::Holds => None,
                ended => Some(ended),
            },
        }
    }

    /// Runs `goal`, where the unknowns of `attempt` are `values`.
    fn run_goal(&self, attempt: &Attempt, goal: &Goal, values: &[Value]) -> Option<Ended> {
        let g = self.g;
        let Plan::Data { args, ctors, .. } = &self.plans[goal.plan] else {
            return None;
        };
        let Field::Proof { prop, decision } = &ctors[goal.ctor][goal.field] else {
            return None;
        };
        let before =
            (goal.before.iter()).map(|f| f.map_or(Value::Refl, |level| values[level].clone()));
        let Some(decision) = decision else {
            let env: Vec<Value> = args.iter().cloned().chain(before).collect();
            return self.look_at(attempt, eval(g, &env, prop).ok()?);
        };
        let mut said = decision.clone();
        for field in before {
            said = apply(g, said, field).ok()?;
        }
        Some(match force(g, said).ok()? {
            Value::Nat(n) if *n == BigUint::from(1u32) => Ended::Holds,
            Value::Nat(_) => Ended::Fails,
            said => self.waits(attempt, &said)?,
        })
    }

    /// Whether proposition `prop`, which computes to equations, holds.
    fn look_at(&self, attempt: &Attempt, prop: Value) -> Option<Ended> {
        let g = self.g;
        let registry = g.env.registry();
        let mut props = vec![prop];
        let mut sides: Vec<(Value, Value)> = Vec::new();
        while let Some(prop) = props.pop() {
            match force(g, prop).ok()? {
                Value::Eq(_, a, b) => sides.push(((*a).clone(), (*b).clone())),
                Value::Data(d, parts) if registry.is_data(Builtin::And, d) => {
                    props.extend(parts.iter().rev().cloned());
                }
                Value::Data(d, _) if registry.is_data(Builtin::Unit, d) => {}
                other => return self.waits(attempt, &other),
            }
        }
        sides.reverse();
        let mut next: Option<Ended> = None;
        while let Some((a, b)) = sides.pop() {
            g.machine.budget.step().ok()?;
            let ended = match self.compare(attempt, a, b, &mut sides)? {
                Ended::Fails => return Some(Ended::Fails),
                Ended::Holds => continue,
                ended => ended,
            };
            if next.is_none() || matches!(ended, Ended::Learnt(..)) {
                next = Some(ended);
            }
        }
        Some(next.unwrap_or(Ended::Holds))
    }

    /// Whether `a` and `b` are equal: the equations between the fields of two
    /// constructors go to `sides`.
    fn compare(
        &self,
        attempt: &Attempt,
        a: Value,
        b: Value,
        sides: &mut Vec<(Value, Value)>,
    ) -> Option<Ended> {
        let g = self.g;
        let in_full = |value: Value| match force(g, value).ok()? {
            Value::Chars(chars) => Some(stitchwort_core::chars::step(
                g.env.builtins().text.as_ref()?,
                &chars,
            )),
            other => Some(other),
        };
        let (a, b) = (in_full(a)?, in_full(b)?);
        let (a, b) = match (&a, &b) {
            (Value::Ctor(d, c, left), Value::Ctor(_, other, right))
                if g.env.builtins().nat != Some(*d) =>
            {
                if c != other {
                    return Some(Ended::Fails);
                }
                let proofs = &g.data(*d).ctors()[*c].field_erased;
                let fields = (left.iter().zip(right.iter()))
                    .zip(proofs)
                    .filter(|(_, proof)| !**proof)
                    .map(|((a, b), _)| (a.clone(), b.clone()));
                let at = sides.len();
                sides.extend(fields);
                sides[at..].reverse();
                return Some(Ended::Holds);
            }
            (Value::Ctor(..) | Value::Neutral(..), Value::Ctor(..) | Value::Neutral(..)) => (a, b),
            _ => {
                let ((mut m, x), (mut n, y)) = (view(g, &a).ok()?, view(g, &b).ok()?);
                let both = m.clone().min(n.clone());
                m -= &both;
                n -= &both;
                let none = BigUint::from(0u32);
                match (&x, &y) {
                    (None, None) if m == n => return Some(Ended::Holds),
                    (None, None) => return Some(Ended::Fails),
                    (None, Some(_)) if n > none => return Some(Ended::Fails),
                    (Some(_), None) if m > none => return Some(Ended::Fails),
                    _ => (
                        stitchwort_core::native::from_view(m, x),
                        stitchwort_core::native::from_view(n, y),
                    ),
                }
            }
        };
        if let Some(learnt) = (self.learn(attempt, &a, &b)?).or(self.learn(attempt, &b, &a)?) {
            return Some(learnt);
        }
        if conv(g, attempt.known.len(), &a, &b).ok()? {
            return Some(Ended::Holds);
        }
        // What is computed gives the other side, so it is what to go on with.
        let computed = |v: &Value| !matches!(v, Value::Neutral(Head::Var(..), _));
        let (first, second) = match computed(&a) || !computed(&b) {
            true => (&a, &b),
            false => (&b, &a),
        };
        Some(match self.waits_for(attempt, first) {
            Some((level, near)) => {
                Ended::Waits(level, self.numbers(attempt, near, &[first, second]))
            }
            None => self.waits(attempt, second)?,
        })
    }

    /// The unknown that `a` is, as `b`, if it is one and `b` mentions only later
    /// ones.
    fn learn(&self, attempt: &Attempt, a: &Value, b: &Value) -> Option<Option<Ended>> {
        let Value::Neutral(Head::Var(level, ..), spine) = a else {
            return Some(None);
        };
        let size = attempt.known.len();
        if *level >= size || !spine.is_empty() {
            return Some(None);
        }
        // Their values are written as calls, which a value doesn't say.
        if let Plan::Float { .. } | Plan::Fin { .. } | Plan::Vec { .. } | Plan::Map { .. } =
            self.plans[attempt.plans[*level]]
        {
            return Some(None);
        }
        let Some(term) = quote_at_most(self.g, size, b, REST_NODES).ok()? else {
            return Some(None);
        };
        let later = mentioned(&term, size).iter().all(|other| other > level);
        Some(later.then(|| Ended::Learnt(*level, Known::Equals(term, size))))
    }

    /// What `value`, a computation that can't go on, waits for; if that can't be
    /// told, the first unknown there is. With none, it is left to the test of
    /// the whole value.
    fn waits(&self, attempt: &Attempt, value: &Value) -> Option<Ended> {
        let found = self.waits_for(attempt, value).or_else(|| {
            let nothing = |known: &Known| matches!(known, Known::Nothing);
            (attempt.known.iter().position(nothing)).map(|level| (level, Vec::new()))
        });
        Some(match found {
            Some((level, near)) => Ended::Waits(level, self.numbers(attempt, near, &[value])),
            None => Ended::Holds,
        })
    }

    /// The unknown that `value` waits for, following each call to what its case
    /// tree is stuck on, and the numbers that it is being compared with.
    fn waits_for(&self, attempt: &Attempt, value: &Value) -> Option<(usize, Vec<BigUint>)> {
        let g = self.g;
        let mut value = value.clone();
        let mut numbers = Vec::new();
        for _ in 0..MAX_WAITS {
            g.machine.budget.step().ok()?;
            value = match force(g, value).ok()? {
                Value::NatAdd(_, base) => (*base).clone(),
                Value::Neutral(Head::Var(level, ..), _) if level < attempt.known.len() => {
                    let open = matches!(attempt.known[level], Known::Nothing);
                    return open.then_some((level, numbers));
                }
                Value::Neutral(Head::Def(id), spine) => self.stuck_at(id, &spine, &mut numbers)?,
                _ => return None,
            };
        }
        None
    }

    /// What the call of `id` at `spine` is stuck on, or what it computes to if
    /// its case tree isn't.
    fn stuck_at(&self, id: DefId, spine: &Spine, numbers: &mut Vec<BigUint>) -> Option<Value> {
        let g = self.g;
        let mut env = arguments(spine, g.def(id).arity())?;
        let builtins = g.env.builtins();
        if builtins.native(id).is_some() {
            let views = (env.iter().map(|arg| view(g, arg).ok())).collect::<Option<Vec<_>>>()?;
            let (ahead, base) = views.iter().find(|(_, base)| base.is_some())?;
            let known = views.iter().filter(|(_, base)| base.is_none());
            *numbers = known
                .filter(|(n, _)| n >= ahead)
                .map(|(n, _)| n - ahead)
                .collect();
            return base.clone();
        }
        let mut tree = Term::peel_lams_rc(body_seen(g, id)?, g.def(id).arity());
        loop {
            g.machine.budget.step().ok()?;
            let node = Term::strip_loc_rc(&tree);
            match &*node {
                Term::Case(ix, d, branches) => {
                    let scrutinee = force(g, env[env.len() - 1 - ix].clone()).ok()?;
                    let scrutinee = match scrutinee {
                        Value::Chars(chars) => {
                            stitchwort_core::chars::step(builtins.text.as_ref()?, &chars)
                        }
                        other => other,
                    };
                    let (c, fields) = match scrutinee {
                        Value::Ctor(of, c, fields) if of == *d => (c, fields.to_vec()),
                        number @ (Value::Nat(_) | Value::NatAdd(..)) => {
                            match view(g, &number).ok()? {
                                (n, None) if n == BigUint::from(0u32) => (0, Vec::new()),
                                (n, base) => {
                                    (1, vec![stitchwort_core::native::from_view(n - 1u32, base)])
                                }
                            }
                        }
                        stuck @ Value::Neutral(..) => return Some(stuck),
                        _ => return None,
                    };
                    env.extend(fields);
                    tree = branches.get(c)?.body.clone()?;
                }
                Term::NumCase(ix, arms, default) => {
                    match view(g, &env[env.len() - 1 - ix]).ok()? {
                        (n, None) => {
                            let arm = arms.iter().find(|arm| *arm.value == n);
                            tree = arm.map_or_else(|| default.clone(), |arm| arm.body.clone());
                        }
                        (ahead, Some(base)) => {
                            *numbers = (arms.iter().map(|arm| &*arm.value))
                                .filter(|n| **n >= ahead)
                                .map(|n| n - &ahead)
                                .collect();
                            return Some(base);
                        }
                    }
                }
                _ => return eval(g, &env, &node).ok(),
            }
        }
    }

    /// The numbers to try for an unknown that is compared with `near`: besides
    /// those, the ones in `stuck`, what is left of the proof field, those beside
    /// each, and small ones.
    fn numbers(&self, attempt: &Attempt, mut near: Vec<BigUint>, stuck: &[&Value]) -> Numbers {
        near.truncate(MAX_NUMBERS);
        let mut rest: Vec<BigUint> = Vec::new();
        for value in stuck {
            let read = quote_at_most(self.g, attempt.known.len(), value, REST_NODES);
            for (part, _) in read.iter().flatten().flat_map(|term| term.subterms()) {
                match part {
                    Term::Nat(n) => rest.push((**n).clone()),
                    Term::Chars(chars) => {
                        rest.extend(chars.as_slice().iter().map(|c| BigUint::from(*c as u32)));
                    }
                    _ => {}
                }
            }
        }
        let beside = |n: &BigUint| {
            let below = (*n > BigUint::from(0u32)).then(|| n - 1u32);
            std::iter::once(n + 1u32).chain(below)
        };
        let likely = (rest.iter().cloned())
            .chain(near.iter().flat_map(beside))
            .chain(rest.iter().flat_map(beside))
            .chain((0..4u32).map(BigUint::from));
        let mut others: Vec<BigUint> = Vec::new();
        for n in likely {
            if near.len() + others.len() >= MAX_NUMBERS {
                break;
            }
            if !near.contains(&n) && !others.contains(&n) {
                others.push(n);
            }
        }
        Numbers { near, others }
    }
}

impl Numbers {
    fn all(&self) -> impl Iterator<Item = &BigUint> {
        self.near.iter().chain(&self.others)
    }
}

/// The unknowns that `term`, over the first `size` of them, mentions.
fn mentioned(term: &Term, size: usize) -> Vec<usize> {
    let mut found = Vec::new();
    for (part, under) in term.subterms() {
        if let Term::Var(ix) = part
            && let Some(level) = (ix.checked_sub(under)).and_then(|ix| size.checked_sub(ix + 1))
            && !found.contains(&level)
        {
            found.push(level);
        }
    }
    found
}
