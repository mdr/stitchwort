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
use std::rc::Rc;

use super::super::Binder;
use super::{Field, Inputs, Plan, Sums, char_term, list_term, number};
use stitchwort_core::budget::Limits;
use stitchwort_core::native::view;
use stitchwort_core::registry::Builtin;
use stitchwort_core::term::Branch;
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
    /// which it mentions only ones not known then, and not itself: so what
    /// each is made of never comes back to it.
    Equals(Term, usize),
}

/// What is to hold.
#[derive(Clone)]
struct Goal {
    asked: Asked,
    /// The unknown that it waited for when it was last run, and the numbers to
    /// try for that.
    waits: Option<(usize, Rc<Numbers>)>,
}

impl Goal {
    fn waits_for(&self) -> Option<usize> {
        self.waits.as_ref().map(|(level, _)| *level)
    }
}

#[derive(Clone)]
enum Asked {
    /// Proof field `field` of constructor `ctor` of plan `plan`, whose fields
    /// before it are `before`.
    Field {
        plan: usize,
        ctor: usize,
        field: usize,
        before: Vec<Option<usize>>,
    },
    /// This part of the statement ([`Inputs::with_statement`]).
    Stated(usize),
}

/// A part of a statement, a hypothesis or the conclusion, in the scope of
/// `binders`.
pub(in crate::counterexample) struct Stated {
    pub(in crate::counterexample) binders: Vec<Binder>,
    /// A function of those: the proposition.
    pub(in crate::counterexample) prop: Term,
    /// As many: 1 where it holds and 0 where it doesn't, if something decides it.
    pub(in crate::counterexample) decision: Option<Term>,
    /// Whether it is to hold, as a hypothesis is, or to be false.
    pub(in crate::counterexample) holds: bool,
}

/// Unknowns, by their levels, and what is to hold of them. The first `sought`
/// are those to find: the value of a type, or a statement's parameters.
#[derive(Clone)]
struct Attempt {
    sought: usize,
    of_statement: bool,
    plans: Vec<usize>,
    known: Vec<Known>,
    goals: Vec<Goal>,
    /// For a statement, the characters chosen so far, each with the numbers that
    /// it was compared with.
    tested: Vec<(usize, Rc<Vec<BigUint>>)>,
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

/// Numbers to try for an unknown, those of each kind with the likeliest first.
#[derive(Clone, Default)]
struct Numbers {
    /// Those that it is being compared with.
    near: Vec<BigUint>,
    /// The others written in what is left to run.
    written: Vec<BigUint>,
    /// Those beside each, and small ones.
    beside: Vec<BigUint>,
    /// The codes of the characters of the texts there.
    spelled: Vec<BigUint>,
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
        let first = Attempt {
            sought: 1,
            of_statement: false,
            plans: vec![plan],
            known: vec![Known::Nothing],
            goals: Vec::new(),
            tested: Vec::new(),
            grown: false,
        };
        let all = self.choices(&first, 0, &Numbers::default());
        let mut fitting = Vec::new();
        self.search_patterns(all, ALL_STEPS, &mut |attempt| {
            fitting.push(attempt);
            fitting.len() < MAX_PATTERNS
        });
        for attempt in fitting {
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
        budget.take_in(taken).ok()?;
        done
    }

    /// `pattern` with the smallest values in its holes.
    fn filled(&self, plan: usize, pattern: &Pattern) -> Option<Term> {
        let smallest = |plan: usize| self.smallest(plan);
        let parts: Option<Vec<Term>> = pattern.holes().into_iter().map(smallest).collect();
        let parts = parts?;
        self.aside(|| self.fill(plan, pattern, parts))
    }

    fn smallest(&self, plan: usize) -> Option<Term> {
        (0..FIRST_SIZES).find_map(|size| self.tier(plan, size).first().cloned())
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

    /// What the statement is false at, if that is found within `steps`: values
    /// of `plans`, one for each of its parameters, which `fails` has seen that
    /// it is false at. Those given as `None` have no values made; only an
    /// equation can say what they are.
    pub(in crate::counterexample) fn falsify(
        &self,
        plans: &[usize],
        steps: u64,
        fails: &mut dyn FnMut(&[Option<Term>]) -> bool,
    ) -> bool {
        let first = Attempt {
            sought: plans.len(),
            of_statement: true,
            plans: plans.to_vec(),
            known: vec![Known::Nothing; plans.len()],
            goals: (0..self.stated.len())
                .map(|part| Goal {
                    asked: Asked::Stated(part),
                    waits: None,
                })
                .collect(),
            tested: Vec::new(),
            grown: false,
        };
        let mut found = false;
        self.search_patterns(vec![first], steps, &mut |attempt| {
            found = (self.sought(attempt)).is_some_and(|values| fails(&values));
            !found
        });
        found
    }

    /// The values that `attempt` gives what is sought, with the smallest in what
    /// it leaves open.
    fn sought(&self, mut attempt: Attempt) -> Option<Vec<Option<Term>>> {
        for hole in self.holes_of(&attempt) {
            if let Some(value) = self.smallest(attempt.plans[hole.level]) {
                attempt.known[hole.level] = Known::Is(value);
            }
        }
        self.aside(|| {
            let values = self.values(&attempt)?;
            Some(
                (0..attempt.sought)
                    .map(|level| self.term_of(&attempt, &values, level))
                    .collect(),
            )
        })
    }

    /// Tells `found` the attempts that hold of those that `start` and what is
    /// unknown in them give, until it says to stop or `steps` are taken, the
    /// cheapest first ([`PASSED_OVER`]). Of equal ones, those that go on with
    /// what was chosen last come first, until a value is whole, and then the
    /// other choices that have waited longest, since those give values the least
    /// alike.
    fn search_patterns(
        &self,
        start: Vec<Attempt>,
        steps: u64,
        found: &mut dyn FnMut(Attempt) -> bool,
    ) {
        let budget = &self.g.machine.budget;
        let before = budget.work_left();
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
        add(start, 0, true, &mut order, &mut waiting);
        let mut looks = 0;
        while let Some((Reverse(cost), _, Reverse(at))) = order.pop() {
            let mut choices = std::mem::take(&mut waiting[at]);
            // One that fails at once was never open, so the next costs no more.
            while let Some(mut attempt) = choices.pop() {
                looks += 1;
                if looks > MAX_ATTEMPTS
                    || before - budget.work_left() > steps
                    || budget.exhausted().is_some()
                {
                    return;
                }
                let grown = usize::from(attempt.grown);
                let mut texts = Vec::new();
                let next = match self.look_on(&mut attempt) {
                    None | Some(Ended::Fails | Ended::Learnt(..)) => continue,
                    Some(Ended::Holds) => {
                        if !found(attempt) {
                            return;
                        }
                        Vec::new()
                    }
                    Some(Ended::Waits(level, numbers)) => {
                        texts = self.beginnings(&attempt, level);
                        self.choices(&attempt, level, &numbers)
                    }
                };
                add(choices, cost + PASSED_OVER, false, &mut order, &mut waiting);
                for text in texts {
                    add(
                        vec![text],
                        cost + PASSED_OVER,
                        false,
                        &mut order,
                        &mut waiting,
                    );
                }
                add(next, cost + grown, true, &mut order, &mut waiting);
                break;
            }
        }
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
                // What is compared with first, but for one past ASCII, which is a
                // bound of a class such as the blank ones more often than what a
                // text is to have; then what each class of characters has. None
                // beside one that is named: another of its class will do. What
                // else a test names comes first only for a statement, whose
                // texts are parsed: for a proof field it is more often what the
                // text is not to have (a blank). A parsed number is also to be
                // other than 0.
                let classes = match attempt.of_statement {
                    true => ['a', '1', '0', ' '],
                    false => ['a', '0', ' ', '1'],
                };
                let (near, written) = (named(&numbers.near), named(&numbers.written));
                let parsed = |c: &char| attempt.of_statement && c.is_ascii() && !c.is_control();
                let mut chars: Vec<char> = Vec::new();
                for c in (near.iter().filter(|c| c.is_ascii()).copied())
                    .chain(written.iter().copied().filter(parsed))
                    .chain(classes)
                    .chain(near.iter().copied())
                    .chain(written.iter().copied())
                    .chain(named(&numbers.spelled))
                    .take(MAX_NUMBERS)
                {
                    if !chars.contains(&c) {
                        chars.push(c);
                    }
                }
                let mut chars: Vec<Term> =
                    (chars.into_iter()).map(|c| char_term(*char_, c)).collect();
                // A statement's text that is read by one test again and again (a
                // run of digits) goes on to what it hasn't had yet, rather than
                // to a longer run. Not where a word is being spelled out.
                if attempt.of_statement && !numbers.written.is_empty() {
                    let before = |c: &Term| {
                        let alike = (attempt.tested.iter())
                            .filter(|(_, near)| **near == numbers.near)
                            .filter(|(at, _)| {
                                matches!(&attempt.known[*at], Known::Is(was) if same_term(was, c))
                            });
                        alike.count()
                    };
                    chars.sort_by_cached_key(before);
                }
                let near = Rc::new(numbers.near.clone());
                let mut next: Vec<Attempt> = values(chars);
                for next in next.iter_mut().filter(|next| next.of_statement) {
                    next.tested.push((level, near.clone()));
                }
                next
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
                                        asked: Asked::Field {
                                            plan,
                                            ctor: c,
                                            field: j,
                                            before: fields.clone(),
                                        },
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

    /// For a text of a statement, unknown `level` of `attempt`: `attempt` with
    /// each of the program's texts as what it begins with. A parser that reads a
    /// word and then compares it says nothing of its characters one by one.
    fn beginnings(&self, attempt: &Attempt, level: usize) -> Vec<Attempt> {
        let plan = attempt.plans[level];
        let (true, Plan::Data { ctors, .. }) = (attempt.of_statement, &self.plans[plan]) else {
            return Vec::new();
        };
        let [[Field::Data(list)]] = ctors.iter().map(Vec::as_slice).collect::<Vec<_>>()[..] else {
            return Vec::new();
        };
        let Plan::Data {
            list: Some(char_), ..
        } = &self.plans[*list]
        else {
            return Vec::new();
        };
        if self.text != Some(plan) {
            return Vec::new();
        }
        let chars = |text: &Term| match text.strip_loc() {
            Term::Ctor(_, _, fields) => fields.first().and_then(|chars| super::list_items(chars)),
            _ => None,
        };
        (self.beginnings.iter().filter_map(chars))
            .map(|chars| {
                let mut next = attempt.clone();
                next.grown = false;
                let add = |next: &mut Attempt, plan: usize, known: Known| {
                    next.plans.push(plan);
                    next.known.push(known);
                    next.plans.len() - 1
                };
                let mut rest = add(&mut next, *list, Known::Nothing);
                for c in chars.into_iter().rev() {
                    let c = add(&mut next, *char_, Known::Is(c));
                    rest = add(&mut next, *list, Known::Made(1, vec![Some(c), Some(rest)]));
                }
                next.known[level] = Known::Made(0, vec![Some(rest)]);
                next
            })
            .filter(|next| next.plans.len() <= MAX_UNKNOWNS)
            .collect()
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
        let mut pending: Vec<usize> = (0..attempt.sought).collect();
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
        for level in parts_first(&attempt.known) {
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
    /// Depth: an unknown's parts never come back to it ([`Known::Equals`]), and
    /// there are at most [`MAX_UNKNOWNS`].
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
            (goal.waits_for()).filter(|level| matches!(attempt.known[*level], Known::Nothing))
        };
        let mut learnt: Option<Ended> = None;
        // Whether the first of those to go on with was run.
        let mut ran_first = false;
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
                        goal.waits = Some((level, Rc::new(numbers)));
                        ran_first |= left.is_empty();
                    }
                }
            }
            left.push(goal);
        }
        attempt.goals = left;
        if learnt.is_some() {
            return learnt;
        }
        // A statement's hypotheses first: they say what the parameters that its
        // conclusion is about are.
        let supposes =
            |goal: &&Goal| matches!(goal.asked, Asked::Stated(part) if self.stated[part].holds);
        let supposed = attempt.goals.iter().any(|goal| supposes(&goal));
        let open = || (attempt.goals.iter()).filter(move |goal| !supposed || supposes(goal));
        // What a value is made of comes before the numbers and characters in it:
        // a text is as long as it must be before its characters are chosen, not
        // one choice at a time.
        let made = |goal: &&Goal| {
            goal.waits_for()
                .is_some_and(|l| matches!(self.plans[attempt.plans[l]], Plan::Data { .. }))
        };
        if let Some(level) = open().find(made).and_then(Goal::waits_for) {
            return Some(Ended::Waits(level, Numbers::default()));
        }
        let Some(first) = open().next() else {
            return Some(Ended::Holds);
        };
        let (level, mut numbers) = match &first.waits {
            Some((level, numbers)) if ran_first => (*level, (**numbers).clone()),
            // Run again, for the numbers that it says now.
            _ => match self.run_goal(attempt, first, &values)? {
                Ended::Holds => return None,
                Ended::Waits(level, numbers) => (level, numbers),
                ended => return Some(ended),
            },
        };
        // The others that wait for it have their own numbers to try.
        let at = first as *const Goal;
        for goal in attempt.goals.iter().filter(|goal| !std::ptr::eq(*goal, at)) {
            if let Some((waits, more)) = &goal.waits
                && *waits == level
            {
                numbers.add(more);
            }
        }
        Some(Ended::Waits(level, numbers))
    }

    /// Runs `goal`, where the unknowns of `attempt` are `values`.
    fn run_goal(&self, attempt: &Attempt, goal: &Goal, values: &[Value]) -> Option<Ended> {
        let g = self.g;
        let (plan, ctor, field, before) = match &goal.asked {
            Asked::Field {
                plan,
                ctor,
                field,
                before,
            } => (*plan, *ctor, *field, before),
            Asked::Stated(part) => return self.run_stated(attempt, &self.stated[*part], values),
        };
        let Plan::Data { args, ctors, .. } = &self.plans[plan] else {
            return None;
        };
        let Field::Proof { prop, decision } = &ctors[ctor][field] else {
            return None;
        };
        let before = (before.iter()).map(|f| f.map_or(Value::Refl, |level| values[level].clone()));
        let Some(decision) = decision else {
            let env: Vec<Value> = args.iter().cloned().chain(before).collect();
            return self.look_at(attempt, eval(g, &env, prop).ok()?, None);
        };
        self.decided(attempt, decision.clone(), before, true)
    }

    /// Runs `stated`, where the unknowns of `attempt`, of which the statement's
    /// parameters are the first, are `values`.
    fn run_stated(&self, attempt: &Attempt, stated: &Stated, values: &[Value]) -> Option<Ended> {
        let g = self.g;
        let binders = || {
            stated.binders.iter().map(|binder| match binder {
                Binder::Data(p) => values[*p].clone(),
                Binder::Proof => Value::Refl,
            })
        };
        let decided = || {
            let decision = eval(g, &[], stated.decision.as_ref()?).ok()?;
            self.decided(attempt, decision, binders(), stated.holds)
        };
        if !stated.holds {
            return decided();
        }
        let mut prop = eval(g, &[], &stated.prop).ok()?;
        for binder in binders() {
            prop = apply(g, prop, binder).ok()?;
        }
        self.look_at(attempt, prop, stated.decision.is_some().then_some(&decided))
    }

    /// Where running `decision`, a function of `given` to 1 or 0, ends, if it is
    /// to give 1, or with `holds` false, 0.
    fn decided(
        &self,
        attempt: &Attempt,
        decision: Value,
        given: impl Iterator<Item = Value>,
        holds: bool,
    ) -> Option<Ended> {
        let g = self.g;
        let mut said = decision;
        for value in given {
            said = apply(g, said, value).ok()?;
        }
        Some(match force(g, said).ok()? {
            Value::Nat(n) if (*n == BigUint::from(1u32)) == holds => Ended::Holds,
            Value::Nat(_) => Ended::Fails,
            said => self.waits(attempt, &said)?,
        })
    }

    /// Whether proposition `prop` holds: the equations it computes to, and if it
    /// is more than those, what `decided` says, where that is known.
    fn look_at(
        &self,
        attempt: &Attempt,
        prop: Value,
        decided: Option<&dyn Fn() -> Option<Ended>>,
    ) -> Option<Ended> {
        let g = self.g;
        let registry = g.env.registry();
        let mut props = vec![prop];
        let mut sides: Vec<(Value, Value)> = Vec::new();
        let mut more = false;
        while let Some(prop) = props.pop() {
            match force(g, prop).ok()? {
                Value::Eq(_, a, b) => sides.push(((*a).clone(), (*b).clone())),
                Value::Data(d, parts) if registry.is_data(Builtin::And, d) => {
                    props.extend(parts.iter().rev().cloned());
                }
                Value::Data(d, _) if registry.is_data(Builtin::Unit, d) => {}
                _ if decided.is_some() => more = true,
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
        match (next, decided) {
            (Some(next), _) => Some(next),
            (None, Some(decided)) if more => decided(),
            (None, _) => Some(Ended::Holds),
        }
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

    /// The unknown that `a` is, as `b`, if it is one and `b` doesn't mention it.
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
        let itself = mentioned(&term, size).contains(level);
        Some((!itself).then(|| Ended::Learnt(*level, Known::Equals(term, size))))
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
                        stuck @ Value::Neutral(..) => {
                            if g.env.registry().is_data(Builtin::Char, *d) {
                                *numbers = codes_matched(branches);
                            }
                            return Some(stuck);
                        }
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
        let mut written: Vec<BigUint> = Vec::new();
        let mut spelled: Vec<BigUint> = Vec::new();
        for value in stuck {
            let read = quote_at_most(self.g, attempt.known.len(), value, REST_NODES);
            for (part, _) in read.iter().flatten().flat_map(|term| term.subterms()) {
                match part {
                    Term::Nat(n) => written.push((**n).clone()),
                    Term::Chars(chars) => {
                        spelled.extend(chars.as_slice().iter().map(|c| BigUint::from(*c as u32)));
                    }
                    _ => {}
                }
            }
        }
        let beside = (near.iter().chain(&written))
            .flat_map(|n| {
                let below = (*n > BigUint::from(0u32)).then(|| n - 1u32);
                std::iter::once(n + 1u32).chain(below)
            })
            .chain((0..4u32).map(BigUint::from))
            .collect();
        let mut numbers = Numbers::default();
        numbers.add(&Numbers {
            near,
            written,
            beside,
            spelled,
        });
        numbers
    }
}

impl Numbers {
    /// These, with `more` after those of their kind, each number once and at most
    /// [`MAX_NUMBERS`] of a kind.
    fn add(&mut self, more: &Numbers) {
        let kinds = |numbers: &Numbers| {
            let Numbers {
                near,
                written,
                beside,
                spelled,
            } = numbers.clone();
            [near, written, beside, spelled]
        };
        let mut all: Vec<BigUint> = Vec::new();
        let [near, written, beside, spelled] = (kinds(self).into_iter().zip(kinds(more)))
            .map(|(these, more)| {
                let mut kind = Vec::new();
                for n in these.into_iter().chain(more) {
                    if kind.len() < MAX_NUMBERS && !all.contains(&n) {
                        all.push(n.clone());
                        kind.push(n);
                    }
                }
                kind
            })
            .collect::<Vec<_>>()
            .try_into()
            .expect("as many kinds as there were");
        *self = Numbers {
            near,
            written,
            beside,
            spelled,
        };
    }

    /// Those to try for a number.
    fn all(&self) -> impl Iterator<Item = &BigUint> {
        (self.near.iter().chain(&self.written))
            .chain(&self.beside)
            .chain(&self.spelled)
            .take(MAX_NUMBERS)
    }
}

/// The codes that `branches`, those of a match on a character, look for first.
fn codes_matched(branches: &[Branch]) -> Vec<BigUint> {
    let mut codes = Vec::new();
    for body in branches.iter().filter_map(|b| b.body.as_deref()) {
        if let Term::NumCase(_, arms, _) = body.strip_loc() {
            codes.extend(arms.iter().map(|arm| (*arm.value).clone()));
        }
    }
    codes
}

/// The unknowns that are known, each after those that it is made of.
fn parts_first(known: &[Known]) -> Vec<usize> {
    let mut order = Vec::new();
    let mut seen = vec![false; known.len()];
    // Each with whether what it is made of has been gone through.
    let mut pending: Vec<(usize, bool)> = (0..known.len()).rev().map(|l| (l, false)).collect();
    while let Some((level, done)) = pending.pop() {
        if done {
            order.push(level);
            continue;
        }
        if std::mem::replace(&mut seen[level], true) {
            continue;
        }
        pending.push((level, true));
        let parts = match &known[level] {
            Known::Nothing => {
                pending.pop();
                continue;
            }
            Known::Is(_) => Vec::new(),
            Known::Made(_, fields) => fields.iter().flatten().copied().collect(),
            Known::Equals(term, size) => mentioned(term, *size),
        };
        pending.extend(parts.into_iter().map(|part| (part, false)));
    }
    order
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
