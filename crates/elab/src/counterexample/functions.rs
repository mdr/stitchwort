//! Values for a statement's parameters that aren't data (SW-9043): a
//! function (`step: Nat → {Fail} Nat`), a property (`good: Nat → Prop`), an
//! operation's response type (`res: op → Type`) and a computation
//! (`Comp op res a`). The search of a statement `Effect.Always P comp` takes
//! them, since such a statement is mostly about what a function given to it
//! does.
//!
//! Such a parameter isn't an input. An *instance* of the statement has one of
//! a few closed terms in its place, as every instance has `Nat` for a type
//! parameter, and the search then runs on that instance, over the inputs left.
//! So nothing about a counterexample changes: the hypotheses are decided and
//! the conclusion run with the function in place, and a statement false of
//! one function is false. Finding none says less than it does for data, since
//! only [`INSTANCES`] combinations are tried, and a hypothesis about a
//! function's every value (`∀ (x: a) => …`) mostly isn't decided, which
//! leaves the statement out of the search as before.

use std::collections::{BTreeSet, VecDeque};

use super::*;

/// The most instances of one statement that are searched. They share the
/// search's budget: a false statement is mostly false for one of the first
/// few functions and a small input.
const INSTANCES: usize = 12;

/// After this many instances were all out of scope, the rest are taken to be:
/// mostly nothing decides a hypothesis, whichever values are taken, and
/// finding that out runs what the statement computes.
const REFUSED: usize = 4;

/// The most values made for one parameter.
const VALUES: usize = 5;

/// How deep a value may nest: a function giving a function, a computation of
/// one.
const DEPTH: usize = 4;

/// The names of a made function's parameters, by how deep it nests.
const NAMES: [&str; DEPTH + 1] = ["x", "y", "z", "w", "v"];

/// Which values an instance takes for the parameters that aren't data.
#[derive(Default)]
pub(super) struct Instance {
    /// Whether to make them at all: without, the first of them puts the
    /// statement out of scope.
    makes: bool,
    /// For each in turn, which of its values: the first for one not listed.
    wanted: Vec<usize>,
    /// For each met so far, how many values there are.
    met: Vec<usize>,
}

impl Instance {
    /// Whether the statement has such a parameter, as far as it was read.
    pub(super) fn chooses(&self) -> bool {
        !self.met.is_empty()
    }

    /// How many it has met so far.
    pub(super) fn met(&self) -> usize {
        self.met.len()
    }

    /// Forgets those met after the first `met`: the statement is read again.
    pub(super) fn forget_since(&mut self, met: usize) {
        self.met.truncate(met);
    }
}

/// A value made for a parameter.
#[derive(Clone)]
pub(super) struct Made {
    /// A closed term.
    pub(super) term: Term,
    /// As the note shows it.
    pub(super) shown: String,
}

impl Budget {
    /// One instance's share.
    pub(super) fn of_an_instance(self) -> Budget {
        Budget {
            inputs: self.inputs.div_ceil(INSTANCES),
            steps: self.steps.div_ceil(INSTANCES as u64),
            narrow: self.narrow.div_ceil(INSTANCES as u64),
            millis: self.millis.div_ceil(INSTANCES as u64),
        }
    }
}

/// The steps one instance may spend on running the computation.
pub(super) const INSTANCE_STEPS: u64 = RESULT_STEPS / INSTANCES as u64;

impl Elaborator {
    /// The search for a result that `computation`'s property is false of, on
    /// one instance of `def`'s statement after another, the ones that take
    /// the first values first, until one has a counterexample. What they did,
    /// added up; a statement that takes only data has one instance.
    ///
    /// Out of scope if every instance is, for the first one's reason; and if
    /// no input made the hypotheses true, since then the values tried are as
    /// likely the reason as the hypotheses are.
    pub(super) fn search_instances(
        &mut self,
        def: DefId,
        budget: Budget,
        computation: Computation,
    ) -> (SearchLog, Option<String>) {
        let mut total: Option<SearchLog> = None;
        let mut refused: Option<SearchLog> = None;
        let mut seen = BTreeSet::from([Vec::new()]);
        let mut left = VecDeque::from([Vec::new()]);
        let mut searched = 0;
        while let Some(wanted) = left.pop_front()
            && searched < INSTANCES
            && (total.is_some() || searched < REFUSED)
        {
            searched += 1;
            let mut instance = Instance {
                makes: true,
                wanted: wanted.clone(),
                met: Vec::new(),
            };
            let about = Some((computation.clone(), Sought::BadResult));
            let (log, note) = self.search_about(def, budget, about, &mut instance);
            if !instance.chooses() || log.found.is_some() || log.disagreed {
                return (log, note);
            }
            // Each parameter's next value, the others as they are.
            for (i, values) in instance.met.iter().enumerate() {
                let mut next = wanted.clone();
                next.resize(next.len().max(i + 1), 0);
                next[i] += 1;
                if next[i] < *values && seen.insert(next.clone()) {
                    left.push_back(next);
                }
            }
            match (&log.out_of_scope, &mut total) {
                (Some(_), _) => _ = refused.get_or_insert(log),
                (None, Some(total)) => total.add(log),
                (None, total) => *total = Some(log),
            }
        }
        let Some(mut log) = total.or(refused) else {
            unreachable!("one instance was searched");
        };
        if log.out_of_scope.is_none() {
            log.exhaustive = false;
            if log.tried <= log.discarded + log.out_of_steps {
                log.out_of_scope =
                    Some("no function or property tried made its hypotheses true".to_string());
            }
        }
        (log, None)
    }

    /// The value `instance` takes for a parameter of type `ty` that isn't
    /// data: `None` if none can be made, or it makes none.
    pub(super) fn made_for(
        &self,
        cx: &Ctx,
        ty: &Value,
        instance: &mut Instance,
    ) -> Result<Option<Made>, String> {
        if !instance.makes {
            return Ok(None);
        }
        let ty = statement_part(cx, ty)?;
        // At a type that depends on an input there would be an instance for
        // each input.
        if (0..cx.level()).any(|ix| ty.mentions(ix)) {
            return Ok(None);
        }
        let g = &self.ev();
        let value = eval(g, &[], &ty).map_err(|e| e.to_string())?;
        let mut made = self.values_of(&value, 0);
        // Built here rather than by the elaborator, so checked: a term of
        // another type could make a true statement false.
        made.retain(|made| {
            let typed = Term::let_("f".into(), ty.clone(), made.term.clone(), Term::Var(0));
            stitchwort_core::check::infer_closed(g, &typed, cx.span).is_ok()
        });
        made.truncate(VALUES);
        if made.is_empty() {
            return Ok(None);
        }
        let which = instance.wanted.get(instance.met.len()).copied();
        instance.met.push(made.len());
        Ok(made.into_iter().nth(which.unwrap_or(0)))
    }

    /// Some values of the closed type `ty`, the likeliest to make a statement
    /// false first; none if it isn't one that they are made for.
    fn values_of(&self, ty: &Value, depth: usize) -> Vec<Made> {
        self.try_values_of(ty, depth).unwrap_or_default()
    }

    fn try_values_of(&self, ty: &Value, depth: usize) -> Option<Vec<Made>> {
        if depth >= DEPTH {
            return None;
        }
        let g = &self.ev();
        match force(g, ty.clone()).ok()? {
            Value::Sort(Sort::Type(0)) => {
                let nat = g.env.registry().data(Builtin::Nat)?;
                Some(vec![Made {
                    term: Term::Data(nat, Vec::new()),
                    shown: "Nat".to_string(),
                }])
            }
            Value::Sort(Sort::Prop) => {
                let prop = |b: Builtin, shown: &str| {
                    Some(Made {
                        term: Term::Data(g.env.registry().data(b)?, Vec::new()),
                        shown: shown.to_string(),
                    })
                };
                Some(vec![
                    prop(Builtin::Void, "Void")?,
                    prop(Builtin::Unit, "Unit")?,
                ])
            }
            Value::Pi(_, icit, dom, cod, _) => {
                // Only a type that doesn't depend on the argument, which any
                // value then stands for.
                let at = cod.apply(g, Value::var_unmarked(0)).ok()?;
                if quote_internal(g, 1, &at).ok()?.mentions(0) {
                    return None;
                }
                let zero = Value::Nat(Rc::new(BigUint::from(0u32)));
                let cod = cod.apply(g, zero).ok()?;
                self.functions(&dom, &cod, icit, depth)
            }
            Value::Data(d, args)
                if g.env.registry().ctor(Builtin::Done).map(|(d, _)| d) == Some(d) =>
            {
                self.computations(&args, depth)
            }
            data => {
                let mut inputs = Inputs::new(self, g, VALUES);
                let plan = inputs.plan(&data)?;
                let made = inputs.enumerate(&[plan], VALUES).0.into_iter().flatten();
                let show = |term: Term| Made {
                    shown: self.show_closed(&term),
                    term,
                };
                Some(made.map(show).collect())
            }
        }
    }

    /// Functions from `dom` to `cod`: the property that a value is a certain
    /// one, or what gives its argument back; then one that singles a value
    /// out; then constants.
    fn functions(&self, dom: &Value, cod: &Value, icit: Icit, depth: usize) -> Option<Vec<Made>> {
        let g = &self.ev();
        let name = NAMES[depth];
        let function = |body: Term, shown: String, used: bool| {
            let name = if used { name } else { "_" };
            Made {
                term: Term::Lam(name.into(), icit, Rc::new(body), ProofMark::Unknown),
                shown: format!("{name} => {shown}"),
            }
        };
        let mut made = Vec::new();
        let given = match force(g, dom.clone()).ok()? {
            Value::Data(..) => self.values_of(dom, depth + 1),
            _ => Vec::new(),
        };
        let mut results = self.values_of(cod, depth + 1);
        let result = force(g, cod.clone()).ok()?;
        let same = |other: &Value| stitchwort_core::value::conv(g, 0, dom, other).unwrap_or(false);
        // The source writes what a computation gives at once as the result.
        let performs = match (&result, g.env.registry().ctor(Builtin::Done)) {
            (Value::Data(d, args), Some((comp, done))) if *d == comp => {
                for value in &mut results {
                    if let Some(given) = value.shown.strip_prefix("Done ") {
                        value.shown = given.to_string();
                    }
                }
                if args.last().is_some_and(same) {
                    let back = Term::ctor(comp, done, vec![Term::Var(0)]);
                    made.push(function(back, name.to_string(), true));
                }
                true
            }
            _ => false,
        };
        let property = matches!(result, Value::Sort(Sort::Prop));
        if property {
            let ty = quote_internal(g, 0, dom).ok()?;
            made.extend(given.iter().take(2).map(|value| {
                let is = Term::Eq(
                    Some(Rc::new(ty.clone())),
                    Rc::new(Term::Var(0)),
                    Rc::new(value.term.clone()),
                );
                function(is, format!("{name} = {}", value.shown), true)
            }));
        } else if !performs && same(cod) {
            made.push(function(Term::Var(0), name.to_string(), true));
        }
        // Each result in turn is given for one value, the next for the rest.
        if let ([one, ..], false) = (&given[..], property) {
            for pair in results.windows(2).take(2) {
                if let Some(body) = self.singling_out(dom, cod, one, &pair[0], &pair[1]) {
                    let shown = format!(
                        "if {name} = {} then {} else {}",
                        one.shown, pair[0].shown, pair[1].shown
                    );
                    made.push(function(body, shown, true));
                }
            }
        }
        let constant = |result: Made| function(result.term, result.shown, false);
        made.extend(results.into_iter().map(constant));
        Some(made)
    }

    /// `if x = one then yes else no`, for a variable `x` of type `dom` and
    /// results of type `cod`, if values of `dom` can be compared.
    fn singling_out(
        &self,
        dom: &Value,
        cod: &Value,
        one: &Made,
        yes: &Made,
        no: &Made,
    ) -> Option<Term> {
        let g = &self.ev();
        let ty = quote_internal(g, 0, dom).ok()?;
        let result = quote_internal(g, 0, cod).ok()?;
        let mut cx = Ctx::new(self, stitchwort_syntax::Span::NOWHERE);
        cx.bind("x", dom.clone());
        let is = Term::Eq(
            Some(Rc::new(ty)),
            Rc::new(Term::Var(0)),
            Rc::new(one.term.clone()),
        );
        let decision = crate::undo::attempt(&mut cx, |cx| {
            crate::bind::decide(cx, &is).and_then(|d| d.term(cx))
        })
        .ok()??;
        let (yes, no) = (under(1, &yes.term), under(1, &no.term));
        let term = by_deciding(&cx, is, result, decision, yes, no).ok()?;
        self.finish(&term, 1).ok()
    }

    /// Computations `Comp op res a`: ones that give a result at once, and one
    /// that performs an operation first and gives what it answers, or a
    /// result whatever it answers.
    fn computations(&self, args: &[Value], depth: usize) -> Option<Vec<Made>> {
        let g = &self.ev();
        let (comp, done) = g.env.registry().ctor(Builtin::Done)?;
        let [op, res, result] = args else {
            return None;
        };
        let results = self.values_of(result, depth + 1);
        let give = |value: &Made| Made {
            term: Term::ctor(comp, done, vec![value.term.clone()]),
            shown: format!("Done {}", bracketed(&value.shown)),
        };
        let name = NAMES[depth];
        let call = |operation: &Made| {
            let performed = eval(g, &[], &operation.term).ok()?;
            let answer = force(g, apply(g, res.clone(), performed).ok()?).ok()?;
            let (binder, value) =
                if stitchwort_core::value::conv(g, 0, &answer, result).unwrap_or(false) {
                    let answered = Made {
                        term: Term::Var(0),
                        shown: name.to_string(),
                    };
                    (name, give(&answered))
                } else {
                    ("_", give(results.first()?))
                };
            let rest = Term::Lam(
                binder.into(),
                Icit::Explicit,
                Rc::new(value.term),
                ProofMark::Unknown,
            );
            Some(Made {
                term: Term::ctor(comp, 1 - done, vec![operation.term.clone(), rest]),
                shown: format!(
                    "Call {} ({binder} => {})",
                    bracketed(&operation.shown),
                    value.shown
                ),
            })
        };
        let operations = self.values_of(op, depth + 1);
        let mut made: Vec<Made> = results.iter().take(VALUES - 1).map(give).collect();
        made.truncate(2);
        made.extend(operations.first().and_then(call));
        made.extend(results.iter().skip(2).take(1).map(give));
        Some(made)
    }
}

/// `shown` as an argument.
fn bracketed(shown: &str) -> String {
    match shown.contains(' ') && !shown.starts_with(['"', '[', '{', '(']) {
        true => format!("({shown})"),
        false => shown.to_string(),
    }
}

impl SearchLog {
    /// Adds what the search of another instance of the statement did.
    fn add(&mut self, other: SearchLog) {
        self.inputs += other.inputs;
        self.tried += other.tried;
        self.random += other.random;
        self.discarded += other.discarded;
        for (total, rejected) in self.rejected_by.iter_mut().zip(&other.rejected_by) {
            *total += rejected;
        }
        self.out_of_steps += other.out_of_steps;
        self.results += other.results;
        self.unanswered += other.unanswered;
        self.enumerated_size = self.enumerated_size.max(other.enumerated_size);
        self.random_size = self.random_size.max(other.random_size);
        self.held_size = self.held_size.max(other.held_size);
        self.tried_shape = self.tried_shape.max(other.tried_shape);
        self.held_shape = self.held_shape.max(other.held_shape);
        self.cut_short |= other.cut_short;
        self.by_clock |= other.by_clock;
        self.micros = match (self.micros, other.micros) {
            (Some(a), Some(b)) => Some(a.saturating_add(b)),
            _ => None,
        };
    }
}
