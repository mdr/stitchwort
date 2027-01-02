//! Running counterexample searches on the fast runtime
//! (docs/proposals/counterexample-search.md §6.2): the
//! [`stitchwort_elab::counterexample::FastRunner`] every session gives its
//! elaborator.
//!
//! The checker and its inputs are lowered together, as one program whose
//! entry is the pair of the checker and a balanced tree of the inputs (a
//! tree, not a list, so lowering doesn't nest as deep as there are inputs).
//! The machine computes the entry once, and then calls the checker on each
//! input in turn, each call with its own step budget. The machine's values
//! are taken apart only as pairs, whose shape the runtime fixes
//! ([`stitchwort_rt::ir::Shapes`]).

use std::rc::Rc;

use stitchwort_core::globals::State;
use stitchwort_core::registry::Builtin;
use stitchwort_core::{DefId, Ev, Limits, Term};
use stitchwort_elab::counterexample::{Budget, FAST_STEPS, SearchLog};
use stitchwort_rt::value::Value;
use stitchwort_syntax::Span;

use crate::driver::Session;

/// One theorem's search for `check --counterexamples` (D1159).
pub struct TheoremSearch {
    /// Its name, as written from the root of its module.
    pub name: String,
    /// Whether its proof checked.
    pub checked: bool,
    /// Whether it concludes an empty type, `Void` or a `Not`: it claims its
    /// hypotheses contradict each other, so their never holding is no
    /// warning ([`crate::audit::concludes_empty`]).
    pub refutes: bool,
    pub log: SearchLog,
    /// The note, if a counterexample was found.
    pub note: Option<String>,
}

/// What a search says about a theorem's statement, as
/// `check --counterexamples` reports it (§9.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Verdict {
    /// A counterexample: the statement is false.
    False,
    /// None found in the inputs tried: evidence, not a proof.
    NoneFound,
    /// No input made the hypotheses true (T2 of
    /// docs/research/agentic-proving.md): if they contradict each other,
    /// the theorem is vacuous. Evidence, not a proof: a narrow hypothesis
    /// (a list of exactly 50 elements) can hold for none of the inputs made.
    NeverHeld,
    /// Fewer than one input in ten made the hypotheses true, but some did.
    GaveUp,
    /// Most inputs ran out of steps, or what a computation gives for them
    /// depends on what an operation answers, or none was tried (a parameter
    /// of a type with no values).
    Inconclusive,
    /// Out of scope: why.
    NotApplicable,
}

/// That few values were found of the type shown as `ty`, and how many.
pub(crate) fn few_found((ty, values): &(String, usize)) -> String {
    match values {
        1 => format!("only 1 value of `{ty}` was found"),
        _ => format!("only {values} different values of `{ty}` were found"),
    }
}

impl TheoremSearch {
    /// The verdict, and the line that says it.
    pub fn verdict(&self) -> (Verdict, String) {
        let log = &self.log;
        if let Some(why) = &log.out_of_scope {
            return (
                Verdict::NotApplicable,
                format!("not applicable: {}", stitchwort_elab::shown::cut(why)),
            );
        }
        if let Some(found) = &log.found {
            let mut found = found.join(", ");
            stitchwort_elab::shown::numbers_apart(&mut [&mut found]);
            return (Verdict::False, format!("counterexample: {found}"));
        }
        if log.disagreed {
            return (
                Verdict::False,
                "internal error: the fast runtime found a counterexample the reference \
                 evaluator doesn't confirm; please report it"
                    .to_string(),
            );
        }
        let held = log.tried - log.discarded - log.out_of_steps;
        if log.tried == 0
            && let Some(ty) = &log.no_values_of
        {
            return (
                Verdict::Inconclusive,
                format!("inconclusive (no value of `{ty}` was found, so no input was tried)"),
            );
        }
        if log.tried == 0 {
            return (
                Verdict::Inconclusive,
                "inconclusive (no input was tried)".to_string(),
            );
        }
        if log.out_of_steps * 2 > log.tried {
            return (
                Verdict::Inconclusive,
                "inconclusive (ran out of steps)".to_string(),
            );
        }
        if log.unanswered * 2 > held {
            return (
                Verdict::Inconclusive,
                "inconclusive (what its computation gives depends on what an operation answers)"
                    .to_string(),
            );
        }
        if held == 0 && self.refutes {
            return (
                Verdict::NeverHeld,
                format!(
                    "gave up: the hypotheses held in 0 of {} cases (as it claims: it concludes \
                     that they contradict each other)",
                    log.tried
                ),
            );
        }
        if held == 0
            && let Some(ty) = &log.no_values_of
        {
            return (
                Verdict::NeverHeld,
                format!(
                    "gave up: the hypotheses held in 0 of {} cases, but no value of `{ty}` was \
                     found, so only inputs without one were tried",
                    log.tried
                ),
            );
        }
        if held == 0
            && let Some(few) = &log.few_values_of
        {
            return (
                Verdict::NeverHeld,
                format!(
                    "gave up: the hypotheses held in 0 of {} cases, but {}, so the cases are \
                     much alike",
                    log.tried,
                    few_found(few)
                ),
            );
        }
        if held == 0 {
            return (
                Verdict::NeverHeld,
                format!(
                    "gave up: the hypotheses held in 0 of {} cases (if they contradict each \
                     other, the theorem is vacuous)",
                    log.tried
                ),
            );
        }
        if held * 10 < log.tried {
            return (
                Verdict::GaveUp,
                format!("gave up (hypotheses true in {held} of {} cases)", log.tried),
            );
        }
        let plural = if log.tried == 1 { "" } else { "s" };
        let none = format!("none in {} case{plural}", log.tried);
        if let Some(ty) = &log.no_values_of {
            return (
                Verdict::NoneFound,
                format!(
                    "{none} (evidence, not a proof), but no value of `{ty}` was found, so only \
                     inputs without one were tried: weak evidence, unless it has none"
                ),
            );
        }
        if let Some(few) = &log.few_values_of {
            return (
                Verdict::NoneFound,
                format!(
                    "{none} (evidence, not a proof), but {}: weak evidence, unless it has no more",
                    few_found(few)
                ),
            );
        }
        if let Some(weak) = self.weak_evidence() {
            let held = match weak {
                Weak::Size { held, made } => format!("up to size {held} of the {made} made"),
                Weak::Shape { held, made } => {
                    format!("of up to {held} constructors of the {made} made")
                }
            };
            return (
                Verdict::NoneFound,
                format!(
                    "{none} (evidence, not a proof), but the hypotheses held only for inputs \
                     {held}: weak evidence, unless they allow no larger ones"
                ),
            );
        }
        let sizes = if log.exhaustive {
            "every input".to_string()
        } else {
            format!("sizes up to {}", log.held_size)
        };
        (
            Verdict::NoneFound,
            format!("{none} ({sizes}; evidence, not a proof)"),
        )
    }

    /// Whether finding no counterexample says little: no value, or only few, was
    /// found of a type in the inputs, or [`TheoremSearch::weak_evidence`].
    pub fn is_weak(&self) -> bool {
        let SearchLog {
            no_values_of,
            few_values_of,
            ..
        } = &self.log;
        no_values_of.is_some() || few_values_of.is_some() || self.weak_evidence().is_some()
    }

    /// Whether the hypotheses held only for inputs far smaller than those
    /// made (SW-903): in total size (`n < 3` over numbers up to 40), or in
    /// shape (an increasing list held only short, where a list of one
    /// large number is large in total). `None` if they held for about as
    /// large ones, or nothing was discarded, or every input was tried.
    pub fn weak_evidence(&self) -> Option<Weak> {
        let log = &self.log;
        if log.exhaustive || log.discarded == 0 || log.found.is_some() {
            return None;
        }
        let far_below = |held: usize, made: usize| held * WEAK_RATIO < made;
        let made = log.enumerated_size.max(log.random_size);
        if far_below(log.held_size, made) {
            return Some(Weak::Size {
                held: log.held_size,
                made,
            });
        }
        if far_below(log.held_shape, log.tried_shape) {
            return Some(Weak::Shape {
                held: log.held_shape,
                made: log.tried_shape,
            });
        }
        None
    }
}

/// How far below the inputs made the hypotheses held for the evidence to be
/// weak: under a quarter of their size (SW-903).
pub const WEAK_RATIO: usize = 4;

/// Hypotheses that held only for small inputs (SW-903): the largest size
/// (or shape) of an input they held for, and of one made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Weak {
    Size { held: usize, made: usize },
    Shape { held: usize, made: usize },
}

impl Session {
    /// Searches the statement of every theorem of the program (not the
    /// library's) whose full name `keep` keeps, whether its proof checked or
    /// failed, within `budget`, in the order they were declared
    /// (docs/proposals/counterexample-search.md §7.3). Not a declaration
    /// the compiler made rather than the source ([`crate::audit::Generated`]):
    /// a definition's equations (`f.eqK`, docs/proposals/function-equations.md)
    /// restate its arms and are proved by construction, so a search could
    /// only spend its inputs on them, a line per arm of every function
    /// (SW-1051); nor its `f.induct`, `f.unfold` or a type's lemmas.
    pub fn search_theorems(
        &mut self,
        budget: Budget,
        keep: &dyn Fn(&str) -> bool,
    ) -> Vec<TheoremSearch> {
        self.search_kept(budget, &|path, _| !path.starts_with("Std.") && keep(path))
    }

    /// [`Session::search_theorems`] of the theorems that the library files
    /// `named` declare: paths under `std/` (`Nat/Arith.sw`, or
    /// `core/Division.sw` for one of the core's), of files checked here.
    pub fn search_library_theorems(
        &mut self,
        budget: Budget,
        named: &[String],
    ) -> Vec<TheoremSearch> {
        let sources: Vec<String> = (self.sources.iter())
            .map(|(_, source)| source.name.clone())
            .collect();
        self.search_kept(budget, &|path, span| {
            let Some(source) = sources.get(span.file.index()) else {
                return false;
            };
            let file = match source.strip_prefix("std/") {
                Some(file) => file,
                // The core's files are read as one.
                None if source == "<prelude>" => {
                    stitchwort_elab::core_file_at(span.start as usize).0
                }
                None => return false,
            };
            path.starts_with("Std.") && named.iter().any(|n| n == file)
        })
    }

    fn search_kept(
        &mut self,
        budget: Budget,
        keep: &dyn Fn(&str, Span) -> bool,
    ) -> Vec<TheoremSearch> {
        let g = &self.elab.ev();
        let generated = crate::audit::Generated::new(g);
        let theorems: Vec<(DefId, String, bool)> = (0..g.env.defs().len())
            .map(DefId)
            .filter_map(|id| {
                let def = g.def(id);
                let path = def.path().to_string();
                let state = def.state();
                (def.theorem()
                    && def.assumption().is_none()
                    && !path.contains('%')
                    && !generated.contains(g, id)
                    && matches!(state, State::Final | State::Failed)
                    && keep(&path, def.span()))
                // Checked assuming an open goal holds isn't checked: a
                // counterexample may only show the goal is false.
                .then(|| {
                    let checked = state == State::Final && !self.elab.relies_on_goal(id);
                    (id, def.name().to_string(), checked)
                })
            })
            .collect();
        theorems
            .into_iter()
            .map(|(id, name, checked)| self.search_theorem(id, &name, checked, budget))
            .collect()
    }
}

/// The steps that each instruction of a compiled checker counts for: making it
/// takes about a microsecond, and a search that shrinks a counterexample
/// compiles its checker again and again.
const INSTRUCTION_STEPS: u64 = 5;

/// Runs `checker` on each of `inputs` on the fast runtime, telling `each`
/// the results and the steps each took, until it says to stop. `false` if it
/// can't run there.
pub fn run_fast(
    g: &Ev,
    limits: Limits,
    checker: &Term,
    inputs: &[Vec<Term>],
    each: &mut dyn FnMut(usize, Option<u64>, u64) -> bool,
) -> bool {
    let Some((pair, _)) = g.env.registry().ctor(Builtin::MkPair) else {
        return false;
    };
    let arity = inputs.first().map_or(0, Vec::len);
    if arity == 0 || inputs.iter().any(|input| input.len() != arity) {
        return false;
    }
    let mk_pair = |a: Term, b: Term| Term::Ctor(pair, 0, vec![Rc::new(a), Rc::new(b)]);
    // One input's values as nested pairs, `(x1, (x2, x3))`.
    let tuple = |input: &[Term]| -> Term {
        let mut values = input.iter().rev().cloned();
        let last = values.next().expect("at least one input");
        values.fold(last, |rest, value| mk_pair(value, rest))
    };
    fn tree(inputs: &[Term], mk_pair: &dyn Fn(Term, Term) -> Term) -> Term {
        if inputs.len() == 1 {
            return inputs[0].clone();
        }
        let middle = inputs.len() / 2;
        mk_pair(
            tree(&inputs[..middle], mk_pair),
            tree(&inputs[middle..], mk_pair),
        )
    }
    let tuples: Vec<Term> = inputs.iter().map(|input| tuple(input)).collect();
    let entry = mk_pair(checker.clone(), tree(&tuples, &mk_pair));
    let Ok(program) = stitchwort_rt::lower_main(g, limits, &entry, stitchwort_rt::MainRow::IO)
    else {
        return false;
    };
    let pair_tag = program.shapes.pair;
    let mut machine = stitchwort_rt::Machine::new(
        &program,
        stitchwort_rt::Limits {
            steps: FAST_STEPS,
            frames: limits.frames,
            native_frames: limits.frames,
            // A step per word of a big number, so that an input's steps
            // bound its time and memory (SW-907).
            number_words: true,
        },
    );
    let parts = |value: &Value| -> Option<(Value, Value)> {
        match value {
            Value::Data(tag, fields) if *tag == pair_tag && fields.len() == 2 => {
                Some((fields[0].clone(), fields[1].clone()))
            }
            _ => None,
        }
    };
    machine.reset_steps();
    let Some((function, inputs_tree)) = machine.entry().ok().as_ref().and_then(parts) else {
        return false;
    };
    // The leaves of the tree, in order, as the machine's values.
    let mut leaves = Vec::with_capacity(tuples.len());
    let mut pending = vec![(inputs_tree, tuples.len())];
    while let Some((node, count)) = pending.pop() {
        if count == 1 {
            leaves.push(node);
            continue;
        }
        let Some((left, right)) = parts(&node) else {
            return false;
        };
        let middle = count / 2;
        // The left half is taken first.
        pending.push((right, count - middle));
        pending.push((left, middle));
    }
    // Each input's values, taken apart before any is run.
    let mut calls = Vec::with_capacity(leaves.len());
    for leaf in leaves {
        let mut args = Vec::with_capacity(arity);
        let mut rest = leaf;
        for _ in 1..arity {
            let Some((value, more)) = parts(&rest) else {
                return false;
            };
            args.push(value);
            rest = more;
        }
        args.push(rest);
        calls.push(args);
    }
    // Compiling the program and making the inputs count with the first of them.
    let instructions: usize = machine.image().codes.iter().map(|c| c.instrs.len()).sum();
    let mut making = machine.steps() + INSTRUCTION_STEPS * instructions as u64;
    for (i, args) in calls.into_iter().enumerate() {
        machine.reset_steps();
        let result = match machine.call(function.clone(), args) {
            Ok(Value::Nat(code)) => Some(code),
            _ => None,
        };
        if !each(i, result, machine.steps() + std::mem::take(&mut making)) {
            break;
        }
    }
    true
}
