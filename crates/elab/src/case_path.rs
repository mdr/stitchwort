//! The way to one case of a `cases`, as its messages show it: the splits
//! that led there, each an assignment (`xs.length = 0`). Display only: no
//! term and no verdict depends on anything here, and all of it is computed
//! aside, so that a proof's own budget doesn't either.

use std::rc::Rc;

use crate::Elaborator;
use crate::check::{Ctx, KeptCtx};
use crate::lift::within;
use crate::written_call::Split;
use stitchwort_core::pretty;
use stitchwort_core::registry::Builtin;
use stitchwort_core::term::Term;
use stitchwort_core::value::{Head, Value, force, quote_as_written_shown};
use stitchwort_core::{DefId, Name};
use stitchwort_syntax::{Diagnostic, Span};

/// The longest one side of a step may be, in characters, before its inner
/// parts are shown as `…`: a step is about a line at most.
const SIDE: usize = 90;

/// One split on the way to a case: the equation at a level of its context.
struct Step {
    level: usize,
    /// The equation's sides, or its whole type if it isn't an equation.
    sides: Vec<Side>,
    /// Whether the two sides compute to the same thing by now, which says
    /// nothing: a later split decided what this one split on.
    trivial: bool,
}

/// A value read back in the ways it may be shown.
struct Side {
    /// With a call that steps at once written as what it steps to, as
    /// messages show terms.
    shown: Term,
    /// With every call as it was written, if no part of that is a function
    /// the compiler made.
    written: Option<Term>,
    /// The call the value came from, if one was found that is shorter.
    call: Option<Term>,
}

impl Side {
    fn read(cx: &Ctx, value: &Value) -> Option<Side> {
        let g = cx.g();
        let taken = cx.with_taken_proofs(value);
        let value = taken.as_ref().unwrap_or(value);
        let made = |t: &Term| matches!(t, Term::Def(id) if g.def(*id).name().contains('%'));
        Some(Side {
            shown: pretty::shown(&g, cx.level(), value).ok()?,
            written: quote_as_written_shown(&g, cx.level(), value)
                .ok()
                .filter(|t| !t.subterms().any(|(t, _)| made(t))),
            call: None,
        })
    }

    /// Takes the first of `calls`, terms of this value, that is shorter
    /// than what would be shown.
    fn take_call(&mut self, cx: &Ctx, names: &[Name], calls: Vec<Term>) {
        let length = |t: &Term| whole(cx, names, t).chars().count();
        let shown = self.written.iter().chain([&self.shown]).map(length).min();
        self.call = (calls.into_iter()).find(|call| Some(length(call)) < shown);
    }

    /// The term to look through for what is mentioned.
    fn term(&self) -> &Term {
        self.call.as_ref().unwrap_or(&self.shown)
    }

    /// The call it came from, or the shorter of the other two ways, at most
    /// [`SIDE`] characters of it. A call can be shorter than what it steps
    /// to (`Sql.is id`, a record of functions) or longer (`if True then x
    /// else y`).
    fn print(&self, cx: &Ctx, names: &[Name]) -> String {
        let whole = |t: &Term| whole(cx, names, t);
        let (term, text) = match &self.call {
            Some(call) => (call, whole(call)),
            None => {
                let shown = whole(&self.shown);
                match self.written.as_ref().map(|t| (t, whole(t))) {
                    Some((t, text)) if text.chars().count() < shown.chars().count() => (t, text),
                    _ => (&self.shown, shown),
                }
            }
        };
        if text.chars().count() <= SIDE || pretty::full_terms() {
            return text;
        }
        limited(cx, names, term, SIDE)
    }
}

fn limited(cx: &Ctx, names: &[Name], term: &Term, limit: usize) -> String {
    pretty::side_term_for_message_in(&cx.g(), cx.e, names, term, limit)
}

/// `term` printed long enough to tell which of two is shorter, where either
/// is of a length anyone would read.
fn whole(cx: &Ctx, names: &[Name], term: &Term) -> String {
    limited(cx, names, term, 4 * SIDE)
}

/// The way to a case, for a message that may be reported: as [`shown`] says
/// it, with the case kept, so that once the message is one of the
/// declaration's errors, the values split on are shown as the calls they
/// came from ([`Elaborator::show_calls`]). Looking for those is a search, and
/// most cases that fail are only on the way to a proof.
#[derive(Clone, Default)]
pub(crate) struct CasePath {
    steps: Vec<String>,
    /// The `match`es, by where they are written, that a value here waits at.
    waits_at: Vec<Span>,
    case: Option<Rc<Case>>,
}

/// What a path, or a case's goal, is worked out from.
struct Case {
    context: KeptCtx,
    span: Span,
    of: Of,
    /// How many definitions there were: what the case may mention.
    defs: usize,
}

enum Of {
    Path {
        levels: Vec<usize>,
        beside: Vec<Value>,
    },
    Goal(Value),
    /// What the sides of a failed `byComputing` compute to. A note that
    /// comes to say what the error's label does already, `labelled`, is left
    /// out.
    Computed {
        sides: Vec<Value>,
        labelled: String,
    },
    /// The goal that `auto` or `byDecision` can't decide, as it is, or what it
    /// computes to. A note of the second that comes to say what the first does
    /// is left out.
    Undecided {
        goal: Value,
        computed: bool,
    },
}

impl CasePath {
    /// The path of the equations at `levels`, in the `cases` at `span`; as it
    /// is for good unless `keep`.
    pub(crate) fn new(
        cx: &Ctx,
        span: Span,
        levels: Vec<usize>,
        beside: &[&Value],
        keep: bool,
    ) -> CasePath {
        let (steps, waits_at) = steps(cx, &levels, beside, false);
        CasePath {
            steps,
            waits_at,
            case: (keep && !levels.is_empty()).then(|| {
                Rc::new(Case {
                    context: cx.kept(),
                    span,
                    of: Of::Path {
                        levels,
                        beside: beside.iter().map(|&v| v.clone()).collect(),
                    },
                    defs: cx.g().env.def_count(),
                })
            }),
        }
    }

    /// A case's goal, `shown`, said in the same way: without the sides of
    /// its `∧`s that say nothing once it is reported.
    pub(crate) fn goal(cx: &Ctx, span: Span, goal: &Value, shown: String) -> CasePath {
        let mut waits_at = Vec::new();
        // Its sides as they are, already computed: nothing is spent on it.
        let sides = match goal {
            Value::Eq(_, a, b) => vec![&**a, &**b],
            _ => vec![goal],
        };
        for side in sides {
            if let Value::Neutral(Head::Def(id), _) = side {
                waiting_match(cx.e, *id, &mut waits_at);
            }
        }
        CasePath {
            steps: vec![shown],
            waits_at,
            case: Some(Rc::new(Case {
                context: cx.kept(),
                span,
                of: Of::Goal(goal.clone()),
                defs: cx.g().env.def_count(),
            })),
        }
    }

    /// What `sides` compute to, `shown` ([`computed_sides`]), said in the
    /// same way: with a decision's test as `a == b` once it is reported.
    /// `labelled` is how the error's label has the same sides.
    pub(crate) fn computed(
        cx: &Ctx,
        sides: Vec<Value>,
        labelled: String,
        shown: String,
    ) -> CasePath {
        CasePath {
            steps: vec![shown],
            waits_at: Vec::new(),
            case: Some(Rc::new(Case {
                context: cx.kept(),
                span: cx.span,
                of: Of::Computed { sides, labelled },
                defs: cx.g().env.def_count(),
            })),
        }
    }

    /// The `goal` that can't be decided, or what it computes to, `shown`, said
    /// in the same way.
    pub(crate) fn undecided(cx: &Ctx, goal: &Value, computed: bool, shown: String) -> CasePath {
        CasePath {
            steps: vec![shown],
            waits_at: Vec::new(),
            case: Some(Rc::new(Case {
                context: cx.kept(),
                span: cx.span,
                of: Of::Undecided {
                    goal: goal.clone(),
                    computed,
                },
                defs: cx.g().env.def_count(),
            })),
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.steps.is_empty()
    }

    /// The `match`es a value on the way to the case waits at, for
    /// [`stitchwort_syntax::Detail::waits_at`]: what a message advises about
    /// them doesn't hang on how it shows the values.
    pub(crate) fn waits_at(&self) -> &[Span] {
        &self.waits_at
    }

    /// A message or a note, whole: the path between `before` and `after`.
    pub(crate) fn said(&self, e: &Elaborator, before: &str, after: &str) -> String {
        let line = format!("{before}{}{after}", self.steps.join(", "));
        if self.case.is_some() {
            e.decl.case_lines.borrow_mut().0.push(Line {
                text: line.clone(),
                before: before.to_string(),
                after: after.to_string(),
                path: self.clone(),
                lasts: false,
            });
        }
        line
    }
}

/// What the sides of an equation compute to, as a note says it: `` `a` `` or
/// `` `a` and `b` ``.
pub(crate) fn computed_sides<S: std::fmt::Display>(shown: impl Iterator<Item = S>) -> String {
    let quoted: Vec<String> = shown.map(|s| format!("`{s}`")).collect();
    quoted.join(" and ")
}

/// The messages and notes with the path to a case, or what a side computes
/// to, that the declaration being checked has made
/// (`state::Decl::case_lines`), reported or not.
#[derive(Default)]
pub(crate) struct CaseLines(Vec<Line>);

struct Line {
    text: String,
    before: String,
    after: String,
    path: CasePath,
    /// Whether the case mentions no definition of the attempt it was met in,
    /// so that it is there still in another.
    lasts: bool,
}

impl CaseLines {
    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The definitions numbered `defs` and up are gone, and with them the
    /// cases that may mention one.
    pub(crate) fn forget_from(&mut self, defs: usize) {
        (self.0).retain(|l| l.lasts || l.path.case.as_ref().is_some_and(|c| c.defs <= defs));
    }

    pub(crate) fn len(&self) -> usize {
        self.0.len()
    }

    /// The error that the lines from `first` on were made for is kept for
    /// when the same is asked again ([`crate::cases_failed`]), in a context
    /// that mentions no definition numbered `defs` or up.
    pub(crate) fn keep(&mut self, first: usize, defs: usize) {
        for line in self.0.iter_mut().skip(first) {
            line.lasts = (line.path.case.as_ref()).is_some_and(|c| c.context.goal_before(defs));
        }
    }
}

impl Elaborator {
    /// Shows the values split on as the calls they came from in the paths
    /// that `errors`, a declaration's own, say. Once the declaration is done
    /// with, and has failed: a proof that passes pays nothing for it.
    pub(crate) fn show_calls<'d>(&self, errors: impl IntoIterator<Item = &'d mut Diagnostic>) {
        let lines = self.decl.case_lines.take().0;
        if lines.is_empty() {
            return;
        }
        // The unknowns are another attempt's by now, or gone.
        self.attempt.without_unknowns(|| {
            for error in errors {
                let at: Vec<Span> = error.labels.iter().map(|l| l.span).collect();
                let error = &mut **error;
                // Shows the calls in `text`; whether it still says anything.
                let show = |text: &mut String| {
                    // The latest first: an earlier attempt at the same `cases`
                    // may have had other values for what prints alike.
                    let line = lines.iter().rev().find(|l| {
                        l.text == *text
                            && (l.path.case.as_ref()).is_some_and(|c| {
                                (at.iter()).any(|&at| within(at, c.span) || within(c.span, at))
                            })
                    });
                    match line.and_then(|l| self.with_calls(l)) {
                        Some(Some(said)) => *text = said,
                        Some(None) => return false,
                        None => {}
                    }
                    true
                };
                show(&mut error.message);
                error.notes.retain_mut(show);
            }
        });
    }

    /// `line` with the calls, `Some(None)` if it then says nothing new;
    /// `None` if the case no longer reads as it did.
    fn with_calls(&self, line: &Line) -> Option<Option<String>> {
        let case = line.path.case.as_ref()?;
        let cx = case.context.open(self, case.span);
        let budget = &self.kernel.machine.budget;
        let read = |reported: bool| match &case.of {
            Of::Path { levels, beside } => {
                let beside: Vec<&Value> = beside.iter().collect();
                steps(&cx, levels, &beside, reported).0
            }
            Of::Goal(goal) => budget.aside(crate::assume::side_limits(), || {
                vec![match reported {
                    true => cx.show(&crate::cases::without_trivial(&cx, goal)),
                    false => cx.show(goal),
                }]
            }),
            Of::Computed { sides, .. } => budget.aside(crate::assume::side_limits(), || {
                vec![computed_sides(sides.iter().map(|v| cx.show_unfolded(v)))]
            }),
            Of::Undecided { goal, computed } => budget.aside(crate::assume::side_limits(), || {
                vec![match computed {
                    true => cx.show_unfolded(goal),
                    false => cx.show(goal),
                }]
            }),
        };
        if read(false) != line.path.steps {
            return None;
        }
        self.present.reported.set(true);
        let now = read(true);
        let said_already = match &case.of {
            Of::Undecided {
                goal,
                computed: true,
            } => budget.aside(crate::assume::side_limits(), || vec![cx.show(goal)] == now),
            _ => false,
        };
        self.present.reported.set(false);
        if said_already {
            return Some(None);
        }
        let now = now.join(", ");
        if matches!(&case.of, Of::Computed { labelled, .. } if *labelled == now) {
            return Some(None);
        }
        Some(Some(format!("{}{now}{}", line.before, line.after)))
    }
}

/// What the equations at `levels` say, oldest first, so that the split
/// nearest the case is last. `beside`: what the message shows next to the
/// path, whose variables keep their names.
///
/// Left out are the steps that say nothing: one whose sides are the same by
/// now, and one that says what a variable the compiler named (`head✝`) is,
/// where nothing else shown mentions it (a split puts the constructor in the
/// variable's place everywhere). A field the compiler named that nothing
/// else mentions is written `_`: `f x = Some _`. If every step is one of
/// those, all are shown, so that a path is empty only before any split.
///
/// Each step is read and printed on a budget of its own
/// ([`crate::assume::side_limits`]), and is `…` where that isn't enough.
///
/// A value split on is as it computes: [`CasePath`] is for a message that
/// may be reported.
pub(crate) fn shown(cx: &Ctx, levels: &[usize], beside: &[&Value]) -> Vec<String> {
    steps(cx, levels, beside, false).0
}

/// [`shown`], and the `match`es the values shown wait at; with `calls`, a
/// value split on is shown as the call it came from
/// ([`crate::written_call`]), where one is found that is shorter.
fn steps(cx: &Ctx, levels: &[usize], beside: &[&Value], calls: bool) -> (Vec<String>, Vec<Span>) {
    let budget = &cx.g().machine.budget;
    let aside = crate::assume::side_limits;
    let mut steps: Vec<Step> = (levels.iter())
        .map(|&l| {
            budget
                .aside(aside(), || read(cx, l))
                .unwrap_or_else(|| Step {
                    level: l,
                    sides: Vec::new(),
                    trivial: false,
                })
        })
        .collect();
    if calls {
        find_calls(cx, levels, &mut steps, beside);
    }
    let mut mentions = vec![0usize; cx.level()];
    for side in steps.iter().filter(|s| !s.trivial).flat_map(|s| &s.sides) {
        count(side.term(), &mut mentions);
    }
    for value in beside {
        let read = budget.aside(aside(), || pretty::shown(&cx.g(), cx.level(), value).ok());
        match read {
            Some(term) => count(&term, &mut mentions),
            // Unread, it may mention any of them.
            None => mentions.iter_mut().for_each(|n| *n += 2),
        }
    }
    let unnamed = |l: usize| cx.names[l].contains('✝') && mentions[l] <= 1;
    let says_something = |step: &Step| {
        let names_a_variable = match &step.sides[..] {
            [left, _] => variable(cx, &left.shown).is_some_and(unnamed),
            _ => false,
        };
        !step.trivial && (!names_a_variable || crate::cases::is_fallback(cx, step.level))
    };
    let mut kept: Vec<&Step> = steps.iter().filter(|s| says_something(s)).collect();
    if kept.is_empty() {
        kept = steps.iter().collect();
    }
    let mut names = cx.shown_names(false);
    for step in &kept {
        if let [_, right] = &step.sides[..] {
            let mut fields = Vec::new();
            constructor_fields(cx, &right.shown, &mut fields);
            for l in fields.into_iter().filter(|&l| unnamed(l)) {
                names[l] = "_".into();
            }
        }
    }
    let mut waits_at = Vec::new();
    for side in kept.iter().flat_map(|s| &s.sides) {
        if let Term::Def(id) = side.shown.spine().0 {
            waiting_match(cx.e, *id, &mut waits_at);
        }
    }
    let texts = (kept.into_iter())
        .map(|step| {
            let text = budget.aside(aside(), || match &step.sides[..] {
                [] => "…".to_string(),
                sides => (sides.iter())
                    .map(|side| side.print(cx, &names))
                    .collect::<Vec<_>>()
                    .join(" = "),
            });
            match crate::cases::is_fallback(cx, step.level) {
                true => format!("{text} (fallback)"),
                false => text,
            }
        })
        .collect();
    (texts, waits_at)
}

/// Adds where the `match` is written that `head`, the function a value is a
/// call of, was generated for, if it was: the value waits for what that
/// `match` takes apart.
fn waiting_match(e: &Elaborator, head: DefId, out: &mut Vec<Span>) {
    if e.kernel.def(head).name().contains(".%match")
        && let Some((_, span)) = e.tables.lifted.iter().find(|(lifted, _)| *lifted == head)
        && !out.contains(span)
    {
        out.push(*span);
    }
}

/// Finds the calls that the values split on at `levels` came from, for
/// `steps`, those levels' steps.
fn find_calls(cx: &Ctx, levels: &[usize], steps: &mut [Step], beside: &[&Value]) {
    let g = cx.g();
    let budget = &g.machine.budget;
    let aside = crate::assume::side_limits;
    let sides = |l: usize| -> Option<Split> {
        budget.aside(aside(), || {
            let Value::Eq(_, a, b) = force(&g, cx.types[l].clone()).ok()? else {
                return None;
            };
            let split = force(&g, (*a).clone()).ok()?;
            Some(Split {
                value: split,
                is: force(&g, (*b).clone()).ok()?,
                wanted: false,
            })
        })
    };
    let comp = g.env.registry().loaded_data(Builtin::Comp);
    let stuck = |v: &Value| match v {
        Value::Neutral(Head::Var(..), spine) => !spine.is_empty(),
        Value::Neutral(..) => true,
        _ => false,
    };
    let (mut splits, mut of) = (Vec::new(), Vec::new());
    for (i, (step, &l)) in steps.iter().zip(levels).enumerate() {
        if step.trivial || step.sides.len() != 2 {
            continue;
        }
        if let Some(mut split) = sides(l) {
            // Not a computation taken apart into what it did: `cases` advises
            // on that by its value (`match reify`).
            let computation = matches!(split.is, Value::Ctor(d, ..) if Some(d) == comp);
            split.wanted = stuck(&split.value) && !computation;
            splits.push(split);
            of.push(i);
        }
    }
    // The hypotheses too, oldest first: those a split has replaced since are
    // the nearest to what the statement says.
    let mut seeds: Vec<&Value> = budget.aside(aside(), || {
        (0..cx.level())
            .filter(|&l| crate::cases::is_fact(cx, &cx.types[l]) && !levels.contains(&l))
            .map(|l| &cx.types[l])
            .collect()
    });
    seeds.extend(beside);
    let found = crate::written_call::find(cx, &splits, &seeds);
    let names = cx.shown_names(false);
    for (i, calls) in of.into_iter().zip(found) {
        if !calls.is_empty() {
            budget.aside(aside(), || steps[i].sides[0].take_call(cx, &names, calls));
        }
    }
}

fn read(cx: &Ctx, level: usize) -> Option<Step> {
    let ty = &cx.types[level];
    Some(match force(&cx.g(), ty.clone()).ok()? {
        Value::Eq(_, a, b) => Step {
            level,
            sides: vec![Side::read(cx, &a)?, Side::read(cx, &b)?],
            trivial: cx.conv_now(&a, &b).unwrap_or(false),
        },
        _ => Step {
            level,
            sides: vec![Side::read(cx, ty)?],
            trivial: false,
        },
    })
}

/// Adds the times `term` mentions each variable of its context.
fn count(term: &Term, mentions: &mut [usize]) {
    let level = mentions.len();
    for (t, binders) in term.subterms() {
        if let Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) = t
            && let Some(l) = (i.checked_sub(binders)).and_then(|i| level.checked_sub(i + 1))
        {
            mentions[l] += 1;
        }
    }
}

/// The level of the variable that `term` is, if it is one.
fn variable(cx: &Ctx, term: &Term) -> Option<usize> {
    match term.strip_loc() {
        Term::Var(i) => cx.level().checked_sub(i + 1),
        _ => None,
    }
}

/// The variables that are whole fields of the constructors `term` is made
/// of: `x` and `xs` in `Some [x, ..xs]`.
fn constructor_fields(cx: &Ctx, term: &Term, out: &mut Vec<usize>) {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        if let Term::Ctor(_, _, args) = term.strip_loc() {
            for arg in args.iter() {
                out.extend(variable(cx, arg));
                pending.push(arg);
            }
        }
    }
}
