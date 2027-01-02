//! Counts what keeping the parts of a proof would save: stage 0 of
//! docs/proposals/refusal-cost-design.md (SW-9369). It measures and changes
//! nothing: no term, no verdict, no step, and it is there to be deleted once
//! the decision is taken.
//!
//! A **known part** is an expression checked against a proposition where
//! neither the goal nor the type or value of a variable in scope holds an
//! unknown, which doesn't call its own theorem, and which at its end has
//! solved no unknown from outside and left no check waiting. For a
//! declaration with a failed pass over its body, printed under
//! `STITCHWORT_RETRY_METRICS`:
//!
//! - per pass, its steps: those in known parts that succeeded (the
//!   outermost, at any depth of parts that failed), those in the innermost
//!   that failed, and the rest (the code that joins them); and those in the
//!   outermost parts that failed;
//! - the steps that stage 1 (refusals kept), stage 2 (proofs kept) and both
//!   would have left out, if a part met again cost nothing. Neither counts
//!   what admitting or finding a kept part costs;
//! - how many checks weren't known parts, and why.
//!
//! A part is met again where the expression at the same place is asked the
//! same goal in the same scope, compared as terms. Reading these is on the
//! side, in no count of steps, and they are written with no call computed
//! (as written): what is computed is found computed later, and the memos of
//! failures go by the steps a check takes. So two goals that differ only in
//! what is computed in them count as two.

use std::cell::{Cell, RefCell};
use std::mem::{Discriminant, discriminant};

use stitchwort_core::collections::HashMap;
use stitchwort_core::value::{quote_as_written, same_term};
use stitchwort_core::{Sort, Term, Value};
use stitchwort_syntax::Span;
use stitchwort_syntax::ast::Expr;

use crate::Elaborator;
use crate::check::{Ctx, Result};
use crate::known_arms::{self, Modes};
use crate::retries::Site;

/// The most nodes a goal and scope are read to.
const MOST_NODES: u64 = 4_000_000;

/// The most steps writing one of them out takes.
const MOST_READ_STEPS: u64 = 20_000_000;

thread_local! {
    static COLLECTED: RefCell<Option<Vec<String>>> = const { RefCell::new(None) };
    static COLLECTING: Cell<bool> = const { Cell::new(false) };
    static STATE: RefCell<State> = RefCell::new(State::default());
}

/// Starts counting on this thread and keeping the lines, for a test.
pub fn start_collecting() {
    COLLECTED.with(|c| *c.borrow_mut() = Some(Vec::new()));
    COLLECTING.set(true);
}

/// Stops, and gives the lines.
pub fn finish_collecting() -> Vec<String> {
    COLLECTING.set(false);
    COLLECTED.with(|c| c.borrow_mut().take().unwrap_or_default())
}

/// Whether anything is counted: every hook asks this first.
#[inline]
pub(crate) fn on() -> bool {
    crate::retries::printing() || COLLECTING.get()
}

/// The steps of a check or a pass, and how they divide. Each is a sum over
/// what is inside, so that what isn't a known part passes on its own parts'.
#[derive(Clone, Copy, Default, Debug)]
struct Tally {
    /// Steps in the outermost known parts that succeeded.
    proved: u64,
    /// Of `proved`, on parts proved before.
    proved_again: u64,
    /// Steps in the outermost known parts that failed.
    refused: u64,
    /// Of `refused`, in known parts inside that succeeded.
    inner_proved: u64,
    /// Steps in the innermost known parts that failed, without those of
    /// `inner_proved`: the wrong parts themselves. The rest of `refused` is
    /// code that joins parts.
    wrong: u64,
    /// Of `refused`, on parts refused before under the same rules, and under
    /// other rules only.
    again_same: u64,
    again_other: u64,
    /// What each stage leaves out, at whatever depth: stage 1 where a part
    /// is refused again only under the same rules, and under any.
    one_same: u64,
    one_any: u64,
    two: u64,
    both_same: u64,
    both_any: u64,
}

impl Tally {
    fn add(&mut self, other: Tally) {
        self.proved += other.proved;
        self.proved_again += other.proved_again;
        self.refused += other.refused;
        self.inner_proved += other.inner_proved;
        self.wrong += other.wrong;
        self.again_same += other.again_same;
        self.again_other += other.again_other;
        self.one_same += other.one_same;
        self.one_any += other.one_any;
        self.two += other.two;
        self.both_same += other.both_same;
        self.both_any += other.both_any;
    }

    /// The tally of a known part of `steps` steps with `inner` inside it.
    fn of_part(steps: u64, inner: Tally, ok: bool, before: Before) -> Tally {
        let mut tally = inner;
        if ok {
            tally.proved = steps;
            tally.proved_again = if before.proved { steps } else { inner.two };
            tally.refused = 0;
            tally.inner_proved = 0;
            tally.wrong = 0;
            tally.again_same = 0;
            tally.again_other = 0;
            if before.proved {
                tally.two = steps;
                tally.both_same = steps;
                tally.both_any = steps;
            }
        } else {
            tally.refused = steps;
            tally.inner_proved = inner.proved + inner.inner_proved;
            if inner.refused == 0 {
                tally.wrong = steps.saturating_sub(tally.inner_proved);
            }
            tally.proved = 0;
            tally.proved_again = 0;
            tally.again_same = if before.refused_same {
                steps
            } else {
                inner.one_same
            };
            tally.again_other = if before.refused_same {
                0
            } else if before.refused {
                steps - inner.one_same
            } else {
                inner.one_any - inner.one_same
            };
            if before.refused_same {
                tally.one_same = steps;
                tally.both_same = steps;
            }
            if before.refused {
                tally.one_any = steps;
                tally.both_any = steps;
            }
        }
        tally
    }
}

/// What was met before of a part.
#[derive(Clone, Copy, Default, Debug)]
struct Before {
    proved: bool,
    refused: bool,
    refused_same: bool,
}

/// What the rules in force are: what a failed arm compares, and which
/// retries of a whole body are running, which that takes to be the same all
/// through an attempt at one. `None` in a declaration where the first isn't
/// everything.
type Rules = Option<(Modes, (bool, bool), bool, Running)>;

/// How many retries of each [`Site`] are running.
type Running = [u8; SITES];

/// More than the sites there are.
const SITES: usize = 64;

/// A goal and the scope it is asked in.
struct Asked {
    goal: Term,
    variables: Vec<Variable>,
}

struct Variable {
    name: Option<String>,
    ty: Term,
    /// `None` for one that stands for itself, or for a proof.
    value: Option<Term>,
}

impl Asked {
    fn same(&self, other: &Asked) -> bool {
        self.variables.len() == other.variables.len()
            && same_term(&self.goal, &other.goal)
            && (self.variables.iter().zip(&other.variables)).all(|(a, b)| {
                a.name == b.name
                    && same_term(&a.ty, &b.ty)
                    && match (&a.value, &b.value) {
                        (None, None) => true,
                        (Some(a), Some(b)) => same_term(a, b),
                        _ => false,
                    }
            })
    }
}

struct Met {
    asked: Asked,
    proved: bool,
    refused: Vec<Rules>,
}

/// Why a check of a proposition isn't a known part.
#[derive(Clone, Copy, Debug)]
enum Spoiled {
    OwnCall,
    UnknownGoal,
    UnknownScope,
    Unread,
    SolvedOutside,
    Waiting,
}

const SPOILED: [&str; 6] = [
    "own_call",
    "unknown_goal",
    "unknown_scope",
    "unread",
    "solved_outside",
    "left_waiting",
];

struct State {
    running: Running,
    /// The tallies of the pass and of the known parts open in it: empty
    /// outside a pass.
    open: Vec<Tally>,
    passes: Vec<(bool, u64, Tally)>,
    met: HashMap<(Span, Discriminant<Expr>), Vec<Met>>,
    known: u64,
    spoiled: [u64; SPOILED.len()],
    /// Known parts that declared a helper, and failed ones that left a note
    /// for what is around them: counted as known all the same.
    made_helper: u64,
    left_note: u64,
}

impl Default for State {
    fn default() -> State {
        State {
            running: [0; SITES],
            open: Vec::new(),
            passes: Vec::new(),
            met: HashMap::default(),
            known: 0,
            spoiled: [0; SPOILED.len()],
            made_helper: 0,
            left_note: 0,
        }
    }
}

/// A retry of `site` starts (`by` 1) or ends (-1). Only those of a whole body
/// are noted: one at a node is part of the code around a part, or of it.
pub(crate) fn retrying(site: Site, by: i8) {
    if matches!(
        site,
        Site::VariablesBody
            | Site::SettleBody
            | Site::PropositionsBody
            | Site::LocalRetries
            | Site::CostTimes
            | Site::RetypeTotal
            | Site::CheckedFurther
            | Site::RowsKnown
            | Site::RowsJoined
            | Site::LastCheck
            | Site::CasesFollowed
            | Site::NoEarlyLooks
            | Site::NoFieldsTaken
            | Site::SaidWhere
            | Site::BothBranches
            | Site::ClosedArms
    ) {
        STATE.with_borrow_mut(|s| {
            let n = &mut s.running[site as usize];
            *n = n.saturating_add_signed(by);
        });
    }
}

/// The steps taken, without those taken on the side.
fn steps(e: &Elaborator) -> u64 {
    let budget = &e.kernel.machine.budget;
    budget.steps_so_far().saturating_sub(budget.aside_work())
}

/// `attempt`, a pass over a body, counted.
#[inline(never)]
pub(crate) fn pass<T>(
    e: &mut Elaborator,
    attempt: impl FnOnce(&mut Elaborator) -> Result<T>,
) -> Result<T> {
    let inside = STATE.with_borrow(|s| !s.open.is_empty());
    if inside {
        return attempt(e);
    }
    STATE.with_borrow_mut(|s| s.open.push(Tally::default()));
    let before = steps(e);
    let result = attempt(e);
    let took = steps(e).saturating_sub(before);
    STATE.with_borrow_mut(|s| {
        let tally = s.open.pop().unwrap_or_default();
        s.open.clear();
        s.passes.push((result.is_ok(), took, tally));
    });
    result
}

/// `check` of `expr` against `expected`, counted if it is a known part.
///
/// The goal and scope are read once it is checked: reading computes values
/// that the check would then find computed, and take fewer steps than it
/// does with nothing counted. A goal that had an unknown has it still, or
/// the check solved one from outside, which spoils the part anyway.
#[inline(never)]
pub(crate) fn counted(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    check: fn(&mut Ctx, &Expr, &Value) -> Result<Term>,
) -> Result<Term> {
    if STATE.with_borrow(|s| s.open.is_empty()) {
        return check(cx, expr, expected);
    }
    let rules = known_arms::modes(cx).map(|modes| {
        let searches = crate::unfold_path::searches();
        let running = STATE.with_borrow(|s| s.running);
        (modes, searches, cx.parts_as_written, running)
    });
    let began = Box::new(known_arms::began(cx));
    let level = cx.level();
    let waited = known_arms::something_waits(cx);
    let obligations = cx.e.attempt.obligations.borrow().len();
    let defs = cx.g().env.def_count();
    STATE.with_borrow_mut(|s| s.open.push(Tally::default()));
    let before = steps(cx.e);
    let result = check(cx, expr, expected);
    let took = steps(cx.e).saturating_sub(before);
    let inner = STATE.with_borrow_mut(|s| s.open.pop().unwrap_or_default());
    let read = match cx.level() == level {
        true => read(cx, expr, expected),
        false => Some(Err(Spoiled::Unread)),
    };
    let asked = match read {
        Some(Ok(_)) if !known_arms::solved_from_outside(cx, &began).is_empty() => {
            Some(Err(Spoiled::SolvedOutside))
        }
        Some(Ok(_))
            if result.is_ok()
                && (cx.e.attempt.obligations.borrow().len() > obligations
                    || (!waited && known_arms::something_waits(cx))) =>
        {
            Some(Err(Spoiled::Waiting))
        }
        read => read,
    };
    let asked = match asked {
        Some(Ok(asked)) => asked,
        not_a_part => {
            if let Some(Err(why)) = not_a_part {
                spoiled(expr, why);
            }
            STATE.with_borrow_mut(|s| {
                if let Some(around) = s.open.last_mut() {
                    around.add(inner);
                }
            });
            return result;
        }
    };
    let made_helper = cx.g().env.def_count() > defs;
    let left_note = result.is_err() && known_arms::left_a_note(cx, &began);
    let key = (expr.span(), discriminant(expr));
    STATE.with_borrow_mut(|s| {
        s.known += 1;
        s.made_helper += u64::from(made_helper);
        s.left_note += u64::from(left_note);
        let met = s.met.entry(key).or_default();
        let at = match met.iter().position(|m| m.asked.same(&asked)) {
            Some(at) => at,
            None => {
                met.push(Met {
                    asked,
                    proved: false,
                    refused: Vec::new(),
                });
                met.len() - 1
            }
        };
        let met = &mut met[at];
        let before = Before {
            proved: met.proved,
            refused: !met.refused.is_empty(),
            refused_same: rules.is_some() && met.refused.contains(&rules),
        };
        if result.is_ok() {
            met.proved = true;
        } else if !met.refused.contains(&rules) {
            met.refused.push(rules);
        }
        let tally = Tally::of_part(took, inner, result.is_ok(), before);
        if let Some(around) = s.open.last_mut() {
            around.add(tally);
        }
    });
    result
}

#[cold]
fn spoiled(expr: &Expr, why: Spoiled) {
    STATE.with_borrow_mut(|s| s.spoiled[why as usize] += 1);
    if crate::retries::tracing() {
        let at = crate::retries::place(Some(expr.span()));
        eprintln!("parts: not known at {at}: {}", SPOILED[why as usize]);
    }
}

/// What `expr` is asked, if `expected` is a proposition; the reason if it is
/// one that can't be a known part.
fn read(cx: &Ctx, expr: &Expr, expected: &Value) -> Option<std::result::Result<Asked, Spoiled>> {
    let g = cx.g();
    crate::cases_failed::aside_within(cx, u64::MAX, || {
        // Read with no call computed that isn't computed already, also to
        // tell a proposition ([`is_proposition`]): what is computed here a
        // later check would find computed, take fewer steps, and so not be
        // kept as failed by the memos that go by steps.
        let mut left = MOST_NODES;
        let mut closed = |value: &Value| -> Result<std::result::Result<Term, bool>> {
            let budget = &g.machine.budget;
            let written =
                budget.limited_work(MOST_READ_STEPS, || quote_as_written(&g, cx.level(), value))?;
            let Some(term) = written else {
                return Ok(Err(false));
            };
            let mut unknown = false;
            for (t, _) in term.subterms() {
                let Some(fewer) = left.checked_sub(1) else {
                    return Ok(Err(false));
                };
                left = fewer;
                unknown |= matches!(t, Term::Meta(_));
            }
            Ok(if unknown { Err(true) } else { Ok(term) })
        };
        let goal = closed(expected)?;
        if let Ok(written) = &goal
            && !is_proposition(cx, expected, written)?
        {
            return Ok(None);
        }
        // An unknown goal or one too large is counted only where it is seen
        // to be a proposition, which takes no read.
        if goal.is_err() && !crate::patlet::proposition(cx, expected)? {
            return Ok(None);
        }
        if calls_itself(cx, expr) {
            return Ok(Some(Err(Spoiled::OwnCall)));
        }
        let goal = match goal {
            Ok(goal) => goal,
            Err(true) => return Ok(Some(Err(Spoiled::UnknownGoal))),
            Err(false) => return Ok(Some(Err(Spoiled::Unread))),
        };
        let mut variables = Vec::with_capacity(cx.level());
        for l in 0..cx.level() {
            let itself = crate::matching::is_var(&cx.env[l], l);
            let ty = closed(&cx.types[l])?;
            let value = match itself {
                true => Ok(None),
                false => closed(&cx.env[l])?.map(Some),
            };
            let (ty, value) = match (ty, value) {
                (Ok(ty), Ok(value)) => (ty, value),
                (Err(true), _) | (_, Err(true)) => return Ok(Some(Err(Spoiled::UnknownScope))),
                _ => return Ok(Some(Err(Spoiled::Unread))),
            };
            variables.push(Variable {
                name: cx.name_of_level(l).map(|n| n.to_string()),
                ty,
                value,
            });
        }
        Ok(Some(Ok(Asked { goal, variables })))
    })
}

/// Whether `expected`, written as `written`, is a proposition: by the sort
/// its head's type gives it, without computing it.
fn is_proposition(cx: &Ctx, expected: &Value, written: &Term) -> Result<bool> {
    let sort = match written.strip_loc() {
        Term::Eq(..) => return Ok(true),
        Term::Pi(..) => return crate::patlet::proposition(cx, expected),
        Term::Data(d, _) => return Ok(cx.g().data(*d).sort() == Sort::Prop),
        _ => crate::rewrite::read_off_type(cx, written)?,
    };
    Ok(matches!(sort, Some(Value::Sort(Sort::Prop))))
}

/// Whether `expr` names the declaration being checked, going by the last part
/// of its name.
fn calls_itself(cx: &Ctx, expr: &Expr) -> bool {
    let owner = cx.e.decl.owner.borrow();
    let Some(own) = owner.first().and_then(|key| key.rsplit('.').next()) else {
        return false;
    };
    crate::module::free_names_of(expr).iter().any(|r| match r {
        crate::module::Ref::Name(name) => name.text.rsplit('.').next() == Some(own),
        crate::module::Ref::Dot(_, field, _) => field == own,
    })
}

/// How the `steps` of a pass, or of all, divide: `proved`, `inner_proved`,
/// `wrong` and `joining` add up to them.
fn counts(steps: u64, t: &Tally) -> String {
    let joining = steps.saturating_sub(t.proved + t.inner_proved + t.wrong);
    format!(
        "steps={steps} proved={} inner_proved={} wrong={} joining={joining} refused={} \
         proved_again={} again_same={} again_other={}",
        t.proved, t.inner_proved, t.wrong, t.refused, t.proved_again, t.again_same, t.again_other,
    )
}

/// A declaration is about to be checked.
pub(crate) fn begin_declaration() {
    STATE.with_borrow_mut(|s| *s = State::default());
}

/// The declaration `label` has been checked: says what was counted, if a pass
/// over its body failed.
pub(crate) fn end_declaration(label: impl FnOnce() -> String) {
    let state = STATE.with_borrow_mut(std::mem::take);
    if state.passes.iter().all(|(ok, ..)| *ok) {
        return;
    }
    let label = label();
    let mut total = Tally::default();
    let mut sum = 0;
    let mut lines = Vec::new();
    for (i, (ok, steps, tally)) in state.passes.iter().enumerate() {
        sum += steps;
        total.add(*tally);
        lines.push(format!(
            "parts {label}: pass {} {} {}",
            i + 1,
            if *ok { "ok" } else { "failed" },
            counts(*steps, tally),
        ));
    }
    lines.push(format!(
        "parts {label}: total passes={} {}",
        state.passes.len(),
        counts(sum, &total),
    ));
    lines.push(format!(
        "parts {label}: left one_same={} one_any={} two={} both_same={} both_any={}",
        sum.saturating_sub(total.one_same),
        sum.saturating_sub(total.one_any),
        sum.saturating_sub(total.two),
        sum.saturating_sub(total.both_same),
        sum.saturating_sub(total.both_any),
    ));
    let spoiled: Vec<String> = (SPOILED.iter().zip(state.spoiled))
        .map(|(name, n)| format!("{name}={n}"))
        .collect();
    lines.push(format!(
        "parts {label}: checks known={} made_helper={} left_note={} {}",
        state.known,
        state.made_helper,
        state.left_note,
        spoiled.join(" "),
    ));
    if crate::retries::printing() {
        for line in &lines {
            eprintln!("{line}");
        }
    }
    COLLECTED.with_borrow_mut(|c| {
        if let Some(c) = c {
            c.extend(lines);
        }
    });
}
