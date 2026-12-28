//! The tries of a `cases` that failed after a long search, kept while their
//! declaration is checked, so that the same question isn't searched again
//! (SW-8137).
//!
//! A proof that fails is elaborated again in other ways: each enclosing
//! `match` once more without the partial unfold ([`crate::unfold_path`]), a
//! pattern `let` as projections and then as a `match`
//! ([`crate::patlet`]), the whole body with other rules for its unknowns
//! (`Elaborator::with_local_retries`). Each way checks every `cases` inside
//! again, and one that ran out of its 20 million steps took them all again:
//! inside seven `match`es, over thirty times.
//!
//! What those ways change can change what a `cases` is asked: its goal, or
//! the facts in scope. Then it is another question, and is searched. Where
//! they left both as they were, a `cases` with no `t` and no named values
//! has nothing else to differ in: it elaborates nothing the proof wrote.
//! So a try is known to fail only if everything its search reads is alike
//! ([`Question`]): the goal, the type and the value of every variable, by
//! their terms, the try's own kind, and whether the partial unfold is on.
//!
//! Not kept, so searched every time:
//! - a `cases … then t` and `cases x, y`: how `t` elaborates depends on the
//!   very rules the retries change;
//! - one inside another `cases`' `t`, whose cases are part of that search;
//! - a question that mentions an unknown not solved, which may be solved
//!   the next time, or a definition made since the declaration's check
//!   began: a retry makes its helpers afresh, under the same numbers;
//! - a try that failed in fewer than [`WORTH_KEEPING`] steps;
//! - any from a check in which a `match` took fields, once the body is checked
//!   without that ([`crate::cases_followed`]): a split takes them too;
//! - one that used up what an attempt at the body has for tries of its kind
//!   (`KnownArms::whole_left`): the next attempt has them afresh, and it may
//!   get further.

use std::rc::Rc;

use stitchwort_core::value::{quote_folded_at_most, same_term};
use stitchwort_core::{Term, Value};
use stitchwort_syntax::{Diagnostic, Span};

use crate::auto::Marks;
use crate::cases::{Wants, Way};
use crate::check::{Ctx, Result};

/// The evaluation steps a failed try took for it to be kept: about 30 ms,
/// well above what reading the question back costs.
pub(crate) const WORTH_KEEPING: u64 = 1_000_000;

/// The most nodes a question kept has, all its terms together.
pub(crate) const QUESTION_NODES: u64 = 200_000;

/// The failed tries of the declaration being checked
/// (`state::Decl::failed_cases`).
#[derive(Default)]
pub(crate) struct FailedCases {
    tries: Vec<FailedTry>,
    /// How many definitions there were when the declaration's check began.
    pub(crate) defs: usize,
}

/// A try of one `cases` as written.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Asked {
    pub(crate) span: Span,
    /// Which of the tries `cases` makes.
    pub(crate) way: Way,
}

struct FailedTry {
    asked: Asked,
    unfold_path: (bool, bool),
    as_written: bool,
    question: Question,
    found: Found,
}

/// What a failed try gave.
#[derive(Clone)]
pub(crate) struct Found {
    pub(crate) error: Diagnostic,
    /// What its messages marked the declaration with.
    pub(crate) marks: Marks,
    pub(crate) out_of_cases: bool,
    pub(crate) split_or: bool,
    /// The other tries worth making.
    pub(crate) wants: Wants,
    /// The steps it took of those the attempt at the body has for such tries
    /// ([`crate::known_arms::KnownArms::whole_left`]).
    pub(crate) whole: u64,
}

/// What a `cases` is asked: the goal, and each variable's type and value.
pub(crate) struct Question {
    /// Shared by the arms of `match`es that left the goal alone
    /// ([`Question::share_goal`]).
    goal: Rc<Term>,
    /// How many nodes all its terms have, and the goal alone.
    nodes: u64,
    goal_nodes: u64,
    variables: Vec<Variable>,
}

struct Variable {
    /// Its name, if it can be referred to: `cases` reads only the facts
    /// that can.
    name: Option<String>,
    ty: Term,
    standing: Standing,
}

/// What a variable stands for.
enum Standing {
    /// Itself.
    Itself,
    /// A proof, whichever one: a goal or a type that computes with it has
    /// it computed already.
    Proof,
    Value(Term),
}

impl Question {
    pub(crate) fn nodes(&self) -> u64 {
        self.nodes
    }

    /// How many nodes the goal alone has.
    pub(crate) fn goal_nodes(&self) -> u64 {
        self.goal_nodes
    }

    /// Where the goal is kept.
    pub(crate) fn goal(&self) -> *const Term {
        Rc::as_ptr(&self.goal)
    }

    /// Takes `other`'s copy of the goal, if it is the same. Whether it did.
    pub(crate) fn share_goal(&mut self, other: &Question) -> bool {
        let same = self.same_goal(other);
        if same {
            self.goal = other.goal.clone();
        }
        same
    }

    pub(crate) fn same(&self, other: &Question) -> bool {
        self.same_variables(other) && self.same_goal(other)
    }

    pub(crate) fn same_goal(&self, other: &Question) -> bool {
        Rc::ptr_eq(&self.goal, &other.goal) || same_term(&self.goal, &other.goal)
    }

    pub(crate) fn same_variables(&self, other: &Question) -> bool {
        self.variables.len() == other.variables.len()
            && (self.variables.iter().zip(&other.variables)).all(|(a, b)| {
                a.name == b.name
                    && same_term(&a.ty, &b.ty)
                    && match (&a.standing, &b.standing) {
                        (Standing::Itself, Standing::Itself)
                        | (Standing::Proof, Standing::Proof) => true,
                        (Standing::Value(a), Standing::Value(b)) => same_term(a, b),
                        _ => false,
                    }
            })
    }
}

impl FailedCases {
    pub(crate) fn is_empty(&self) -> bool {
        self.tries.is_empty() && self.defs == 0
    }

    /// A declaration's check begins, with `defs` definitions made before.
    pub(crate) fn begin(&mut self, defs: usize) {
        self.tries.clear();
        self.defs = defs;
    }

    /// The next check of the body isn't to go by these tries.
    pub(crate) fn forget_tries(&mut self) {
        self.tries.clear();
    }
}

/// What the try `asked` of the goal gave when it was made before, with
/// everything it reads as it is now; `None` if it wasn't, or didn't fail.
pub(crate) fn known(cx: &Ctx, asked: Asked, goal: &Value) -> Option<Found> {
    let here = |t: &FailedTry| {
        t.asked == asked
            && t.unfold_path == crate::unfold_path::searches()
            && t.as_written == cx.parts_as_written
            && t.question.variables.len() == cx.level()
    };
    if !cx.e.decl.failed_cases.borrow().tries.iter().any(here) {
        return None;
    }
    let question = question(cx, goal)?;
    let kept = cx.e.decl.failed_cases.borrow();
    let found = (kept.tries.iter()).find(|t| here(t) && t.question.same(&question));
    found.map(|t| t.found.clone())
}

/// Keeps what the try `asked` of the goal gave, where that can be told from
/// another question. The context is as the try found it, and `lines` how many
/// lines the declaration had then ([`crate::case_path::CaseLines`]).
pub(crate) fn keep(cx: &Ctx, asked: Asked, goal: &Value, found: Found, lines: usize) {
    if let Some(question) = question(cx, goal) {
        let defs = cx.e.decl.failed_cases.borrow().defs;
        (cx.e.decl.case_lines.borrow_mut()).keep(lines, defs);
        cx.e.decl.failed_cases.borrow_mut().tries.push(FailedTry {
            asked,
            unfold_path: crate::unfold_path::searches(),
            as_written: cx.parts_as_written,
            question,
            found,
        });
    }
}

/// Whether `term` says the same the next time: it mentions no unknown, and
/// no definition numbered `defs` or up; and how many nodes were looked at.
pub(crate) fn lasts(term: &Term, defs: usize) -> (bool, u64) {
    let mut nodes = 0;
    let lasts = term.subterms().all(|(t, _)| {
        nodes += 1;
        !matches!(t, Term::Meta(_)) && !matches!(t, Term::Def(id) if id.0 >= defs)
    });
    (lasts, nodes)
}

/// The goal and the context read back; `None` where they mention what may
/// be something else the next time (the module's list), or are too large or
/// too costly to read ([`aside`]).
pub(crate) fn question(cx: &Ctx, goal: &Value) -> Option<Question> {
    question_of(cx, goal, QUESTION_NODES)
}

/// [`question`], of at most `most` nodes.
pub(crate) fn question_of(cx: &Ctx, goal: &Value, most: u64) -> Option<Question> {
    let g = cx.g();
    aside(cx, || {
        let mut left = most;
        let mut read_so_far = 0;
        let defs = cx.e.decl.failed_cases.borrow().defs;
        let mut read = |value: &Value| -> Result<Option<Term>> {
            let Some(term) = quote_folded_at_most(&g, cx.level(), value, left)? else {
                return Ok(None);
            };
            let (lasts, nodes) = lasts(&term, defs);
            left = left.saturating_sub(nodes);
            read_so_far += nodes;
            Ok(lasts.then_some(term))
        };
        let Some(goal) = read(goal)? else {
            return Ok(None);
        };
        let goal_nodes = lasts(&goal, defs).1;
        let mut variables = Vec::with_capacity(cx.level());
        for l in 0..cx.level() {
            let Some(ty) = read(&cx.types[l])? else {
                return Ok(None);
            };
            let standing = if crate::matching::is_var(&cx.env[l], l) {
                Standing::Itself
            } else if crate::patlet::proposition(cx, &cx.types[l])? {
                Standing::Proof
            } else {
                match read(&cx.env[l])? {
                    Some(value) => Standing::Value(value),
                    None => return Ok(None),
                }
            };
            variables.push(Variable {
                name: cx.name_of_level(l).map(|n| n.to_string()),
                ty,
                standing,
            });
        }
        Ok(Some(Question {
            goal: Rc::new(goal),
            nodes: read_so_far,
            goal_nodes,
            variables,
        }))
    })
}

/// [`aside`] with at most `steps` steps.
pub(crate) fn aside_within<T>(
    cx: &Ctx,
    steps: u64,
    read: impl FnOnce() -> Result<Option<T>>,
) -> Option<T> {
    let budget = &cx.g().machine.budget;
    let mut steps = steps;
    crate::known_arms::uncounted_note(cx.e, || {
        aside(cx, || Ok(budget.limited(&mut steps, read)?.flatten()))
    })
}

/// `read`, on the side: running out of anything in it is only a question not
/// kept, and its steps don't count towards the declaration's limit.
pub(crate) fn aside<T>(cx: &Ctx, read: impl FnOnce() -> Result<Option<T>>) -> Option<T> {
    let g = cx.g();
    let budget = &g.machine.budget;
    match budget.aside(budget.limits(), || crate::check::within_read_work(&g, read)) {
        Ok(read) => read.flatten(),
        Err(_) => {
            crate::undo::recovered(cx);
            None
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Elaborator;
    use crate::cases_followed::Ways;

    /// A split of a `cases` can take fields too, so a try that failed in a
    /// check where a `match` took some says nothing of the check without them.
    /// One from a check started over for an early look alone is still known
    /// (SW-8915).
    #[test]
    fn a_failed_try_is_forgotten_with_the_fields_a_check_took() {
        let known_after = |note: fn(&Elaborator)| {
            let mut e = Elaborator::test_elaborator();
            let mut sources = stitchwort_syntax::SourceMap::new();
            let span = Span::point(sources.add("test", ""), 0);
            let asked = Asked {
                span,
                way: Way::usual(),
            };
            let goal = Value::Sort(stitchwort_core::Sort::Type(0));
            let error = Diagnostic::error("E-TYPE-MISMATCH", "");
            let start = e.kernel.mark();
            let before = e.before_body(Ways::all_if(true));
            let found = Found {
                error: error.clone(),
                marks: Marks::default(),
                out_of_cases: false,
                split_or: false,
                wants: Wants::default(),
                whole: 0,
            };
            keep(&Ctx::new(&e, span), asked, &goal, found, 0);
            assert!(known(&Ctx::new(&e, span), asked, &goal).is_some());
            note(&e);
            assert!(e.starts_over(&error, &before, start));
            known(&Ctx::new(&e, span), asked, &goal).is_some()
        };
        assert!(!known_after(|e| e.decl.cases_followed.note_fields()));
        assert!(known_after(|e| e.decl.cases_followed.note_look()));
    }
}
