//! Why a theorem can't be given whole to a lemma in its own proof (SW-4059).
//!
//! ```text
//! theorem same ∀ (n: Nat): P n := match n with
//!   | Zero => …
//!   | Succ k => lemma (x => same x) k
//! ```
//!
//! The termination check refuses it, and must: a lemma that takes `∀ (x:
//! Nat) => P x` may use it at any number, `Succ k` included, and then
//! `same (Succ k)` rests on itself. `lemma f k := f (Succ k)` is such a
//! lemma, and with it `same` would prove any `P`. What a lemma does with the
//! function isn't in its type, so none can be let through. The kernel's
//! error says that `x` isn't seen to be smaller; [`explain`] adds what to
//! write instead: the fact at one smaller value, or a function that also
//! takes a proof that its argument is smaller, with a `decreasing` measure
//! (`examples/accept/theorem-given-to-lemma.sw`).

use stitchwort_core::term::{DefId, Icit, Term};
use stitchwort_core::{Ev, Name};
use stitchwort_syntax::{Diagnostic, Kind, Span};

/// Adds to a termination error the note above, where a call it points at is
/// a theorem of the group (`members`, with their bodies) given whole to a
/// lemma.
pub fn explain(g: &Ev, members: &[(DefId, Term)], mut diagnostic: Diagnostic) -> Diagnostic {
    if !matches!(diagnostic.kind, Kind::NoDescent | Kind::PartialRecursion)
        || !members.iter().any(|(id, _)| g.def(*id).theorem())
    {
        return diagnostic;
    }
    let mut search = Search {
        g,
        members,
        at: diagnostic.labels.iter().map(|l| l.span).collect(),
        span: None,
        binders: Vec::new(),
        found: None,
    };
    for (_, body) in members {
        search.walk(body);
    }
    let Some(Passed {
        lemma,
        theorem,
        variable,
    }) = search.found
    else {
        return diagnostic;
    };
    let shown = |id: DefId| crate::scope::display(g.def(id).name()).to_string();
    let explicit = (crate::decreasing::split_pis(g.def(theorem).ty(), None)
        .0
        .iter())
    .filter(|b| b.icit == Icit::Explicit)
    .count();
    let (lemma, theorem) = (shown(lemma), shown(theorem));
    let at = match explicit {
        1 => format!("`{theorem} k`, for a `k` that a pattern binds"),
        _ => format!("`{theorem}` given a part of a pattern"),
    };
    let x = match &*variable {
        x if x.starts_with(['_', '%']) || x.is_empty() => "x",
        x => x,
    };
    // Writing the call out in full, the note on a call without all its
    // arguments, would only lead to the refusal of the full one.
    if diagnostic.kind == Kind::PartialRecursion {
        diagnostic.notes.clear();
    }
    diagnostic.notes.insert(
        0,
        format!(
            "`{lemma}` is given `{theorem}` for every `{x}`, and may use it at the very value \
             being proved, so the proof could rest on itself. Give it only what it needs: the \
             fact at one smaller value ({at}); or, with a `decreasing` measure on `{theorem}`, \
             the fact for smaller values only (`{x} small => …`, `{lemma}` taking a function \
             whose second argument is a proof that `{x}` is smaller)"
        ),
    );
    diagnostic
}

/// A theorem given whole to a lemma, as a function of `variable`.
struct Passed {
    lemma: DefId,
    theorem: DefId,
    variable: Name,
}

struct Search<'a> {
    g: &'a Ev<'a>,
    members: &'a [(DefId, Term)],
    /// The calls the error points at.
    at: Vec<Span>,
    /// The innermost location around the term being walked: where the
    /// kernel reports its call.
    span: Option<Span>,
    /// The variables in scope: for one that a lambda given to a definition
    /// binds, that definition and its name.
    binders: Vec<Option<(DefId, Name)>>,
    found: Option<Passed>,
}

impl Search<'_> {
    fn member(&self, t: &Term) -> Option<DefId> {
        match t.strip_loc() {
            Term::Def(id) if self.members.iter().any(|(m, _)| m == id) => Some(*id),
            _ => None,
        }
    }

    fn pointed_at(&self, theorem: DefId) -> bool {
        self.span.is_some_and(|s| self.at.contains(&s)) && self.g.def(theorem).theorem()
    }

    fn walk(&mut self, t: &Term) {
        if self.found.is_some() || self.g.machine.budget.nesting("elaborator").is_err() {
            return;
        }
        match t {
            Term::Loc(span, inner) => {
                let outer = self.span.replace(*span);
                self.walk(inner);
                self.span = outer;
            }
            Term::App(..) => {
                let (head, args) = t.spine_icit();
                let member = self.member(head);
                if let Some(theorem) = member
                    && self.pointed_at(theorem)
                {
                    let given = (args.iter()).find_map(|(a, _)| match a.strip_loc() {
                        Term::Var(i) => (self.binders.len().checked_sub(i + 1))
                            .and_then(|l| self.binders[l].clone()),
                        _ => None,
                    });
                    if let Some((lemma, variable)) = given {
                        self.found = Some(Passed {
                            lemma,
                            theorem,
                            variable,
                        });
                        return;
                    }
                }
                let lemma = match head.strip_loc() {
                    Term::Def(id) if member.is_none() => Some(*id),
                    _ => None,
                };
                if lemma.is_none() && member.is_none() {
                    self.walk(head);
                }
                for (a, _) in args {
                    self.argument(a, lemma);
                }
            }
            _ => t.for_each_child(|c, under| {
                let n = self.binders.len();
                self.binders.extend(std::iter::repeat_n(None, under));
                self.walk(c);
                self.binders.truncate(n);
            }),
        }
    }

    /// An argument of `lemma`, if it is one's: the variables of a lambda
    /// there are the lemma's to give, and a theorem there with no arguments
    /// is given whole.
    fn argument(&mut self, a: &Term, lemma: Option<DefId>) {
        let Some(lemma) = lemma else {
            return self.walk(a);
        };
        let outer = self.span;
        let scope = self.binders.len();
        let mut a = a;
        loop {
            match a {
                Term::Loc(span, inner) => {
                    self.span = Some(*span);
                    a = inner;
                }
                Term::Lam(x, _, body, _) => {
                    self.binders.push(Some((lemma, x.clone())));
                    a = body;
                }
                _ => break,
            }
        }
        match self.member(a) {
            Some(theorem) if self.pointed_at(theorem) => {
                self.found = Some(Passed {
                    lemma,
                    theorem,
                    variable: "x".into(),
                });
            }
            _ => self.walk(a),
        }
        self.binders.truncate(scope);
        self.span = outer;
    }
}
