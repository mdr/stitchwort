//! What a failed `check --only` says of each theorem it was asked about
//! (SW-8604): the errors it lists may all be elsewhere, a syntax error in the
//! same file above all.

use stitchwort_core::DefId;
use stitchwort_core::globals::State;

use crate::driver::Session;
use crate::reliance::describe_goals;

/// What a check that found errors says of a theorem.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Accepted,
    /// Accepted assuming what others state that have an error or an open
    /// goal; the text lists them.
    Assuming(String),
    /// It has an open goal of its own, or several.
    Open,
    /// It has an error of its own, which the report shows.
    Failed,
    /// It has an error the report leaves out, since its namespace uses one
    /// with a syntax error.
    Hidden,
    /// It waits for what has an error, as this says
    /// ([`crate::reliance::WaitingForError::in_words`]).
    Waiting(String),
    NotChecked,
}

impl Verdict {
    /// The line for `theorem`.
    pub fn line(&self, theorem: &str) -> String {
        match self {
            Verdict::Accepted => {
                format!("`{theorem}` is accepted: what is reported above isn't in it")
            }
            Verdict::Assuming(what) => format!("`{theorem}` is accepted, assuming {what}"),
            Verdict::Open => format!("`{theorem}` has an open goal"),
            Verdict::Failed => format!("`{theorem}` has an error, shown above"),
            Verdict::Hidden => format!(
                "`{theorem}` wasn't accepted, but its error may only come from the syntax error \
                 above, so it isn't shown"
            ),
            Verdict::Waiting(why) => {
                format!("`{theorem}` wasn't checked: it {why}, which has an error")
            }
            Verdict::NotChecked => {
                format!("`{theorem}` wasn't checked, because of what is reported above")
            }
        }
    }
}

impl Session {
    /// The verdict on each of `theorems`, as `check --only` names them, after
    /// a load that found errors.
    pub fn only_verdicts(&self, theorems: &[String]) -> Vec<(String, Verdict)> {
        let errors = self.errors();
        (theorems.iter())
            .map(|full| {
                // What a file without a `namespace` line declares is in `Main`.
                let in_main = format!("Main.{full}");
                let named = |name: &str| name == full || name == in_main;
                let verdict = if errors.has.iter().any(|e| named(&e.declaration)) {
                    Verdict::Failed
                } else if (self.elab.failed_decls().iter())
                    .any(|f| f.hidden && f.own && named(&f.full_name()))
                {
                    Verdict::Hidden
                } else if let Some(w) = errors.waiting.iter().find(|w| named(&w.name)) {
                    Verdict::Waiting(w.in_words())
                } else {
                    self.verdict_on_checked(&named)
                };
                (full.clone(), verdict)
            })
            .collect()
    }

    /// The verdict on the theorem `named` keeps, which has no error and waits
    /// for none.
    fn verdict_on_checked(&self, named: &dyn Fn(&str) -> bool) -> Verdict {
        let g = &self.elab.ev();
        let found = g.env.defs().iter().position(|def| {
            def.theorem()
                && def.assumption().is_none()
                && def.state() == State::Final
                && named(def.path())
        });
        let Some(id) = found.map(DefId) else {
            return Verdict::NotChecked;
        };
        let gaps: Vec<_> = (self.elab.goals_relied_on(id).into_iter())
            .map(|goal| self.goal_place(goal))
            .collect();
        if gaps.is_empty() {
            Verdict::Accepted
        } else if gaps.iter().any(|gap| named(&gap.declaration)) {
            Verdict::Open
        } else {
            Verdict::Assuming(describe_goals(&gaps, true))
        }
    }
}
