//! A limit on how long a program's proofs may take, all together, for a host
//! that wants a program's declarations soon rather than its verdict:
//! `stitchwort search` in a project with a slow theorem (SW-8748).
//!
//! Only proofs are timed, not definitions or statements, which what comes
//! after needs, and not a proof replayed from the check cache. A theorem
//! whose proof runs out of time fails, as at any other limit: what uses it
//! goes by its statement, nothing of it or its namespace is written to the
//! check cache, and its error has the kind [`Limit::Deadline`]. Once the time
//! is used up, a proof still gets the few steps the budget takes before it
//! looks at the clock, so the small ones are checked all the same.

use std::time::Duration;

use stitchwort_core::budget::{Instant, ResourceError};
use stitchwort_syntax::ast::Decl;
use stitchwort_syntax::{Diagnostic, Kind, Limit, Severity};

use crate::Elaborator;

/// One proof gets at most one part in this many of the time that is left, so
/// that a slow one doesn't take it all from those after it: what they give is
/// kept in the check cache, and the next run gets further.
const SHARE: u32 = 3;

/// See [`Elaborator::set_proof_time`].
#[derive(Clone, Debug)]
pub(crate) struct ProofTime {
    left: Duration,
    /// When the proof being checked began.
    began: Option<Instant>,
    /// The full names of the theorems that ran out of it.
    ran_out: Vec<String>,
}

impl Elaborator {
    /// Gives the proofs of the program loaded from now on `time` altogether.
    pub fn set_proof_time(&mut self, time: Duration) {
        self.options.proof_time = Some(ProofTime {
            left: time,
            began: None,
            ran_out: Vec::new(),
        });
    }

    /// The full names of the theorems whose proofs weren't checked to the end
    /// for lack of time ([`Self::set_proof_time`]).
    pub fn proofs_out_of_time(&self) -> &[String] {
        (self.options.proof_time.as_ref()).map_or(&[], |time| &time.ran_out)
    }

    /// Starts the clock for the proofs of `members`, if they are theorems of
    /// the program and proofs are timed. [`Self::end_proof_time`] stops it.
    pub(crate) fn begin_proof_time(&mut self, members: &[(usize, &Decl, &[Decl])]) {
        if self.unit.loading_prelude || !self.library_stack_is_empty() {
            return;
        }
        let theorems = (members.iter())
            .all(|(_, signature, _)| matches!(signature, Decl::Signature { theorem: true, .. }));
        let Some(time) = self.options.proof_time.as_mut().filter(|_| theorems) else {
            return;
        };
        let now = Instant::now();
        time.began = Some(now);
        let budget = &self.kernel.machine.budget;
        budget.take_timed_out();
        budget.set_deadline(Some(now + time.left / SHARE));
    }

    /// Stops the clock, if it runs for `members`. If it stopped their proofs,
    /// that is their one error in `found`.
    pub(crate) fn end_proof_time(
        &mut self,
        members: &[(usize, &Decl, &[Decl])],
        found: &mut Vec<(usize, Diagnostic)>,
    ) {
        let Some(time) = &mut self.options.proof_time else {
            return;
        };
        let Some(began) = time.began.take() else {
            return;
        };
        time.left = time.left.saturating_sub(began.elapsed());
        let budget = &self.kernel.machine.budget;
        budget.set_deadline(None);
        let failed = (found.iter()).any(|(_, d)| d.severity == Severity::Error);
        if !budget.take_timed_out() || !failed {
            return;
        }
        found.clear();
        for (item, signature, _) in members {
            let Decl::Signature { name, .. } = signature else {
                continue;
            };
            time.ran_out.push(match &self.unit.module.namespace {
                Some(namespace) => format!("{namespace}.{}", name.text),
                None => name.text.clone(),
            });
            let error = Diagnostic::from(ResourceError::Deadline)
                .with_kind(Kind::Resource(Limit::Deadline))
                .with_label(name.span, "its proof was stopped");
            found.push((*item, error));
        }
    }
}
