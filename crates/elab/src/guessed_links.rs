//! A recursive group that mixes partial and total definitions, where the
//! cycle may be only a guess at what a dot call means.
//!
//! The dependency analysis (`module.rs`) runs before any type is known, so
//! it links `tree.size` to every `size` the receiver might have. A total
//! `Tree.size` and a partial `Box.size` may then look like one cycle, which
//! `partial.rs` refuses. Here such a group is checked in parts:
//!
//! - the links that are no guess split the group into parts (its strongly
//!   connected components by them);
//! - each part is checked on its own, as the group it would be if the others
//!   were declared elsewhere, after those it surely uses, and first those that
//!   no guess links to one still waiting;
//! - a part whose checked bodies refer to a definition of another part that
//!   isn't finished really uses it: that link is no guess from then on, and
//!   what the attempt declared is forgotten. So parts that really call each
//!   other through a dot call become one, and if that one mixes partial and
//!   total definitions it is refused, as any other;
//! - a part that fails while a guess links it to one still waiting is tried
//!   again when that one is finished, since it may have needed it.
//!
//! Every round finishes a part, finds a link, or is the last.
//!
//! Untrusted: the kernel admits a definition only when all it refers to is
//! finished or in its own group (`admissible`), and decides termination from
//! the submitted bodies. A real call missed here is so a reference to a
//! pending definition, which it refuses.

use stitchwort_core::globals::State;
use stitchwort_core::{DefId, Term};
use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::ast::Decl;

use crate::{BodiesStart, Elaborator, undo};

/// A member of a group: its module item, its signature and its equations.
type Member<'a> = (usize, &'a Decl, &'a [Decl]);

/// What a part of a group is checked beside.
pub(crate) struct Apart {
    /// The unfinished definitions of the other parts.
    others: Vec<DefId>,
    /// Those of them that the part's checked bodies refer to.
    uses: Vec<DefId>,
    /// The part can't be checked on its own.
    gave_up: bool,
}

impl Apart {
    /// Whether `bodies`, checked but not yet given to the kernel, refer to a
    /// definition of another part that isn't finished; it is noted.
    pub(crate) fn meets<'t>(&mut self, bodies: impl IntoIterator<Item = &'t Term>) -> bool {
        for (t, _) in bodies.into_iter().flat_map(Term::subterms) {
            if let Term::Def(id) = t
                && self.others.contains(id)
                && !self.uses.contains(id)
            {
                self.uses.push(*id);
            }
        }
        !self.uses.is_empty()
    }

    pub(crate) fn give_up(&mut self) {
        self.gave_up = true;
    }
}

impl Elaborator {
    /// Checks the recursive group `members`, declared as `ids` (pending), of
    /// which those in `partial` are partial and the others total, in the
    /// parts it really has ([the module](self)). The diagnostics, each with
    /// the item it's about.
    pub(crate) fn mixed_group(
        &mut self,
        members: &[Member],
        ids: &[DefId],
        partial: &[bool],
    ) -> Vec<(usize, Diagnostic)> {
        let (mut sure, guessed) = self.links_within(members);
        let mut done = vec![false; members.len()];
        let mut out = Vec::new();
        loop {
            let mut parts = crate::module::tarjan(&sure);
            for part in &mut parts {
                part.sort_unstable();
            }
            let mixes = |part: &&Vec<usize>| part.iter().any(|&i| partial[i] != partial[part[0]]);
            if let Some(part) = parts.iter().find(mixes) {
                let (members, ids) = (pick(members, part), pick(ids, part));
                let d = self.mixed_partial(&members, &ids, &pick(partial, part), false);
                out.extend(Self::blame_group(&members, d));
                return out;
            }
            parts.retain(|part| !done[part[0]]);
            let waits = |part: &[usize], links: &[Vec<usize>], done: &[bool]| {
                (part.iter().flat_map(|&i| &links[i])).any(|j| !done[*j] && !part.contains(j))
            };
            parts.sort_by_key(|part| waits(part, &guessed, &done));
            let mut moved = false;
            let mut failed = Vec::new();
            for part in &parts {
                if waits(part, &sure, &done) {
                    continue;
                }
                let own = (pick(members, part), pick(ids, part));
                let recursive = part.len() > 1
                    || [&sure, &guessed]
                        .iter()
                        .any(|links| links[part[0]].contains(&part[0]));
                let mut apart = Apart {
                    others: (0..ids.len())
                        .filter(|i| !done[*i] && !part.contains(i))
                        .map(|i| ids[i])
                        .collect(),
                    uses: Vec::new(),
                    gave_up: false,
                };
                let start = self.kernel.mark();
                let warnings = self.unit.warnings.len();
                let found = match partial[part[0]] && recursive {
                    true => self.partial_group(&own.0, &own.1, Some(&mut apart)),
                    false => {
                        let start = BodiesStart {
                            deferred: false,
                            statement_rows: Vec::new(),
                            defaults: (start.clone(), warnings, 0),
                        };
                        self.bodies_and_equations(
                            &own.0,
                            &own.1,
                            start,
                            Vec::new(),
                            Some(&mut apart),
                        )
                    }
                };
                if apart.gave_up {
                    let d = self.mixed_partial(members, ids, partial, true);
                    out.extend(Self::blame_group(members, d));
                    return out;
                }
                let errors =
                    (found.iter()).any(|(_, d)| d.severity == stitchwort_syntax::Severity::Error);
                if apart.uses.is_empty() && !errors {
                    out.extend(found);
                    part.iter().for_each(|&i| done[i] = true);
                    moved = true;
                    continue;
                }
                // An error that waiting for another part can't mend: nothing is left
                // to wait for, the kernel refused the part, or the budget is spent.
                let refused =
                    (own.1.iter()).any(|id| self.kernel.def(*id).state() != State::Pending);
                let fatal = found.iter().any(|(_, d)| undo::fatal(d));
                if fatal || errors && (refused || !waits(part, &guessed, &done)) {
                    out.extend(found);
                    return out;
                }
                self.keep_nothing_since(start.clone());
                self.rewind_globals(&start);
                self.unit.warnings.truncate(warnings);
                self.attempt.lambda_warnings.take();
                self.attempt.branch_errors.take();
                for id in &apart.uses {
                    let to = ids.iter().position(|i| i == id).expect("one of the group");
                    // From any one member: the part is finished together.
                    sure[part[0]].push(to);
                    moved = true;
                }
                if apart.uses.is_empty() {
                    failed.extend(found);
                }
            }
            if done.iter().all(|d| *d) {
                return out;
            }
            if !moved {
                out.extend(failed);
                return out;
            }
        }
    }

    /// For each of `members`, the others (and itself) it refers to, by place
    /// in `members`: those it surely does, and those that a dot call or
    /// another guess may mean.
    fn links_within(&self, members: &[Member]) -> (Vec<Vec<usize>>, Vec<Vec<usize>>) {
        let links = |guess: bool| {
            (members.iter())
                .map(|(item, ..)| {
                    let mut to: Vec<usize> = (self.unit.module.items[*item].deps.iter())
                        .filter(|d| d.speculative.is_some() == guess)
                        .filter_map(|d| members.iter().position(|m| m.0 == d.item))
                        .collect();
                    to.sort_unstable();
                    to.dedup();
                    to
                })
                .collect()
        };
        (links(false), links(true))
    }
}

/// The elements of `from` at the places `part`.
fn pick<T: Copy>(from: &[T], part: &[usize]) -> Vec<T> {
    part.iter().map(|&i| from[i]).collect()
}
