//! A recursive group whose cycle may be only a guess at what a dot call
//! means.
//!
//! The dependency analysis (`module.rs`) runs before any type is known, so
//! it links `tree.size` to every `size` the receiver might have. `Tree.size`
//! and `Box.size` may then look like one cycle, and be refused for what only
//! a cycle may not have: partial and total members, partial members with
//! different type parameters or rows (`partial.rs`), or a signature that
//! mentions another member. Here such a group is checked in parts:
//!
//! - the links that are no guess split the group into parts (its strongly
//!   connected components by them);
//! - each part is checked on its own, from its signatures on, as the group it
//!   would be if the others were declared elsewhere: after those it surely
//!   uses, and first those that no guess links to one still waiting;
//! - a part that asks for a definition of another part that isn't checked yet
//!   ([`Elaborator::unchecked`]) really uses it: that link is no guess from
//!   then on, and what the attempt did is undone. So parts that really call
//!   each other through a dot call become one, which is refused as any other
//!   group is;
//! - a part that fails while a guess links it to one still waiting is tried
//!   again when that one is finished, since it may have needed it.
//!
//! Every round finishes a part, finds a link, or is the last.
//!
//! A group that needn't be split is checked whole, and its parts are only
//! tried if it is refused: so whether a guess joins two definitions changes
//! nothing about those that check together.
//!
//! Data types and definitions are never checked together, so a group with
//! both is checked in parts at once ([`Elaborator::mixed_group`]): the types
//! that surely use each other are one part, checked as a group of types. A
//! part that has both, by links that are no guess or that the check of a
//! part found, is refused.
//!
//! Untrusted: the kernel admits a definition only when all it refers to is
//! finished or in its own group (`admissible`), and decides termination from
//! the submitted bodies.

use std::cell::{Cell, RefCell};

use stitchwort_syntax::ast::Decl;
use stitchwort_syntax::{Diagnostic, Kind, Severity};

use crate::module::{Item, Kind as ItemKind};
use crate::{Elaborator, undo};

/// How the check of a component as one group went, and of its parts, in the
/// module's state.
#[derive(Clone, Default)]
pub struct Parts {
    /// The component is being checked in parts.
    pub(crate) checking: bool,
    /// The component's items that were asked for before they were checked.
    pub(crate) asked: RefCell<Vec<usize>>,
    /// Why the group as a whole may have failed.
    pub(crate) whole: Cell<Whole>,
}

/// What a group checked as a whole is, which says whether its parts may do
/// better.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(crate) enum Whole {
    /// Its members are total: the kernel finds the cycles they really make.
    #[default]
    Total,
    /// Its members are partial, so each may use the others only as a
    /// recursive call may be used.
    Partial,
    /// It was refused for what its members are together, not for one's body.
    Refused,
}

impl Elaborator {
    /// Checks the recursive component `component`, all definitions: whole,
    /// or in the parts it really has ([the module](self)). The diagnostics,
    /// each with the item it's about.
    pub(crate) fn recursive_group(
        &mut self,
        items: &[Item],
        component: &[usize],
    ) -> Vec<(usize, Diagnostic)> {
        let members: Vec<(usize, &Decl, &[Decl])> = (component.iter())
            .map(|&i| (i, items[i].decl, items[i].equations))
            .collect();
        let refused = self.signature_uses(items, component);
        let (sure, guessed) = self.links_within(component);
        if crate::module::tarjan(&sure).len() == 1 {
            if !refused.is_empty() {
                return refused;
            }
            // The time functions they name (`f.time`), made on demand.
            self.ensure_named_times(&members);
            return self.group(&members, true);
        }
        self.ensure_named_times(&members);
        let start = self.mark_within();
        let mut bodies_only = None;
        if refused.is_empty() {
            self.unit.module.parts.whole.set(Whole::Total);
            let found = self.group(&members, true);
            let whole = self.unit.module.parts.whole.get();
            if whole == Whole::Total || !has_errors(&found) || ends_the_check(&found) {
                self.release_within(start);
                return found;
            }
            self.rewind_within(&start);
            bodies_only = (whole == Whole::Partial).then_some(found);
        }
        self.release_within(start);
        self.unit.module.parts.checking = true;
        let found = self.checked_in_parts(items, &members, sure, guessed);
        self.unit.module.parts.checking = false;
        self.unit.module.parts.asked.take();
        // Errors in the bodies: the whole group's are those of every member.
        match bodies_only {
            Some(whole) if has_errors(&found) && !ends_the_check(&found) => whole,
            _ => found,
        }
    }

    /// Checks the component `component`, which has data types and definitions
    /// in it, in the parts it really has ([the module](self)). The
    /// diagnostics, each with the item it's about.
    pub(crate) fn mixed_group(
        &mut self,
        items: &[Item],
        component: &[usize],
    ) -> Vec<(usize, Diagnostic)> {
        let info = &self.unit.module;
        let splits = (component.iter()).all(|i| {
            let item = &info.items[*i];
            matches!(item.kind, ItemKind::Data | ItemKind::Def)
                && !item.synonym
                && !info.marked.contains_key(i)
                && !matches!(items[*i].decl, Decl::Rules { .. })
        });
        if !splits {
            return vec![(component[0], self.mixed_cycle(component, false))];
        }
        let members: Vec<(usize, &Decl, &[Decl])> = (component.iter())
            .map(|&i| (i, items[i].decl, items[i].equations))
            .collect();
        let (sure, guessed) = self.links_within(component);
        self.ensure_named_times(&members);
        self.unit.module.parts.checking = true;
        let found = self.checked_in_parts(items, &members, sure, guessed);
        self.unit.module.parts.checking = false;
        self.unit.module.parts.asked.take();
        found
    }

    /// Checks `members` in parts, given the links between them, by place in
    /// `members`: those they surely have, and those that are guesses.
    fn checked_in_parts(
        &mut self,
        items: &[Item],
        members: &[(usize, &Decl, &[Decl])],
        mut sure: Vec<Vec<usize>>,
        guessed: Vec<Vec<usize>>,
    ) -> Vec<(usize, Diagnostic)> {
        let mut done = vec![false; members.len()];
        let mut out = Vec::new();
        while !done.iter().all(|d| *d) {
            let mut parts = crate::module::tarjan(&sure);
            parts.retain(|part| !done[part[0]]);
            let waits = |part: &[usize], links: &[Vec<usize>], done: &[bool]| {
                (part.iter().flat_map(|&i| &links[i])).any(|j| !done[*j] && !part.contains(j))
            };
            for part in &mut parts {
                part.sort_unstable();
            }
            parts.sort_by_key(|part| waits(part, &guessed, &done));
            let mut moved = false;
            let mut failed = Vec::new();
            for part in &parts {
                if waits(part, &sure, &done) {
                    continue;
                }
                let own: Vec<_> = part.iter().map(|&i| members[i]).collect();
                let own_items: Vec<usize> = own.iter().map(|m| m.0).collect();
                let types = (own_items.iter())
                    .filter(|i| self.unit.module.items[**i].kind == ItemKind::Data)
                    .count();
                let refused = match types {
                    0 => self.signature_uses(items, &own_items),
                    1 if part.len() == 1 => Vec::new(),
                    _ if types == part.len() => self.header_uses(&own_items),
                    _ => vec![(own_items[0], self.mixed_cycle(&own_items, true))],
                };
                if !refused.is_empty() {
                    out.extend(refused);
                    return out;
                }
                let recursive = part.len() > 1
                    || [&sure, &guessed]
                        .iter()
                        .any(|links| links[part[0]].contains(&part[0]));
                let start = self.mark_within();
                self.unit.module.parts.asked.take();
                let found = match types {
                    0 => self.group(&own, recursive),
                    _ => self.types_part(&own),
                };
                let asked: Vec<usize> = (self.unit.module.parts.asked.take().iter())
                    .filter_map(|item| members.iter().position(|m| m.0 == *item))
                    .filter(|place| !part.contains(place))
                    .collect();
                let errors = has_errors(&found);
                if asked.is_empty() && !errors {
                    self.release_within(start);
                    out.extend(found);
                    part.iter().for_each(|&i| done[i] = true);
                    moved = true;
                    continue;
                }
                // Waiting for another part can't mend it.
                if ends_the_check(&found) || (asked.is_empty() && !waits(part, &guessed, &done)) {
                    self.release_within(start);
                    out.extend(found);
                    return out;
                }
                self.rewind_within(&start);
                self.release_within(start);
                if asked.is_empty() {
                    failed.extend(found);
                } else {
                    // From any one member: the part is finished together.
                    sure[part[0]].extend(asked);
                    moved = true;
                }
            }
            if !moved {
                out.extend(failed);
                return out;
            }
        }
        out
    }

    /// Checks the data types `own`, a part, as the group they are.
    fn types_part(&mut self, own: &[(usize, &Decl, &[Decl])]) -> Vec<(usize, Diagnostic)> {
        let types: Vec<(Option<usize>, &Decl)> = own.iter().map(|m| (Some(m.0), m.1)).collect();
        let first = own[0].0;
        let found = self.data_group(&types);
        let mut out: Vec<(usize, Diagnostic)> = (self.unit.warnings.drain(..))
            .chain(self.attempt.lambda_warnings.take())
            .map(|w| (first, w))
            .collect();
        out.extend((found.into_iter()).map(|(i, d)| (i.unwrap_or(first), d)));
        out
    }

    /// For each item of `component`, the others (and itself) it refers to, by
    /// place in `component`: those it surely does, and those that a dot call
    /// or another guess may mean.
    fn links_within(&self, component: &[usize]) -> (Vec<Vec<usize>>, Vec<Vec<usize>>) {
        let links = |guess: bool| {
            (component.iter())
                .map(|item| {
                    let mut to: Vec<usize> = (self.unit.module.items[*item].deps.iter())
                        .filter(|d| d.speculative.is_some() == guess)
                        .filter_map(|d| component.iter().position(|i| *i == d.item))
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

fn has_errors(found: &[(usize, Diagnostic)]) -> bool {
    found.iter().any(|(_, d)| d.severity == Severity::Error)
}

/// Whether nothing more is to be tried after `found`: the budget is spent, or
/// the only errors stand for open goals, which every attempt has.
fn ends_the_check(found: &[(usize, Diagnostic)]) -> bool {
    let mut errors = (found.iter())
        .map(|(_, d)| d)
        .filter(|d| d.severity == Severity::Error)
        .peekable();
    let some = errors.peek().is_some();
    let (mut spent, mut unfinished) = (false, some);
    for d in errors {
        spent |= undo::fatal(d);
        unfinished &= d.kind == Kind::OpenGoal;
    }
    spent || unfinished
}
