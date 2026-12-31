//! `W-ARRAY-COPY`: a change of an array that will copy it (SW-5908,
//! docs/proposals/consume-once.md §4 B, D3950).
//!
//! The verdicts are the last-use analysis's (`consume.rs`), the same ones
//! `f.time` charges by, so a warning appears where a time function gains a
//! copy, `size + 1`, with two exceptions: a change nobody can judge from here
//! (a record's function, one given to an operation) is charged and not warned
//! of, and a change of an array inside a list is charged where it is made and
//! warned of at the call that shares the list
//! ([`Elaborator::copies_told`]). Nothing is refused: a copy never changes what
//! a program means, only what it costs.

use stitchwort_core::collections::HashSet;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::same_term;
use stitchwort_core::{DataId, DefId, ResourceError, Term};
use stitchwort_syntax::{Diagnostic, Span};

use crate::Elaborator;
use crate::consume::{Reason, Verdict};

pub(crate) const CODE: &str = "W-ARRAY-COPY";

impl Elaborator {
    /// The copy warnings of `id`'s body, one per change that copies, and
    /// of the `match`es lifted out of it: a change inside one is charged
    /// by `id`'s time function as much as one written in `id`.
    ///
    /// They decide nothing, so what they take is apart from the limits of the
    /// declaration just checked, which goes on as it was if they run out. A
    /// long chain of callees not analysed yet (loaded from the check cache)
    /// may be too deep to follow at once: then they are analysed first,
    /// callees before callers. A single body too deep to analyse has no
    /// warnings.
    pub(crate) fn array_copy_warnings(&self, id: DefId) -> Vec<Diagnostic> {
        let budget = &self.kernel.machine.budget;
        let (found, _) = budget.apart(|| self.copies_in(id));
        if let Ok(found) = found {
            return found;
        }
        let (found, _) = budget.apart(|| {
            self.consume_callees_first(id)?;
            self.copies_in(id)
        });
        found.unwrap_or_default()
    }

    /// [`Self::array_copy_warnings`], or that the budget ran out.
    fn copies_in(&self, id: DefId) -> Result<Vec<Diagnostic>, ResourceError> {
        let mut seen = HashSet::default();
        let mut out = Vec::new();
        for owner in self.with_lifted_matches(id) {
            if !self.mentions_arrays(owner) {
                continue;
            }
            // A call that is the whole body is keyed by the definition's place
            // (`Elaborator::analyse_body`): the warning is at the call.
            let at_call = |mut v: Verdict| {
                if v.site == self.kernel.def(v.owner).span() {
                    v.site = self.body_span(v.owner).unwrap_or(v.site);
                }
                v
            };
            for v in self.consume_verdicts_of(owner)?.into_iter().map(at_call) {
                // A record's function field: unknowable here, and a warning at it
                // would be the same whether its callers share or not.
                let unknowable = v.reason == Reason::FieldFunction;
                if v.reason.in_place() || unknowable || v.quiet || !seen.insert((v.site, v.callee))
                {
                    continue;
                }
                out.push(self.array_copy_warning(&v, false));
            }
            for v in self.copies_inside(owner)?.into_iter().map(at_call) {
                if seen.insert((v.site, v.callee)) {
                    out.push(self.array_copy_warning(&v, false));
                }
            }
            for v in self.copies_told(owner)?.into_iter().map(at_call) {
                if seen.insert((v.site, v.callee)) {
                    out.push(self.array_copy_warning(&v, true));
                }
            }
        }
        Ok(out)
    }

    /// Where `id`'s body is written, under its parameters.
    fn body_span(&self, id: DefId) -> Option<Span> {
        let def = self.kernel.def(id);
        let (mut t, mut left, mut at) = (&**def.computing_body()?, def.arity(), None);
        loop {
            t = match t {
                Term::Loc(span, x) => {
                    at = Some(*span);
                    x
                }
                Term::Ann(x, _) => x,
                Term::Lam(_, _, body, _) if left > 0 => {
                    left -= 1;
                    at = None;
                    body
                }
                _ => return at,
            };
        }
    }

    /// Analyses every definition `id` reaches, in the order they were
    /// declared, so that none waits on a chain of others.
    fn consume_callees_first(&self, id: DefId) -> Result<(), ResourceError> {
        let mut seen: HashSet<DefId> = HashSet::default();
        let mut work = vec![id];
        while let Some(d) = work.pop() {
            if !seen.insert(d) || !self.analysable(d) {
                continue;
            }
            if let Some(body) = self.kernel.def(d).computing_body() {
                work.extend(body.subterms().filter_map(|(t, _)| match t {
                    Term::Def(callee) => Some(*callee),
                    _ => None,
                }));
            }
        }
        let mut reached: Vec<DefId> = seen.into_iter().collect();
        reached.sort_by_key(|d| d.0);
        for d in reached {
            self.consume_summary(d)?;
        }
        Ok(())
    }

    /// `id`, then the lifted `match` helpers (`id.%match1`) its body calls,
    /// and theirs.
    fn with_lifted_matches(&self, id: DefId) -> Vec<DefId> {
        let prefix = format!("{}.%match", self.kernel.def(id).name());
        let mut all = vec![id];
        let mut at = 0;
        while at < all.len() {
            if let Some(body) = self.kernel.def(all[at]).computing_body() {
                for (t, _) in body.subterms() {
                    if let Term::Def(d) = t
                        && !all.contains(d)
                        && self.kernel.def(*d).name().starts_with(&prefix)
                    {
                        all.push(*d);
                    }
                }
            }
            at += 1;
        }
        all
    }

    /// Whether `id` takes an array, or its body names a definition taking one,
    /// or a value that holds one (a record with an array field, `List (Array
    /// a)`), or performs an ability over one (`State (Array a)`): the only way it can change one, or have one changed by a
    /// computation it runs (`State.exec cells mark`). The analysis is skipped
    /// for every other.
    /// A record passed to a function that changes its array field copies at
    /// the call when the caller still holds the record (`Table.mark` in
    /// `array-copy-record-call.sw`), so such a call must be looked at.
    fn mentions_arrays(&self, id: DefId) -> bool {
        let def = self.kernel.def(id);
        let name = def.name();
        let generated = [crate::time::SUFFIX, crate::time::FAIL_SUFFIX]
            .iter()
            .any(|suffix| name.ends_with(&format!(".{suffix}")));
        let Some(body) = def.computing_body() else {
            return false;
        };
        if generated || def.proof() {
            return false;
        }
        let mut asked = HashSet::default();
        let constant = |d: DefId| {
            let def = self.kernel.def(d);
            def.arity() == 0 && !def.proof() && self.holds_array(def.ty())
        };
        let abilities = &self.tables.abilities;
        let mut performed: Vec<&Term> = Vec::new();
        self.takes_array(id)
            || body.subterms().any(|(t, _)| match t {
                Term::Data(d, of)
                    if !of.is_empty()
                        && abilities.iter().any(|a| a.op_data == *d)
                        && !performed.iter().any(|p| same_term(p, t)) =>
                {
                    performed.push(t);
                    self.holds_array(t)
                }
                Term::Def(d) => asked.insert(*d) && (self.takes_array(*d) || constant(*d)),
                _ => false,
            })
    }

    /// Whether a parameter of `id` that is kept at run time has a type that
    /// holds an array.
    fn takes_array(&self, id: DefId) -> bool {
        if self.array_param(id).is_some() {
            return true;
        }
        let mut ty = self.kernel.def(id).ty().strip_loc();
        while let Term::Pi(_, _, dom, cod, mark) = ty {
            if !mark.is_proof() && !dom.is_type_former_type() && self.holds_array(dom) {
                return true;
            }
            ty = cod.strip_loc();
        }
        false
    }

    /// Whether the type `ty` names `Array`, directly or through the fields
    /// of a data type it names or what a type's name stands for (`def Cells:
    /// Type := Array Nat`), at any depth: a worklist over both, each looked at
    /// once, so recursive types end.
    fn holds_array(&self, ty: &Term) -> bool {
        let registry = self.kernel.env.registry();
        let mut seen: HashSet<DataId> = HashSet::default();
        let mut named: HashSet<DefId> = HashSet::default();
        let mut work: Vec<&Term> = vec![ty];
        while let Some(t) = work.pop() {
            for (sub, _) in t.subterms() {
                if let Term::Def(id) = sub {
                    let def = self.kernel.def(*id);
                    if def.ty().is_type_former_type() && named.insert(*id) {
                        work.extend(def.computing_body().map(|body| &**body));
                    }
                    continue;
                }
                let Term::Data(d, _) = sub else { continue };
                if registry.is_data(Builtin::Array, *d) {
                    return true;
                }
                if seen.insert(*d) {
                    for ctor in self.kernel.env.data(*d).ctors() {
                        let kept = ctor.fields.iter().zip(&ctor.field_erased);
                        work.extend(kept.filter(|(_, erased)| !**erased).map(|((_, f), _)| f));
                    }
                }
            }
        }
        false
    }

    /// The short name of the first `set`, `push` or `pop` in the body of the
    /// helper `id`, if it has one.
    fn changes_in(&self, id: DefId) -> Option<String> {
        let body = self.kernel.def(id).computing_body()?;
        body.subterms().find_map(|(t, _)| match t {
            Term::Def(d) if self.consuming_native(*d).is_some() => {
                let name = self.kernel.def(*d).name();
                Some(name.rsplit('.').next().unwrap_or(name).to_string())
            }
            _ => None,
        })
    }

    /// The warning of `v`. `within`: the arrays changed are somewhere in the
    /// call's argument ([`Elaborator::copies_told`]).
    fn array_copy_warning(&self, v: &Verdict, within: bool) -> Diagnostic {
        let change = match self.consuming_native(v.callee) {
            _ if within => {
                let name = self.kernel.def(v.callee).name();
                let call = if name.contains(".%match") {
                    "this `match`".to_string()
                } else {
                    format!("this call of `{name}`")
                };
                format!("{call} copies each array it changes in its argument")
            }
            Some(_) => {
                let name = self.kernel.def(v.callee).name();
                let short = name.rsplit('.').next().unwrap_or(name).to_string();
                format!("this `{short}` copies its array")
            }
            None => {
                let name = self.kernel.def(v.callee).name();
                if name.contains(".%match") {
                    // A lifted `match`: say which array operation inside it
                    // needs the array unshared.
                    match self.changes_in(v.callee) {
                        Some(op) => {
                            format!("this `match` copies its array, which its `{op}` changes")
                        }
                        None => "this `match` copies the array it changes".to_string(),
                    }
                } else {
                    format!("this call of `{name}` copies the array it changes")
                }
            }
        };
        let (why, label) = match v.reason {
            Reason::UsedLater => ("it is used again afterwards", "used again here"),
            Reason::Captured => (
                "a lambda captures it, and may read it after the change",
                "captured here",
            ),
            Reason::LiveRecord => (
                "it is a field of a record that is used again afterwards",
                "the record is used again here",
            ),
            Reason::Unread => (
                "it was read before, and what was read is never used, so it is still held",
                "read here, and never used",
            ),
            Reason::Constant => (
                "it is a top-level constant, shared by every use",
                "a constant",
            ),
            Reason::UnknownCallback => (
                "it is a callback's parameter, and the function calling the callback \
                 may keep the array it passes",
                "",
            ),
            Reason::NotOwned | Reason::Fresh | Reason::LastUse | Reason::FieldFunction => (
                "this definition doesn't own it: it may be shared elsewhere",
                "",
            ),
        };
        let mut d = Diagnostic::warning(CODE, format!("{change}: {why}")).with_label(
            v.site,
            if within {
                "copies whole arrays, O(size) each"
            } else {
                "copies the whole array, O(size)"
            },
        );
        // A `match` on the array has the whole `match` as its place, which may
        // be the change's own.
        if let Some(at) = v.at.filter(|at| *at != v.site)
            && !label.is_empty()
        {
            // An earlier use that may still hold the array: `(a.push 1, a.push 2)`.
            let label = if v.reason == Reason::UsedLater && at.start < v.site.start {
                "used here too, and still held"
            } else {
                label
            };
            d = d.with_label(at, label);
        }
        if v.reason == Reason::UnknownCallback {
            d = d.with_note(
                "the check can't always see that the function calling the callback hands the \
                 array over: `stitchwort run \
                 --machine --profile` reports the copies a run really makes",
            );
        }
        if v.reason == Reason::Unread {
            return d.with_note(
                "take out the read that nothing uses, and the change is made in place \
                 (docs/codes/W-ARRAY-COPY.md)",
            );
        }
        d.with_note(
            "make this the array's last use (read what you need first, and pass the new \
             version on), or write `.copy` before the change if the copy is meant: \
             `array.copy.set i x` (docs/codes/W-ARRAY-COPY.md)",
        )
    }
}
