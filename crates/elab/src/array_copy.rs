//! `W-ARRAY-COPY`: a change of an array that will copy it (SW-5908,
//! docs/proposals/consume-once.md §4 B, D3950).
//!
//! The verdicts are the last-use analysis's (`consume.rs`), the same ones
//! `f.time` charges by, so a warning appears exactly where a time function
//! gains a copy, `size + 1`. Nothing is refused: a copy never changes what
//! a program means, only what it costs.

use stitchwort_core::collections::HashSet;
use stitchwort_core::{DefId, Term};
use stitchwort_syntax::Diagnostic;

use crate::Elaborator;
use crate::consume::{Reason, Verdict};

pub(crate) const CODE: &str = "W-ARRAY-COPY";

impl Elaborator {
    /// The copy warnings of `id`'s body, one per change that copies.
    pub(crate) fn array_copy_warnings(&self, id: DefId) -> Vec<Diagnostic> {
        if !self.mentions_arrays(id) {
            return Vec::new();
        }
        let mut seen = HashSet::default();
        let mut out = Vec::new();
        for v in self.consume_verdicts_of(id) {
            if v.reason.in_place() || !seen.insert((v.site, v.callee)) {
                continue;
            }
            out.push(self.array_copy_warning(&v));
        }
        out
    }

    /// Whether `id`'s body names a definition taking an array, the only
    /// way it can change one: the analysis is skipped for every other.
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
        body.subterms().any(|(t, _)| match t {
            Term::Def(d) => asked.insert(*d) && self.array_param(*d).is_some(),
            _ => false,
        })
    }

    fn array_copy_warning(&self, v: &Verdict) -> Diagnostic {
        let change = match self.consuming_native(v.callee) {
            Some(_) => {
                let name = self.kernel.def(v.callee).name();
                let short = name.rsplit('.').next().unwrap_or(name).to_string();
                format!("this `{short}` copies its array")
            }
            None => format!(
                "this call of `{}` copies the array it changes",
                self.kernel.def(v.callee).name()
            ),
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
            Reason::Constant => (
                "it is a top-level constant, shared by every use",
                "a constant",
            ),
            Reason::UnknownCallback => (
                "it is a callback's parameter, and the function calling the callback \
                 may keep the array it passes",
                "",
            ),
            Reason::NotOwned | Reason::Fresh | Reason::LastUse => (
                "this definition doesn't own it: it may be shared elsewhere",
                "",
            ),
        };
        let mut d = Diagnostic::warning(CODE, format!("{change}: {why}"))
            .with_label(v.site, "copies the whole array, O(size)");
        if let Some(at) = v.at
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
        d.with_note(
            "make this the array's last use (read what you need first, and pass the new \
             version on), or write `.copy` before the change if the copy is meant: \
             `array.copy.set i x` (docs/codes/W-ARRAY-COPY.md)",
        )
    }
}
