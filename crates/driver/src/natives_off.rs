//! What somebody who edits the library is told when an edit turned a native
//! off (SW-8785).
//!
//! A native is bound to its library definition by content hash
//! (`stitchwort_rt::natives`), so an edited definition runs as written:
//! right, and perhaps a hundred times slower, with nothing else to show for
//! it. The commands that check, run, test or build say so. The library a
//! `stitchwort` is installed with is the one its natives were written for,
//! so its users are never told anything.

use stitchwort_elab::StdOrigin;
use stitchwort_rt::natives::{Unbound, unbound};

use crate::driver::Session;

/// The first words of [`Session::natives_off_warning`], for the tests that
/// compare a native with its definition: a run that prints them compared
/// the definition with itself.
pub const NATIVES_OFF: &str = "warning: native code is off for changed library definitions";

impl Session {
    /// The library's definitions loaded here that have lost their natives,
    /// as a warning to print, if there are any and the library isn't the
    /// one installed with this `stitchwort`.
    pub fn natives_off_warning(&self) -> Option<String> {
        let dir = stitchwort_elab::std_text().dir.as_ref()?;
        if stitchwort_elab::std_origin() == Some(StdOrigin::Installed) {
            return None;
        }
        // Out of resources: the command's own work says that.
        let off = unbound(&self.elab.ev()).ok()?;
        (!off.is_empty()).then(|| warning(&off, &dir.display().to_string()))
    }
}

fn warning(off: &[Unbound], dir: &str) -> String {
    let mut out = format!("{NATIVES_OFF}:\n");
    for Unbound { name, hash } in off {
        out.push_str(&format!("  {name}, now {hash}\n"));
    }
    // The runtime has no other way to hold these (`Lowerer::new`).
    let refused = |b: &Unbound| b.name.starts_with("Array") || ["Nat", "Text"].contains(&b.name);
    out.push_str(if off.iter().any(refused) {
        "  note: a program that uses `Array`, `Nat` or `Text` doesn't run while its native code \
         is off; the other definitions run as they are written, which can be a hundred times \
         slower\n"
    } else {
        "  note: a program runs these definitions as they are written, which can be a hundred \
         times slower than the native code\n"
    });
    out.push_str(
        "  note: if you edited one of them, or something it uses: review its native against the \
         new definition, then pin the new hash, as docs/natives.md says\n",
    );
    out.push_str(&format!(
        "  note: if you didn't, this `stitchwort` is of another version than the library in \
         {dir}: rebuild it"
    ));
    out
}
