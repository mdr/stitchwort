//! Where diagnostics are made, changed and left out, told to whoever watches:
//! `STITCHWORT_TRACE_ERRORS` (crates/elab/src/trace.rs). The functions of
//! [`Diagnostic`] that do so are `#[track_caller]`; with nobody watching, each
//! costs a load.

use std::panic::Location;
use std::sync::OnceLock;

use crate::{Diagnostic, Label};

/// What happened to a diagnostic.
pub enum Event<'a> {
    /// It was made, with its code and message and nothing else yet.
    Made,
    Label(&'a Label),
    Note(&'a str),
    /// It was found beside another error, and isn't to be told with it.
    Untold,
}

pub type Watcher = fn(&Diagnostic, Event<'_>, &'static Location<'static>);

static WATCHER: OnceLock<Watcher> = OnceLock::new();

/// Has `watcher` told of every diagnostic from now on. Only the first one asked
/// for watches.
pub fn watch(watcher: Watcher) {
    let _ = WATCHER.set(watcher);
}

#[inline]
pub(crate) fn tell(d: &Diagnostic, event: Event<'_>, at: &'static Location<'static>) {
    if let Some(watcher) = WATCHER.get() {
        watcher(d, event, at);
    }
}
