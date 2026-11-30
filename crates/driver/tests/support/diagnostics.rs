//! Helpers shared by the driver's integration tests. Each test binary includes
//! this with `#[path = "../support/diagnostics.rs"] mod diagnostics;` (or
//! `"support/diagnostics.rs"` from the crate root).

use stitchwort_syntax::{Diagnostic, Severity};

/// The errors among `diagnostics`, in order. Hints and warnings are left out:
/// a lint hint is a diagnostic too, and a test about something else shouldn't
/// have to name it. A test that asserts on a hint reads the hint itself.
pub fn errors(diagnostics: &[Diagnostic]) -> Vec<&Diagnostic> {
    (diagnostics.iter())
        .filter(|d| d.severity == Severity::Error)
        .collect()
}

/// The codes of the errors among `diagnostics`, in order.
pub fn error_codes(diagnostics: &[Diagnostic]) -> Vec<&'static str> {
    errors(diagnostics).iter().map(|d| d.code).collect()
}

/// The first error among `diagnostics`, if there is one.
#[allow(dead_code)] // only some test binaries pick a first error
pub fn first_error(diagnostics: &[Diagnostic]) -> Option<&Diagnostic> {
    (diagnostics.iter()).find(|d| d.severity == Severity::Error)
}

/// The code of the first error among `diagnostics`, if there is one.
#[allow(dead_code)] // only some test binaries pick a first error
pub fn first_error_code(diagnostics: &[Diagnostic]) -> Option<&'static str> {
    first_error(diagnostics).map(|d| d.code)
}
