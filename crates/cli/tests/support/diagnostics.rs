//! Helpers shared by the CLI's integration tests. The server and tools test
//! binaries include this with `#[path = "../support/diagnostics.rs"] mod
//! diagnostics;`.

#![allow(dead_code)] // each test binary uses some of these

use serde_json::Value;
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
pub fn first_error(diagnostics: &[Diagnostic]) -> Option<&Diagnostic> {
    errors(diagnostics).into_iter().next()
}

/// The errors among LSP JSON `diagnostics` (severity 1), in order. The
/// language server's hints are severity 4 and warnings severity 2.
pub fn errors_json(diagnostics: &[Value]) -> Vec<&Value> {
    (diagnostics.iter())
        .filter(|d| d["severity"] == 1)
        .collect()
}

/// The codes of the errors among LSP JSON `diagnostics` (severity 1), in
/// order. The language server's hints are severity 4 and warnings severity 2.
pub fn error_codes_json(diagnostics: &[Value]) -> Vec<String> {
    (errors_json(diagnostics).iter())
        .map(|d| d["code"].as_str().unwrap().to_string())
        .collect()
}
