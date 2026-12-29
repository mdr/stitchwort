//! Which `STITCHWORT_` variables change what a check gives, and how the check
//! cache's keys hold those that do (SW-7320).
//!
//! A variable that changes what elaborating gives, and isn't in the keys,
//! makes a later run without it report what a run with it found. So each one
//! that `syntax`, `core`, `elab` or `driver` reads is in one of the lists here
//! (`every_switch_of_the_checker_is_classified`, crates/cli/tests/tools).

use std::sync::OnceLock;

/// Read where they are used, and no option of a session: the value of each
/// that is set is in the keys of a project's namespaces. The library is the
/// same for every run: one with any of these set reads the entries there are
/// of it, and writes none ([`keeps_the_library`]).
pub const KEYED: &[&str] = &[
    "STITCHWORT_CASES_RESTS",
    "STITCHWORT_CASES_STEPS",
    "STITCHWORT_READ_WORDS",
    // Read by test builds only.
    "STITCHWORT_TEST_HINT_STEPS",
    "STITCHWORT_TEST_TRIAL_WORK",
];

/// In the keys by other means: options of the session
/// (`Options::cache_key`), or the text of the library.
pub const IN_THE_KEY: &[&str] = &[
    "STITCHWORT_BUILD",
    "STITCHWORT_DECIDE_BOTH",
    "STITCHWORT_GLUE",
    "STITCHWORT_LINTS",
    "STITCHWORT_STD_DIR",
    "STITCHWORT_WORK_LIMIT",
];

/// In the keys of a project's namespaces, not of the library's files
/// (`namespace_modes`).
pub const IN_A_NAMESPACE_S_KEY: &[&str] = &[
    // How much of a term a kept warning shows, as `--full-goals` does. Errors
    // of `rewrite` ask people to set it, and the library checked again would
    // cost them minutes.
    "STITCHWORT_FULL_TERMS",
    // The library's definitions have their equations whatever it says.
    "STITCHWORT_NO_EQUATIONS",
];

/// They change nothing that an entry holds: what is printed or counted
/// besides, where things are kept, how the work is shared out, or a failure
/// (which has no entry).
pub const CHANGE_NOTHING: &[&str] = &[
    // Printed on standard error, or counted for `--timings`.
    "STITCHWORT_BIG_READBACK",
    "STITCHWORT_CACHE_DEBUG",
    "STITCHWORT_COUNT_COMPUTED_CALLS",
    "STITCHWORT_DUMP_IR",
    "STITCHWORT_DUMP_KERNEL",
    "STITCHWORT_DUMP_KERNEL_FULL",
    "STITCHWORT_DUMP_KERNEL_RAW",
    "STITCHWORT_ENV_METRICS",
    "STITCHWORT_KERNEL_DEBUG",
    "STITCHWORT_LIBRARY_NOTE",
    "STITCHWORT_LSP_TRACE",
    "STITCHWORT_MATCH_METRICS",
    "STITCHWORT_OPEN_COUNTS",
    "STITCHWORT_PROGRESS_DIR",
    "STITCHWORT_PROOF_COUNTS",
    "STITCHWORT_RETRY_METRICS",
    "STITCHWORT_REWRITE_METRICS",
    "STITCHWORT_SEARCH_DEBUG",
    "STITCHWORT_SEARCH_EXPLAIN",
    "STITCHWORT_STACK_PROBE",
    "STITCHWORT_STEP_PHASES",
    "STITCHWORT_THEME",
    "STITCHWORT_TIMINGS",
    "STITCHWORT_TRACE_CALLERS",
    "STITCHWORT_TRACE_CASES",
    "STITCHWORT_TRACE_DERIVE",
    "STITCHWORT_TRACE_ERRORS",
    "STITCHWORT_TRACE_GUARDS",
    "STITCHWORT_TRACE_MATCH",
    "STITCHWORT_TRACE_MISMATCH",
    "STITCHWORT_TRACE_NEAR",
    "STITCHWORT_TRACE_RESOURCE",
    "STITCHWORT_TRACE_REWRITE",
    "STITCHWORT_TRACE_ROWS",
    "STITCHWORT_TRACE_UNIFY",
    "STITCHWORT_WALK_TRACE",
    // Checks of the compiler itself: a panic, or a line printed.
    "STITCHWORT_CHECK_OPERATIONS",
    "STITCHWORT_CHECK_TEST_LEVELS",
    "STITCHWORT_DEBUG_FORCE_UNGLUED",
    "STITCHWORT_RECORD_BOUND_CHECKS",
    "STITCHWORT_TEST_PANIC_IN",
    "STITCHWORT_TEST_PANIC_IN_DECL",
    // A memo saves work and nothing else.
    "STITCHWORT_SHADOW_MEMO",
    // How many threads, and what each does first.
    "STITCHWORT_JOBS",
    "STITCHWORT_JOBS_SEED",
    "STITCHWORT_STARTUP_WORKERS",
    "STITCHWORT_STATEMENTS_FIRST",
    "STITCHWORT_TEST_THREADS",
    // Which entries are read, and where they are kept.
    "STITCHWORT_CARRY_OVER",
    "STITCHWORT_LIBRARY_CACHE",
    "STITCHWORT_SKIP_UNNEEDED",
    // Counterexamples are looked for when a theorem fails, and a failure has
    // no entry.
    "STITCHWORT_UNTIMED_COUNTEREXAMPLES",
    // Read by the build; the compiler has them as constants.
    "STITCHWORT_BUILT",
    "STITCHWORT_EVAL_FINGERPRINT",
    "STITCHWORT_EVAL_FINGERPRINT_CRATES",
    "STITCHWORT_FINGERPRINT",
    "STITCHWORT_FINGERPRINT_CRATES",
    "STITCHWORT_GIT_COMMIT",
    "STITCHWORT_KERNEL_FINGERPRINT",
    "STITCHWORT_NATIVE_FINGERPRINT",
    "STITCHWORT_PROFILE_SUBDIR",
    "STITCHWORT_SOURCE_FINGERPRINT",
    "STITCHWORT_SOURCE_FINGERPRINT_CRATES",
    // Running and building programs, and choosing tests.
    "STITCHWORT_ENV_FLAG_TEST_SWITCH",
    "STITCHWORT_RUNTIME",
    "STITCHWORT_TEST_RUN",
    "STITCHWORT_TIER",
];

/// Whether the library's entries can be shared by runs with `name` set and
/// without: its value is in their keys, or they are as they are without it.
pub fn shares_the_library(name: &str) -> bool {
    [KEYED, IN_THE_KEY, IN_A_NAMESPACE_S_KEY]
        .iter()
        .any(|list| list.contains(&name))
}

/// Whether what this process makes of the library may be kept: not with one of
/// [`KEYED`] set, which no key of the library's says.
pub(super) fn keeps_the_library() -> bool {
    keyed().is_empty()
}

/// The variables of [`KEYED`] that are set, with their values. What reads
/// them reads each once too.
pub(super) fn keyed() -> &'static str {
    static VALUES: OnceLock<String> = OnceLock::new();
    VALUES.get_or_init(|| {
        (KEYED.iter())
            .filter_map(|name| Some((name, std::env::var_os(name)?)))
            .map(|(name, value)| format!(" {name}={value:?}"))
            .collect()
    })
}
