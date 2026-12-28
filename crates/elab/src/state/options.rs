//! [`Options`]: the settings and test switches fixed when the session is
//! built. They say how to check, not what was checked: a rewind leaves them
//! as they are, and nothing the elaborator does changes them. The host (or
//! a test) sets them after [`crate::Elaborator::new`], before the first
//! load.
//!
//! The ones that change what elaborating a library file gives are part of
//! the check cache's key ([`Options::cache_key`]).

use std::rc::Rc;

use stitchwort_core::budget::Limits;
use stitchwort_core::env_flag::env_flag;

use crate::{cache, counterexample};

#[derive(Default)]
pub struct Options {
    /// Evaluation steps one `rewrite`'s comparisons may use between them;
    /// `None` is the default (`rewrite.rs`). Tests set it small.
    pub rewrite_budget: Option<u64>,
    /// Whether the `test`s of the core and the library files are checked
    /// (the library test target), instead of skipped.
    pub library_tests: bool,
    /// Whether the library's own files are linted as a program's are, and
    /// their lints kept with the library's warnings (`stitchwort lint
    /// --std`, `check --std`). Off, library files are pinned at the lints
    /// they had (`warning_pins.tsv`) and programs never see their lints.
    pub library_lints: bool,
    /// Resource limits for checking each declaration.
    pub limits: Limits,
    /// For tests only: compile number patterns the old way, as nested `Succ`
    /// patterns, even where a number case would do. Only usable with small
    /// numbers. Tests compare the two compilations.
    pub numbers_as_succ: bool,
    /// Whether declarations are elaborated with glued evaluation
    /// (`Kernel::glue`, docs/proposals/folded-calls.md): on unless
    /// `STITCHWORT_GLUE=0` (the library always glues, whatever this says:
    /// [`crate::Elaborator::gluing`]). The switch in the `Machine` is on only while a
    /// declaration or an expression typed in is elaborated
    /// ([`crate::Elaborator::glued`]), never while it is checked by the
    /// kernel or run.
    pub glue: bool,
    /// Whether a declaration that fails where a test fact is expected and
    /// a proof of its reading is given is checked again with the fact
    /// built there (`build.rs`, docs/proposals/bool-as-proposition-building.md):
    /// on unless `STITCHWORT_BUILD=0`, which gives the behaviour from
    /// before, for comparison.
    pub build: bool,
    /// Whether a program's definitions get no equations
    /// (`STITCHWORT_NO_EQUATIONS=1`), so that the time `check --timings`
    /// shows against one is its own. Whatever uses one of their branch
    /// equations or `f.induct` then fails. The library's get theirs, so its
    /// entries are the same; a namespace's keys hold this
    /// (`cache::Elaborator::namespace_modes`).
    pub no_equations: bool,
    /// Whether `decide` also decides from the unfolded proposition
    /// (`STITCHWORT_DECIDE_BOTH=1`), and says on standard error where the
    /// two decisions differ.
    pub decide_both: bool,
    /// For tests: the instance step budget, instead of the default.
    pub instance_budget: Option<usize>,
    /// For tests: the evaluation steps after which a declaration still
    /// checking is first reported (`progress.rs`), instead of
    /// [`stitchwort_core::budget::PROGRESS_FIRST`].
    pub progress_after: Option<u64>,
    /// For tests: `+ * < <=` on `Nat` and `Int` always find their
    /// dictionary and project its field, instead of building the term the
    /// projection would give directly when no dictionary of the interface is
    /// in scope (docs/proposals/interfaces.md §5.13, D187: the two must be
    /// the same).
    pub uniform_operators: bool,
    /// Where library files' results are kept between runs, if anywhere
    /// (`cache`). Installed by the host before anything loads.
    pub(crate) check_cache: Option<Rc<dyn cache::Store>>,
    /// Whether the check cache may give carried-over hits: entries another
    /// build wrote from the same source, with the same kernel side
    /// (docs/proposals/check-cache-across-updates.md). On in the editor and
    /// with `check --carry-over`; off by default.
    pub(crate) carry_over: bool,
    /// Set by the host when it is stopping for good (not to restart a check
    /// for an edit): loading the library ends between files, and the
    /// session is then useless.
    pub(crate) stop: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,
    /// Whether every entry the check cache loads is checked again by the
    /// kernel, its terms through the checking calls instead of the trusted
    /// admission (`check --recheck`). Entries carried over from a build
    /// with another kernel side are checked again whatever this says.
    pub(crate) recheck: bool,
    /// Whether the check cache loads exact entries without their proofs
    /// (`set_load_without_proofs`; `check --jobs`'s workers).
    pub(crate) without_proofs: bool,
    /// Whether an entry that holds a time function of a definition outside
    /// its unit is a miss (`set_time_functions_apart`): for the session
    /// that makes entries their readers can't rewrite.
    pub(crate) times_apart: bool,
    /// Whether a library file or namespace with no entry that fits is held
    /// instead of elaborated (`set_replay_only`).
    pub(crate) replay_only: bool,
    /// The project namespace checked as an interface pass, if any
    /// (`set_interface_pass`; `check --jobs`'s workers, stage 3).
    pub(crate) interface_pass: Option<String>,
    /// How long the proofs of a program may take, all together
    /// (`set_proof_time`; `search`).
    pub(crate) proof_time: Option<crate::proof_time::ProofTime>,
    /// For tests: every namespace replay fails part way
    /// (`fail_namespace_replays_late`).
    pub(crate) fail_replays_late: bool,
    /// For tests: a replayed entry is refused right after the group with
    /// the declaration of this full path is admitted and bound
    /// (`refuse_replays_after`).
    pub(crate) refuse_replays_after: Option<String>,
    /// For tests: the check is cancelled part way through encoding each
    /// entry (`cancel_while_encoding_entries`).
    pub(crate) cancel_while_encoding: bool,
    /// For tests: every component whose reads are recorded notes a scan
    /// (`scan_in_every_component`).
    pub(crate) scan_in_every_component: bool,
    /// `check --verify-cache` (D2802): nothing is replayed or left out;
    /// every namespace and theorem is elaborated, and what the cache holds
    /// for it is compared with the fresh result (`set_verify_cache`).
    pub(crate) verify_cache: bool,
    /// For tests: each proof record written holds a warning its theorem
    /// never gave, as a wrong record would (`corrupt_proof_records`).
    pub(crate) corrupt_proof_records: bool,
    /// For tests: generating the plain form of `f.unfold` for the
    /// `decreasing` definition with this name fails, as a compiler bug in
    /// it would (`decreasing.rs`, `plain_view_or_not`).
    #[doc(hidden)]
    pub refuse_plain_view: Option<String>,
    /// For the rewind test: a project's driver checks each namespace, rewinds
    /// to just before it, and checks it again (`rewind.rs`).
    #[doc(hidden)]
    pub recheck_namespaces: bool,
    /// Theorems that are not checked, by namespace (empty for a file on its
    /// own with none) and the name as written there: a `check` of only some
    /// theorems (`project::plan_theorems`, which says which are safe to leave
    /// out). A namespace with any is never read from or written to the check
    /// cache; a file on its own never is.
    pub skip_theorems: std::collections::BTreeMap<String, std::collections::BTreeSet<String>>,
    /// For the rewind test: every cache is emptied before every declaration
    /// (`Caches::clear`), which must change nothing.
    #[doc(hidden)]
    pub clear_caches_per_declaration: bool,
    /// Runs counterexample searches on the fast runtime (the driver's);
    /// without one they run on the reference evaluator
    /// (`counterexample.rs`).
    pub counterexample_runner: Option<counterexample::FastRunner>,
    /// For tests: no counterexample search when a theorem fails.
    pub no_counterexamples: bool,
    /// For tests: keep each failure-time search's log in
    /// `Presentation::counterexample_log`. Off otherwise, since a kept
    /// session would grow it with every request (SW-1818).
    pub log_counterexamples: bool,
    /// Searches stop at their count of inputs, never at their wall-time
    /// limit: for the benchmarks, whose counts must be the same on every
    /// run (a timed search tries as many inputs as the machine manages), and
    /// for tests, whose snapshots would lose a counterexample note under
    /// load. `Elaborator::new` starts it from
    /// `STITCHWORT_UNTIMED_COUNTEREXAMPLES=1`.
    pub untimed_counterexamples: bool,
    /// For tests that change the prelude: a pinned declaration
    /// (`stitchwort_core::pins`) that isn't the pinned one is bound without
    /// its native, and runs as written, instead of refusing the library.
    #[doc(hidden)]
    #[cfg(feature = "test-bypass")]
    pub stale_pins_fall_back: bool,
    /// For the test of the core's entry (SW-4841): this built-in (one with a
    /// loop-form run body) gets a run body that isn't the elaborator's, so
    /// the entry written holds a bad one.
    #[doc(hidden)]
    #[cfg(feature = "test-bypass")]
    pub wrong_run_body: Option<stitchwort_core::registry::Builtin>,
}

impl Options {
    /// The options a new elaborator starts with: glued evaluation
    /// (docs/proposals/folded-calls.md) is on while elaborating, and
    /// `STITCHWORT_GLUE=0` turns it off, for comparison; building test
    /// facts is on unless `STITCHWORT_BUILD=0`; `STITCHWORT_NO_EQUATIONS`
    /// and `STITCHWORT_DECIDE_BOTH` are `no_equations` and `decide_both`;
    /// `STITCHWORT_UNTIMED_COUNTEREXAMPLES=1` (set for the workspace's
    /// tests by `.cargo/config.toml`) is `untimed_counterexamples`.
    pub(crate) fn from_env() -> Options {
        Options {
            glue: std::env::var("STITCHWORT_GLUE").map_or(true, |v| v != "0"),
            build: std::env::var("STITCHWORT_BUILD").map_or(true, |v| v != "0"),
            no_equations: env_flag("STITCHWORT_NO_EQUATIONS"),
            decide_both: env_flag("STITCHWORT_DECIDE_BOTH"),
            untimed_counterexamples: std::env::var("STITCHWORT_UNTIMED_COUNTEREXAMPLES")
                .is_ok_and(|v| v == "1"),
            ..Options::default()
        }
    }

    /// The settings that change what elaborating a library file gives, as
    /// part of the check cache's key (`cache::Elaborator::modes`). The
    /// text is part of the cache's format: changing it makes every entry
    /// miss.
    pub(crate) fn cache_key(&self) -> String {
        let Options {
            rewrite_budget,
            limits,
            numbers_as_succ,
            instance_budget,
            uniform_operators,
            glue,
            build,
            // Not a library file's: `namespace_modes` has it.
            no_equations: _,
            decide_both,
            // The core's entry keeps the lints it gave under `library_lints`.
            library_lints,
            // Not usable with the library test target (`cache_usable`).
            library_tests: _,
            // Where entries are kept, and a test's way of making replays fail.
            check_cache: _,
            // Which entries may be read, not what checking gives.
            carry_over: _,
            stop: _,
            recheck: _,
            without_proofs: _,
            // Which entries are read; one written instead is an ordinary
            // entry.
            times_apart: _,
            // Whether anything is elaborated, not what elaborating gives.
            replay_only: _,
            // An interface pass writes no entry and reads none.
            interface_pass: _,
            // A proof that runs out of time fails, and a failed one has no
            // entry.
            proof_time: _,
            fail_replays_late: _,
            refuse_replays_after: _,
            cancel_while_encoding: _,
            // What a read list asks, not what checking gives.
            scan_in_every_component: _,
            // Which entries are read and compared, not what checking gives.
            verify_cache: _,
            corrupt_proof_records: _,
            // Names a test's own definition.
            refuse_plain_view: _,
            // Drives the rewind test.
            recheck_namespaces: _,
            // Namespaces with theorems skipped bypass the cache.
            skip_theorems: _,
            // Caches only save work.
            clear_caches_per_declaration: _,
            // Notes said while checking, not what is checked.
            progress_after: _,
            // Counterexample searches only run when a theorem fails, and
            // a library file's don't.
            counterexample_runner: _,
            no_counterexamples: _,
            log_counterexamples: _,
            untimed_counterexamples: _,
            // Only for a changed prelude, which is checked from source.
            #[cfg(feature = "test-bypass")]
                stale_pins_fall_back: _,
            // Only a test's way of writing a bad entry.
            #[cfg(feature = "test-bypass")]
                wrong_run_body: _,
        } = self;
        format!(
            "succ {} limits {} {} {} {} rewrite {:?} instances {:?} uniform {} glue {} build {} \
             decide_both {} library_lints {}",
            numbers_as_succ,
            limits.work,
            limits.stack,
            limits.size,
            limits.frames,
            rewrite_budget,
            instance_budget,
            uniform_operators,
            glue,
            build,
            decide_both,
            library_lints,
        )
    }
}
