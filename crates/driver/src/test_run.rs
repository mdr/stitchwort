//! Running tests: the code that decides what a test computes once its term
//! is fixed, and so the only part of this crate in the test cache's key
//! (`build.rs`, [`crate::driver::EVAL_FINGERPRINT`]). Anything that changes
//! which outcome a test gets belongs in this file; explaining a failure
//! ([`Session::failure`]) and the cache's file layout don't decide it.

use stitchwort_core::hash::def_hash;
use stitchwort_core::step::{Machine, Obs};
use stitchwort_core::value::{eval, force};
use stitchwort_core::{Ev, ResourceError, Term, Value};

use crate::driver::{Cache, Outcome, Session, TestResult};

/// The effective modes of evaluation, for the cache key: whether the native
/// implementations are used (`n1`) or not (`n0`), and whether text literals
/// are compact (`c1`) or constructors (`c0`).
pub fn modes(g: &Ev) -> String {
    format!(
        "n{}c{}",
        u8::from(!g.env.builtins().disable_natives),
        u8::from(g.env.builtins().compact_literals().is_some())
    )
}

/// A test's outcome as a run gives it, with why it failed if it failed with
/// `Fail` or `Abort` (D4044, D4045): the message.
type Ran = (Outcome, Option<String>);

/// How a test's value reads: a `Bool`, or for a test that may fail, the
/// `Result Bool Text` of `Std.Fail.testOutcome`.
#[derive(Clone, Copy)]
struct Reading {
    /// The tag of `True`.
    true_: u32,
    may_fail: bool,
}

/// `Result` is `Ok | Err`: constructor 0 is `Ok`, and on the machine a
/// constructor's tag is its index.
const OK: u32 = 0;
const ERR: u32 = 1;

impl Reading {
    /// The outcome a value of `stitchwort-rt` (the machine's, or native
    /// code's) says, or `None` if it isn't one.
    fn read(self, value: &stitchwort_rt::value::Value) -> Option<Ran> {
        use stitchwort_rt::value::Value as V;
        let truth = |v: &V| match v {
            V::Tag(tag) => Some(if *tag == self.true_ {
                Outcome::Passed
            } else {
                Outcome::Failed
            }),
            _ => None,
        };
        if !self.may_fail {
            return truth(value).map(|o| (o, None));
        }
        match value {
            V::Data(OK, fields) => truth(fields.0.first()?).map(|o| (o, None)),
            V::Data(ERR, fields) => match fields.0.first()? {
                V::Text(why) => Some((Outcome::Failed, Some(why.to_str().into_owned()))),
                _ => None,
            },
            _ => None,
        }
    }
}

/// Which evaluator runs a test.
#[derive(Clone, Copy)]
enum Runner<'a> {
    /// The reference evaluator, the type checker's own.
    Reference,
    /// The machine of `stitchwort-rt`, falling back to the reference
    /// evaluator.
    Machine,
    /// Native code, compiled by `native`, falling back to the machine.
    Native(&'a dyn NativeTests),
    /// Runs nothing: a test without a cached result comes back
    /// [`TestResult::not_run`]. Keyed like [`Runner::Machine`], whose
    /// results the playground caches.
    CacheOnly,
}

/// What `stitchwort test --native` gives the driver to run tests as native
/// code: the compiler, which is in `stitchwort-native` (Cranelift), a crate
/// this one doesn't depend on, since the playground's WebAssembly build
/// uses it. Native code runs what the machine would, so a test it can't
/// run, for whatever reason, runs on the machine instead, and the outcome
/// is the machine's.
pub trait NativeTests {
    /// `program` compiled to native code, with a way into each constant of
    /// `roots` (global numbers), and the stack in bytes its runs need under
    /// `limits` (the thread's stack must be at least that); or why it
    /// can't be, as lines.
    fn compile(
        &self,
        program: &stitchwort_rt::Program,
        roots: &[u32],
        limits: stitchwort_rt::Limits,
    ) -> Result<NativeTestCode, Vec<String>>;

    /// Says `line`, about what ran natively and what didn't, if asked to
    /// (`--verbose`).
    fn note(&self, line: &str);
}

/// The tests' native code, from [`NativeTests::compile`].
pub struct NativeTestCode {
    pub code: Box<dyn stitchwort_rt::native_abi::NativeIslands>,
    /// The stack its runs reserve, in bytes (`native_abi::native_stack`).
    pub stack: usize,
    /// The limits its runs enforce: the session's, with native code's own
    /// frame limit ([`stitchwort_rt::Limits::for_native`]).
    pub limits: stitchwort_rt::Limits,
    /// What was compiled, for [`NativeTests::note`].
    pub summary: String,
}

/// The tests' native code, running: one executor for every test, so a
/// constant computed for one (a parsed input) is kept for the next, as on
/// the machine.
struct NativeTestRun {
    executor: stitchwort_rt::native_abi::NativeExecutor,
    true_: u32,
}

impl NativeTestRun {
    /// The outcome of the test `def` run natively, or why it wasn't: not
    /// compiled, out of resources (for the machine to try, and then the
    /// reference evaluator, whose limits a result is reported against), or
    /// not a `Bool`.
    fn run(
        &mut self,
        lowered: &TestMachine,
        def: stitchwort_core::DefId,
        partial: Option<stitchwort_rt::Limits>,
        may_fail: bool,
    ) -> Result<Ran, String> {
        use stitchwort_rt::Executor as _;
        let global = lowered
            .global(def)
            .ok_or_else(|| "it wasn't lowered".to_string())?;
        self.executor.reset_steps();
        let value = match partial {
            // Stepped as on the machine, and as the machine runs it on a
            // machine of its own, with none of the constants other tests
            // computed, so that it costs the same steps and frames.
            Some(limits) => {
                let kept = self.executor.set_aside_globals();
                let value = self.executor.global(global.0).map(|value| {
                    value
                        .map_err(stitchwort_rt::host::RunError::from)
                        .and_then(|delay| {
                            stitchwort_rt::run_partial_on(&mut self.executor, limits, delay)
                        })
                });
                self.executor.restore_globals(kept);
                value
            }
            None => self
                .executor
                .global(global.0)
                .map(|v| v.map_err(Into::into)),
        };
        let value = value.ok_or_else(|| "it wasn't compiled".to_string())?;
        let reading = Reading {
            true_: self.true_,
            may_fail,
        };
        match value {
            Ok(value) => reading
                .read(&value)
                .ok_or_else(|| "its value isn't a `Bool`, or a `Result` of one".to_string()),
            Err(e) => Err(e.to_string()),
        }
    }
}

/// Which of the session's tests to run.
type Selection<'a> = dyn Fn(&stitchwort_elab::TestDecl) -> bool + 'a;

/// Tests lowered for the machine.
struct TestMachine {
    program: stitchwort_rt::Program,
}

impl TestMachine {
    /// The global of the test `def`, if it was lowered.
    fn global(&self, def: stitchwort_core::DefId) -> Option<stitchwort_rt::ir::GlobalId> {
        let global = self.program.globals.iter().position(|g| g.def == def)?;
        Some(stitchwort_rt::ir::GlobalId(u32::try_from(global).ok()?))
    }

    /// The tests `defs` compiled to native code by `native`, where they're
    /// constants that were lowered, or `None`, with a note saying why.
    fn compile_native(
        &self,
        native: &dyn NativeTests,
        defs: &[stitchwort_core::DefId],
        limits: stitchwort_rt::Limits,
    ) -> Option<NativeTestRun> {
        let roots: Vec<u32> = defs
            .iter()
            .filter_map(|&def| self.global(def))
            .filter(|g| {
                matches!(
                    self.program.globals[g.0 as usize].kind,
                    stitchwort_rt::ir::GlobalKind::Constant { .. }
                )
            })
            .map(|g| g.0)
            .collect();
        if roots.is_empty() {
            return None;
        }
        match native.compile(&self.program, &roots, limits) {
            Ok(code) => {
                native.note(&code.summary);
                Some(NativeTestRun {
                    executor: stitchwort_rt::native_abi::NativeExecutor::new(
                        code.code,
                        code.limits,
                        code.stack,
                    ),
                    true_: self.program.shapes.true_,
                })
            }
            Err(why) => {
                native.note("native: the tests can't be compiled, so they run on the machine:");
                for line in why {
                    native.note(&format!("  {line}"));
                }
                None
            }
        }
    }

    /// The outcome of the test `def` on `machine`, if it was lowered and
    /// finished there: running out of resources is left to the reference
    /// evaluator, whose limits a test's result is reported against.
    fn run(
        &self,
        machine: &mut stitchwort_rt::Machine,
        def: stitchwort_core::DefId,
        partial: Option<stitchwort_rt::Limits>,
        may_fail: bool,
    ) -> Option<Ran> {
        let global = self.global(def)?;
        machine.reset_steps();
        let value = match partial {
            // A test that runs partial code (D1183) is a `Delay`, stepped
            // as `stitchwort run` steps a partial `main`, on a machine of
            // its own.
            Some(limits) => {
                let mut own = stitchwort_rt::Machine::new(&self.program, limits);
                own.global(global)
                    .map_err(stitchwort_rt::host::RunError::from)
                    .and_then(|delay| stitchwort_rt::run_partial(own, limits, delay))
            }
            None => machine.global(global).map_err(Into::into),
        };
        let reading = Reading {
            true_: self.program.shapes.true_,
            may_fail,
        };
        reading.read(&value.ok()?)
    }
}

/// Why a test that relies on gaps has no outcome ([`Session::run_relying`]).
enum NoOutcome {
    /// It gives no result, for this reason: it isn't counted as run.
    NotRun(String),
    /// It ran and stopped at a `?` standing for data, which this names.
    Stopped(String),
}

impl Session {
    /// Why `test` can't run, as the message of its failure, or `None` if
    /// it can. It can't if it waits for gaps, relies on a declaration with
    /// an error standing in for its statement in code, which the message
    /// names with where each is, or uses an unfinished declaration. A gap
    /// that is a proof (or a type) is erased when the test runs, so a test
    /// that only mentions a theorem with a `?` or an error still runs
    /// (D3525); and an open goal in code is a `?` the run stops at if it
    /// reaches it, so a test that relies on one runs too (D3777).
    fn unfinished_message(&self, test: &stitchwort_elab::TestDecl) -> Option<String> {
        let relies = self.elab.relies_on_goal(test.def);
        let ids: std::collections::BTreeSet<_> = if relies {
            let relied = self.elab.goals_relied_on(test.def);
            let g = &self.elab.ev();
            let code: std::collections::BTreeSet<_> = relied
                .iter()
                .copied()
                .filter(|id| !stitchwort_core::erase::of_def(g, *id).is_some_and(|e| e.result))
                .collect();
            if !relied.is_empty() && code.iter().all(|id| self.elab.is_data_goal(*id)) {
                return None;
            }
            code
        } else {
            self.elab.blocked_on(test.def).into_iter().collect()
        };
        let goals = self.goal_places(&ids);
        // Which of them are the whole body of their declaration, `:= ?`,
        // rather than a `?` inside one (SW-2922).
        let whole_body: std::collections::BTreeSet<_> = (ids.iter())
            .filter(|id| self.elab.assumption_is_whole_body(**id))
            .map(|id| self.goal_place(*id))
            .collect();
        if goals.is_empty() {
            return Some(match &test.unfinished {
                Some(uses) => format!("`{uses}` isn't written yet: it has an open goal `?`"),
                None => "it uses a declaration that isn't written yet: it has an open goal `?`"
                    .to_string(),
            });
        }
        // The declaration the test names that leads to the gap, when it is
        // the only one: "it uses `twice`, which depends on `broken`".
        let through = (test.unfinished.as_deref())
            .map(crate::reliance::short_name)
            .filter(|_| goals.len() == 1);
        let named: Vec<String> = goals
            .iter()
            .take(3)
            .map(|g| match (g.is_error(), relies) {
                (false, _) if whole_body.contains(g) => format!(
                    "`{}` isn't written yet: its body is `?` ({})",
                    g.short(),
                    g.place()
                ),
                (false, _) => format!(
                    "`{}` isn't written yet: it has an unfinished `?` at {}",
                    g.short(),
                    g.place()
                ),
                (true, true) => match through.filter(|uses| *uses != g.short()) {
                    Some(uses) => format!(
                        "it uses `{uses}`, which depends on `{}`, which has an error ({})",
                        g.short(),
                        g.place()
                    ),
                    None => format!(
                        "it uses `{}`, which has an error ({})",
                        g.short(),
                        g.place()
                    ),
                },
                (true, false) => format!(
                    "it can't be checked until `{}` is fixed ({})",
                    g.short(),
                    g.place()
                ),
            })
            .collect();
        let more = match goals.len() {
            0..=3 => String::new(),
            n => format!("; and {} more", n - 3),
        };
        Some(format!("{}{more}", named.join("; ")))
    }

    /// [`Self::unfinished_message`] for a test that is unfinished at all.
    fn unfinished_message_if_unfinished(&self, test: &stitchwort_elab::TestDecl) -> Option<String> {
        self.elab
            .is_unfinished(test.def)
            .then(|| self.unfinished_message(test))
            .flatten()
    }

    /// The gaps `test` relies on, for a passing test's `(assuming …)`
    /// (SW-2939, D3525): the proofs and types it mentions, open goals or
    /// declarations with an error, which are erased when it runs. Empty for
    /// a test that relies on none.
    fn test_assuming(&self, test: &stitchwort_elab::TestDecl) -> Vec<crate::reliance::GoalPlace> {
        let mut goals = self.elab.goals_relied_on(test.def);
        // A `?` in code isn't assumed: a run that reaches it stops (D3777).
        goals.retain(|id| !self.elab.is_data_goal(*id));
        self.goal_places(&goals)
    }

    /// What `test`'s result is cached under: its content `hash`, and, if it
    /// relies on open goals, their hashes too. A test's hash covers the
    /// theorems it uses by their statements alone (`hash::interface_hash`),
    /// so it doesn't move when a proof the test uses gains or loses a `?`;
    /// but such a test runs differently ([`Session::run_relying`]), so the
    /// goals it relies on, found by walking bodies, are part of the key
    /// (docs/proposals/sealed-theorems.md §3.8). For a test that relies on
    /// none, the key is its hash.
    fn result_key(
        &self,
        test: &stitchwort_elab::TestDecl,
        hash: stitchwort_core::hash::ContentHash,
    ) -> stitchwort_core::hash::ContentHash {
        let goals = self.elab.goals_relied_on(test.def);
        if goals.is_empty() {
            return hash;
        }
        let g = &self.elab.ev();
        let mut key = blake3::Hasher::new();
        key.update(b"relying");
        key.update(&hash.0);
        for goal in goals {
            let goal = def_hash(g, goal).ok().flatten().map_or([0; 32], |h| h.0);
            key.update(&goal);
        }
        stitchwort_core::hash::ContentHash(*key.finalize().as_bytes())
    }

    /// Runs every test of the program loaded so far, using cached results
    /// where possible. The core's and the library's tests aren't the
    /// program's (docs/proposals/std-library.md §4.7): see
    /// [`Session::run_library_tests`].
    pub fn run_tests(&self, cache: &Cache) -> Vec<TestResult> {
        self.run_selected(cache, &|test| !test.library, Runner::Reference)
    }

    /// Lists the program's tests with the results the cache has, running
    /// none: the others are [`TestResult::not_run`]. A cached result is the
    /// one [`Session::run_tests_fast`] would reuse.
    pub fn list_tests_fast(&self, cache: &Cache) -> Vec<TestResult> {
        self.run_selected(cache, &|test| !test.library, Runner::CacheOnly)
    }

    /// [`Session::run_tests`], for only the tests `keep` keeps.
    pub fn run_tests_where(
        &self,
        cache: &Cache,
        keep: impl Fn(&stitchwort_elab::TestDecl) -> bool,
    ) -> Vec<TestResult> {
        self.run_selected(
            cache,
            &|test| !test.library && keep(test),
            Runner::Reference,
        )
    }

    /// [`Session::run_tests`], on the machine of `stitchwort-rt`
    /// (docs/proposals/fast-runtime.md) where it can: a test it can't lower
    /// or finish runs on the reference evaluator, which also still explains
    /// a failure (SW-412).
    pub fn run_tests_fast(&self, cache: &Cache) -> Vec<TestResult> {
        self.run_selected(cache, &|test| !test.library, Runner::Machine)
    }

    /// [`Session::run_tests_fast`], for only the tests `keep` keeps.
    pub fn run_tests_fast_where(
        &self,
        cache: &Cache,
        keep: impl Fn(&stitchwort_elab::TestDecl) -> bool,
    ) -> Vec<TestResult> {
        self.run_selected(cache, &|test| !test.library && keep(test), Runner::Machine)
    }

    /// [`Session::run_tests_fast_where`], as native code where it can
    /// (`stitchwort test --native`): compiled by `native`, with a test it
    /// can't run going to the machine, and from there to the reference
    /// evaluator, as before. Results are cached under native code's own key,
    /// since its deeper recursion limit means an outcome at the limit can
    /// differ from the machine's.
    pub fn run_tests_native_where(
        &self,
        cache: &Cache,
        keep: impl Fn(&stitchwort_elab::TestDecl) -> bool,
        native: &dyn NativeTests,
    ) -> Vec<TestResult> {
        self.run_selected(
            cache,
            &|test| !test.library && keep(test),
            Runner::Native(native),
        )
    }

    /// Runs the tests of the core and of the library files loaded (all of
    /// them, in [`Session::with_library_tests`]).
    pub fn run_library_tests(&self, cache: &Cache) -> Vec<TestResult> {
        self.run_selected(cache, &|test| test.library, Runner::Reference)
    }

    /// [`Session::run_library_tests`], for only the tests `keep` keeps.
    pub fn run_library_tests_where(
        &self,
        cache: &Cache,
        keep: impl Fn(&stitchwort_elab::TestDecl) -> bool,
    ) -> Vec<TestResult> {
        self.run_selected(cache, &|test| test.library && keep(test), Runner::Reference)
    }

    /// [`Session::run_library_tests_where`], on the machine where it can,
    /// as [`Session::run_tests_fast_where`] runs a program's.
    pub fn run_library_tests_fast_where(
        &self,
        cache: &Cache,
        keep: impl Fn(&stitchwort_elab::TestDecl) -> bool,
    ) -> Vec<TestResult> {
        self.run_selected(cache, &|test| test.library && keep(test), Runner::Machine)
    }

    /// [`Session::run_library_tests_where`], as native code where it can,
    /// as [`Session::run_tests_native_where`] runs a program's.
    pub fn run_library_tests_native_where(
        &self,
        cache: &Cache,
        keep: impl Fn(&stitchwort_elab::TestDecl) -> bool,
        native: &dyn NativeTests,
    ) -> Vec<TestResult> {
        self.run_selected(
            cache,
            &|test| test.library && keep(test),
            Runner::Native(native),
        )
    }

    /// The tests `selected` that `cache` has no result for, lowered together
    /// for the machine, if they can be, with those tests. One that can't be
    /// lowered with the others is left out (and runs on the reference
    /// evaluator).
    fn lower_tests(
        &self,
        cache: &Cache,
        selected: &Selection,
        modes: &str,
    ) -> Option<(TestMachine, Vec<stitchwort_core::DefId>)> {
        let g = &self.elab.ev();
        let wanted: Vec<stitchwort_core::DefId> = self
            .elab
            .tests()
            .iter()
            .filter(|test| selected(test) && self.unfinished_message_if_unfinished(test).is_none())
            // Run on the reference evaluator, which notes a transport on an
            // erased proof ([`Session::run_relying`]).
            .filter(|test| !self.elab.relies_on_goal(test.def))
            .filter(|test| {
                let _op = g.machine.budget.operation(self.elab.options.limits);
                match def_hash(g, test.def) {
                    Ok(Some(hash)) => cache
                        .get(
                            &Cache::unit(&test.namespace, &test.name),
                            &self.result_key(test, hash),
                            modes,
                        )
                        .is_none(),
                    _ => false,
                }
            })
            .map(|test| test.def)
            .collect();
        if wanted.is_empty() {
            return None;
        }
        let lower = |ids: &[stitchwort_core::DefId]| {
            stitchwort_rt::lower_definitions(g, self.elab.options.limits, ids).ok()
        };
        // Together, so what they share is lowered once; one at a time only
        // if some test can't be lowered.
        let program = lower(&wanted).or_else(|| {
            let lowerable: Vec<_> = wanted
                .iter()
                .copied()
                .filter(|id| lower(&[*id]).is_some())
                .collect();
            lower(&lowerable)
        })?;
        Some((TestMachine { program }, wanted))
    }

    fn run_selected(&self, cache: &Cache, selected: &Selection, runner: Runner) -> Vec<TestResult> {
        let g = &self.elab.ev();
        // A result is kept per runner: the two are only differentially
        // tested to agree (docs/proposals/fast-runtime.md).
        // Native code has its own recursion limit, deeper than the
        // machine's, so a test at the limit can differ between them.
        let modes = match runner {
            Runner::Reference => modes(g),
            Runner::Machine | Runner::CacheOnly => format!("{}m", modes(g)),
            Runner::Native(_) => format!("{}x", modes(g)),
        };
        let limits = stitchwort_rt::Limits::from_core(self.elab.options.limits);
        let (lowered, wanted) = match runner {
            Runner::Reference | Runner::CacheOnly => (None, Vec::new()),
            Runner::Machine | Runner::Native(_) => self
                .lower_tests(cache, selected, &modes)
                .map_or((None, Vec::new()), |(lowered, wanted)| {
                    (Some(lowered), wanted)
                }),
        };
        let mut native = match (runner, &lowered) {
            (Runner::Native(native), Some(lowered)) => {
                lowered.compile_native(native, &wanted, limits)
            }
            _ => None,
        };
        // Made when a test first needs it: with native code, perhaps never.
        let mut machine: Option<stitchwort_rt::Machine> = None;
        let (mut ran_natively, mut not_natively) = (0usize, 0usize);
        let results = self
            .elab
            .tests()
            .iter()
            .filter(|test| selected(test))
            .map(|test| {
                // Each test is one operation, with its own resource limits:
                // hashing it, then running it unless its result is cached.
                let _op = g.machine.budget.operation(self.elab.options.limits);
                let without_a_run = |outcome, unfinished| TestResult {
                    name: test.name.clone(),
                    namespace: test.namespace.clone(),
                    outcome,
                    cached: false,
                    hash: None,
                    detail: None,
                    unfinished,
                    assuming: Vec::new(),
                    not_run: false,
                    relying_steps: 0,
                    stopped: None,
                };
                if let Some(why) = self.unfinished_message_if_unfinished(test) {
                    return without_a_run(Outcome::Failed, Some(why));
                }
                let hash = match def_hash(g, test.def) {
                    Ok(Some(hash)) => hash,
                    // It mentions what was generated for a definition that
                    // was refused afterwards.
                    Ok(None) => {
                        let why = "it uses a declaration that has an error".to_string();
                        return without_a_run(Outcome::Failed, Some(why));
                    }
                    Err(e) => return without_a_run(Outcome::OutOfResources(e), None),
                };
                let unit = Cache::unit(&test.namespace, &test.name);
                let key = self.result_key(test, hash);
                if let Some(outcome) = cache.get(&unit, &key, &modes) {
                    let message = match outcome {
                        Outcome::Failed => cache.message(&unit, &key, &modes),
                        _ => None,
                    };
                    return TestResult {
                        name: test.name.clone(),
                        namespace: test.namespace.clone(),
                        outcome,
                        cached: true,
                        hash: Some(hash),
                        detail: self.explain(test, outcome, message.as_deref()),
                        unfinished: None,
                        assuming: self.test_assuming(test),
                        not_run: false,
                        relying_steps: 0,
                        stopped: message.map(failed_with),
                    };
                }
                if matches!(runner, Runner::CacheOnly) {
                    return TestResult {
                        name: test.name.clone(),
                        namespace: test.namespace.clone(),
                        outcome: Outcome::Failed,
                        cached: false,
                        hash: Some(hash),
                        detail: None,
                        unfinished: None,
                        assuming: Vec::new(),
                        not_run: true,
                        relying_steps: 0,
                        stopped: None,
                    };
                }
                // A test that runs partial code is a `Delay` (D1183), and
                // one that may fail a `Result` (D4044). Out of resources, it
                // can't be told, and a guess would run a partial test as
                // total.
                let kind = self
                    .elab
                    .is_partial(test.def)
                    .and_then(|partial| Ok((partial, self.elab.test_may_fail(test.def)?)));
                let (partial, may_fail) = match kind {
                    Ok(kind) => kind,
                    Err(why) => {
                        return TestResult {
                            name: test.name.clone(),
                            namespace: test.namespace.clone(),
                            outcome: Outcome::OutOfResources(why),
                            cached: false,
                            hash: Some(hash),
                            detail: None,
                            unfinished: None,
                            assuming: Vec::new(),
                            not_run: false,
                            relying_steps: 0,
                            stopped: None,
                        };
                    }
                };
                if self.elab.relies_on_goal(test.def) {
                    let before = g.machine.budget.total_work();
                    let ran = self.run_relying(test, partial, may_fail);
                    let relying_steps = match runner {
                        Runner::Reference => 0,
                        _ => g.machine.budget.total_work() - before,
                    };
                    let (outcome, message) = match ran {
                        Ok(ran) => ran,
                        Err(why) => {
                            let (unfinished, stopped) = match why {
                                NoOutcome::NotRun(why) => (Some(why), None),
                                NoOutcome::Stopped(why) => (None, Some(why)),
                            };
                            return TestResult {
                                name: test.name.clone(),
                                namespace: test.namespace.clone(),
                                outcome: Outcome::Failed,
                                cached: false,
                                hash: None,
                                detail: None,
                                unfinished,
                                assuming: Vec::new(),
                                not_run: false,
                                relying_steps: 0,
                                stopped,
                            };
                        }
                    };
                    cache.verify_result(test, &key, &modes, outcome);
                    cache.put(&unit, &key, &modes, outcome, message.as_deref());
                    return TestResult {
                        name: test.name.clone(),
                        namespace: test.namespace.clone(),
                        outcome,
                        cached: false,
                        hash: Some(hash),
                        detail: self.explain(test, outcome, message.as_deref()),
                        unfinished: None,
                        assuming: self.test_assuming(test),
                        not_run: false,
                        relying_steps,
                        stopped: message.map(failed_with),
                    };
                }
                stitchwort_rt::reset_array_copies();
                let on_native = match (&lowered, &mut native) {
                    (Some(lowered), Some(native)) => {
                        match native.run(lowered, test.def, partial.then_some(limits), may_fail) {
                            Ok(outcome) => {
                                ran_natively += 1;
                                Some(outcome)
                            }
                            Err(why) => {
                                not_natively += 1;
                                if let Runner::Native(n) = runner {
                                    n.note(&format!(
                                        "native: test \"{}\" runs on the machine: {why}",
                                        test.name
                                    ));
                                }
                                None
                            }
                        }
                    }
                    _ => None,
                };
                let ran_native = on_native.is_some();
                let on_machine = on_native.or_else(|| {
                    let lowered = lowered.as_ref()?;
                    let machine = machine.get_or_insert_with(|| {
                        stitchwort_rt::Machine::new(&lowered.program, limits)
                    });
                    lowered.run(machine, test.def, partial.then_some(limits), may_fail)
                });
                let (outcome, message) = on_machine
                    .unwrap_or_else(|| self.run_on_reference(test.def, partial, may_fail));
                // Per test, so the note says which test shares an array.
                let note = match (&machine, &native) {
                    (_, Some(native)) if ran_native => {
                        stitchwort_rt::run::copy_note(&native.executor)
                    }
                    (Some(machine), _) => stitchwort_rt::run::copy_note(machine),
                    _ => stitchwort_rt::array_copy_note(
                        stitchwort_rt::array_copies(),
                        &stitchwort_rt::array_copy_sites(),
                        &stitchwort_rt::array_copy_natives(),
                        |_| None,
                    ),
                };
                if let Some(note) = note {
                    eprintln!("test \"{}\": {note}", test.name);
                }
                cache.verify_result(test, &key, &modes, outcome);
                cache.put(&unit, &key, &modes, outcome, message.as_deref());
                TestResult {
                    name: test.name.clone(),
                    namespace: test.namespace.clone(),
                    outcome,
                    cached: false,
                    hash: Some(hash),
                    detail: self.explain(test, outcome, message.as_deref()),
                    unfinished: None,
                    assuming: Vec::new(),
                    not_run: false,
                    relying_steps: 0,
                    stopped: message.map(failed_with),
                }
            })
            .collect();
        if let Runner::Native(native) = runner
            && ran_natively + not_natively > 0
        {
            native.note(&format!(
                "native: {ran_natively} test(s) ran natively, {not_natively} on the machine"
            ));
        }
        results
    }

    /// Why `test` failed, as [`Session::failure`] tells it, unless it
    /// failed with `Fail` or `Abort` (with `message`, D4044): then the
    /// message says why, and the sides would only repeat it.
    fn explain(
        &self,
        test: &stitchwort_elab::TestDecl,
        outcome: Outcome,
        message: Option<&str>,
    ) -> Option<crate::driver::Failure> {
        match message {
            Some(_) => None,
            None => self.failure(test, outcome),
        }
    }

    /// The value of the test `def` on the reference evaluator.
    fn reference_value(
        &self,
        def: stitchwort_core::DefId,
        partial: bool,
    ) -> Result<Value, ResourceError> {
        let g = &self.elab.ev();
        if partial {
            self.run_partial(&Term::Def(def))
        } else {
            // Proofs and types aren't computed (`erase.rs`).
            let _erasing = g.machine.erasure.running();
            eval(g, &[], &Term::Def(def)).and_then(|v| force(g, v))
        }
    }

    /// The outcome of the test `def` on the reference evaluator.
    fn run_on_reference(&self, def: stitchwort_core::DefId, partial: bool, may_fail: bool) -> Ran {
        match self
            .reference_value(def, partial)
            .and_then(|value| self.read_reference(value, may_fail))
        {
            Ok(Some(ran)) => ran,
            Ok(None) => (Outcome::Failed, None),
            Err(e) => (Outcome::OutOfResources(e), None),
        }
    }

    /// The outcome a test's value on the reference evaluator says: a
    /// `Bool`, or for a test that may fail, a `Result Bool Text`; `None` if
    /// it isn't one of those (stuck).
    fn read_reference(&self, value: Value, may_fail: bool) -> Result<Option<Ran>, ResourceError> {
        let g = &self.elab.ev();
        // `Bool` is `False | True`: constructor 1 is `True`.
        let truth = |v: Value| match v {
            Value::Ctor(_, tag @ (0 | 1), _) => Some(if tag == 1 {
                Outcome::Passed
            } else {
                Outcome::Failed
            }),
            _ => None,
        };
        if !may_fail {
            return Ok(truth(value).map(|o| (o, None)));
        }
        Ok(match value {
            Value::Ctor(_, 0, fields) => truth(force(g, fields[0].clone())?).map(|o| (o, None)),
            Value::Ctor(_, 1, fields) => Some((
                Outcome::Failed,
                Some(crate::run::text_to_string(g, &fields[0])?),
            )),
            _ => None,
        })
    }

    /// The outcome of `test`, which relies on gaps that are proofs, or why
    /// it has none. Erasure is sound only for true proofs, and a gap's
    /// statement may be false: then `J` on it takes its base as if it held,
    /// casting a value to the wrong type, and the run may compute nonsense
    /// or crash the evaluator. So it runs on the reference evaluator, which
    /// notes every transport on an erased proof, and a run with one gives no
    /// result, as does a crash, or a result that isn't a `Bool` (stuck on a
    /// `case` of an erased proof of an empty type). The note can't say which proof it was, so a
    /// test that also transports along a true proof isn't run either.
    /// A run that reaches an open goal standing for data stops there and
    /// fails, naming it (D3777).
    fn run_relying(
        &self,
        test: &stitchwort_elab::TestDecl,
        partial: bool,
        may_fail: bool,
    ) -> Result<Ran, NoOutcome> {
        let g = &self.elab.ev();
        g.machine.erasure.take_transported();
        let run = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            self.reference_value(test.def, partial)
                .and_then(|value| Ok((self.read_reference(value.clone(), may_fail)?, value)))
        }));
        let transported = g.machine.erasure.take_transported();
        let gaps = crate::reliance::describe_goals(&self.test_assuming(test), true);
        let not_run = |why: String| Err(NoOutcome::NotRun(why));
        match run {
            Ok(Ok((Some(ran), _))) if !transported => Ok(ran),
            Ok(Err(ResourceError::Unreachable)) if !transported => {
                match g.machine.erasure.reached() {
                    Some(id) if self.elab.is_data_goal(id) => {
                        Err(NoOutcome::Stopped(self.reached_goal(id)))
                    }
                    // An impossible branch, or a `case` on an erased proof
                    // of an empty type: only a false proof gets there.
                    _ => not_run(format!(
                        "no result: it reached a branch that can't be reached, as if on a proof \
                         that can't exist, and it relies on {gaps}"
                    )),
                }
            }
            Ok(Err(e)) if !transported => Ok((Outcome::OutOfResources(e), None)),
            // Not a `Bool`: a `case` on an erased proof of an empty type
            // has no branch to take, so the run is stuck there.
            Ok(Ok(_)) if !transported => not_run(format!(
                "no result: it got stuck, as if on a proof that can't exist, and it relies on {gaps}"
            )),
            _ if transported => not_run(format!("it computes with a proof, and relies on {gaps}")),
            _ => not_run(format!(
                "no result: the evaluator stopped with an internal error, and it relies on {gaps}"
            )),
        }
    }

    /// What a run that stopped at open goal `id`, a `?` standing for data,
    /// reached: "reached `?` at a.sw:3:10 (`half` isn't written yet)".
    pub fn reached_goal(&self, id: stitchwort_core::DefId) -> String {
        let place = self.goal_place(id);
        format!(
            "reached `?` at {} (`{}` isn't written yet)",
            place.place(),
            place.short()
        )
    }

    /// Steps `term`, a partial computation that performs nothing (a test
    /// that runs partial code, D1183), to its result, as [`Session::run_main`]
    /// steps `main`: each stretch between two ticks is one operation, with
    /// its own resource limits, and there's no tick limit.
    pub(crate) fn run_partial(&self, term: &Term) -> Result<Value, ResourceError> {
        let value = self.run_partial_within(term, usize::MAX)?;
        Ok(value.expect("no run takes `usize::MAX` ticks"))
    }

    /// [`Session::run_partial`], giving up (`None`) after `ticks` ticks.
    pub(crate) fn run_partial_within(
        &self,
        term: &Term,
        ticks: usize,
    ) -> Result<Option<Value>, ResourceError> {
        let g = &self.elab.ev();
        let _erasing = g.machine.erasure.running();
        let mut machine = {
            let _op = g.machine.budget.operation(self.elab.options.limits);
            Machine::start(g, force(g, eval(g, &[], term)?)?)
        };
        for _ in 0..ticks {
            let _op = g.machine.budget.operation(self.elab.options.limits);
            match machine.step(g)? {
                Obs::Now(v) => return force(g, v).map(Some),
                Obs::Later(rest) => machine = rest,
                Obs::Call(..) => unreachable!("a test performs nothing"),
            }
        }
        Ok(None)
    }
}

/// What a test that failed with `Fail` or `Abort` says, from `message`:
/// "failed: line 3: expected a digit" (D4044).
fn failed_with(message: String) -> String {
    format!("failed: {message}")
}
