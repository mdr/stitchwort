//! The browser playground's interface to the compiler. Each function takes the
//! editor's source text and returns a JSON string, so the page needs no
//! knowledge of the compiler's types.
//!
//! [`check`]'s answer, and any function's answer when the source doesn't
//! load, also has the program's warnings, each rendered as text:
//! `"warnings": ["…", …]`, left out when there are none; its hints (a
//! lint's suggestion, which is no warning) likewise as `"hints": ["…", …]`;
//! open goals (`?`) likewise as `"goals": ["…", …]`. (The page checks
//! before anything else, so it gets them from there.)

#[cfg(test)]
use stitchwort_test_alloc as _;

mod live;
mod lsp;
mod project;

use std::cell::RefCell;
use std::io::{self, BufRead, Read, Write};
use std::rc::Rc;
use std::sync::Arc;

use stitchwort_driver::check_cache::LibraryBundle;
use stitchwort_driver::driver::{Cache, Outcome, Session};
use stitchwort_driver::render::render;
use stitchwort_driver::run::{Main, RunError};
use stitchwort_syntax::{Diagnostic, Severity, SourceMap};
use wasm_bindgen::prelude::wasm_bindgen;

#[cfg(target_arch = "wasm32")]
#[wasm_bindgen]
extern "C" {
    #[wasm_bindgen(js_namespace = console, js_name = error)]
    fn console_error(text: &str);
}

#[cfg(stack_peak)]
#[wasm_bindgen(
    inline_js = "export function stack_peak(here, declaration) { const f = globalThis.__stackPeak; if (f) f(here, declaration); }"
)]
extern "C" {
    fn stack_peak(here: usize, declaration: &str);
}

/// Shows a panic's message in the browser's console: without a hook, the
/// WebAssembly traps and JavaScript sees only `unreachable` (SW-4855).
#[cfg(target_arch = "wasm32")]
#[wasm_bindgen(start)]
fn report_panics() {
    #[cfg(stack_peak)]
    stitchwort_syntax::stack::probe::set_peak_hook(stack_peak);
    std::panic::set_hook(Box::new(|panic| {
        let message = panic
            .payload()
            .downcast_ref::<&str>()
            .copied()
            .or_else(|| panic.payload().downcast_ref::<String>().map(String::as_str))
            .unwrap_or("panicked without a message");
        let place = panic
            .location()
            .map_or_else(|| "an unknown place".to_string(), |l| l.to_string());
        console_error(&format!("{message} (at {place})"));
    }));
}

/// The file name shown in error messages.
const FILE: &str = "playground.sw";

/// The stack this build runs on, set by `build.rs`: the resource limits are
/// sized to it.
fn stack() -> usize {
    env!("STITCHWORT_STACK")
        .parse()
        .expect("build.rs sets a number")
}

/// The limits the exported calls run with, sized to the stack guard (in
/// WebAssembly the guard is much smaller than the stack; see `build.rs`),
/// as the language server's sessions and the single-file playground sessions
/// are. Native project tests set their own: see `project.rs`.
fn session_limits() -> stitchwort_core::Limits {
    let mut l = stitchwort_core::Limits::for_stack(stack());
    l.stack = guard();
    l
}

/// The stack guard in WebAssembly: the one the page set with
/// [`set_stack_guard`], else `STITCHWORT_GUARD` (set by `build.rs`). Native
/// builds (tests) have none, and the language server's sessions there get
/// 256 KiB, which their 2 MiB test threads have room for.
fn guard() -> usize {
    GUARD
        .with(std::cell::Cell::get)
        .or_else(|| env!("STITCHWORT_GUARD").parse().ok())
        .unwrap_or(256 * 1024)
}

/// Sets the stack guard this worker's sessions run with, for an engine whose
/// stack is smaller than the build's guard assumes (`web/stack-guard.js`
/// picks it by browser). Call it once, after the module is initialised and
/// before the first session, language server or library cache is made: those
/// read it when they are created. `false`, and no change, if one has (the
/// guard is part of the check cache's keys, so the cache the page loads must
/// be the one made for the guard it sets).
#[wasm_bindgen]
pub fn set_stack_guard(bytes: usize) -> bool {
    if GUARD_READ.with(std::cell::Cell::get) {
        return false;
    }
    GUARD.with(|g| g.set(Some(bytes)));
    true
}

thread_local! {
    /// The guard [`set_stack_guard`] gave, if it was called.
    static GUARD: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
    /// Whether the language server's options have been made from the guard,
    /// which fixes it.
    static GUARD_READ: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The options of the language server's sessions in this worker, which
    /// the page's own sessions share: see [`new_session`].
    static SHARED: stitchwort_lsp::Options = lsp::options();
}

/// A session for a program or a project, made as the language server makes
/// its own (`stitchwort_lsp::library_session`), so that it replays the
/// standard library from the check cache the page loaded
/// ([`load_library_cache`]) instead of checking it again. The cache's keys
/// cover the session's modes and limits, so no caller sets them differently
/// (the native project tests in `project.rs` excepted: see `limits` there).
fn new_session() -> Session {
    SHARED.with(stitchwort_lsp::library_session)
}

/// Reads the standard library's check cache (`pkg/std.cache.gz`, decompressed by the worker; made by
/// `build_library_cache` when the page was built) for every session made
/// after it. `false` if the bytes aren't a cache this build made, or one was
/// read already: the library is then checked as before. Call after
/// `load_std`.
#[wasm_bindgen]
pub fn load_library_cache(bytes: &[u8]) -> bool {
    SHARED.with(|options| {
        LibraryBundle::decode(bytes).is_some_and(|b| options.library.set(Arc::new(b)).is_ok())
    })
}

/// How deep the WebAssembly stack has been since the last call, in bytes,
/// and how deep it was last measured, with the stack's base (the highest
/// position seen, which `task stack:wasm` measures its peak from), as
/// `[deepest, last, base]`: zeros unless
/// built with `STITCHWORT_STACK_PROBE` (see `web/stress.html`).
#[wasm_bindgen]
pub fn stack_reached() -> Vec<usize> {
    stitchwort_syntax::stack::probe::reset_peak();
    let (deepest, last) = stitchwort_syntax::stack::probe::take();
    vec![deepest, last, stitchwort_syntax::stack::probe::base()]
}

/// The resource limits programs run with:
/// `{"stack": …, "frames": …, "work": …, "size": …}`.
#[wasm_bindgen]
pub fn limits() -> String {
    let l = session_limits();
    format!(
        r#"{{"stack":{},"guarded":{},"frames":{},"work":{},"size":{}}}"#,
        stack(),
        l.stack,
        l.frames,
        l.work,
        l.size
    )
}

/// Checks a program: `{"ok": true}` or `{"ok": false, "errors": "…"}`, with
/// its warnings, if any.
#[wasm_bindgen]
pub fn check(source: &str) -> String {
    match load_shared(source) {
        Ok(session) => {
            let (goals, others) = split_goals(session.warnings.clone());
            let (hints, warnings) = split_hints(others);
            format!(
                r#"{{"ok":true{}{}{}{}}}"#,
                warnings_field(&session, &warnings),
                hints_field(&session, &hints),
                goals_field(&session, &goals),
                reliance_field(&session)
            )
        }
        Err(failed) => failed,
    }
}

/// Formats a file (docs/proposals/formatter.md §5.3, still the interface): `{"ok": true, "text": …}`,
/// or `{"ok": false, "errors": "…", "diagnostics": [{"severity", "code",
/// "file", "line", "column", "text"}, …]}` when the file is refused (a lexical
/// or syntax error) or the formatter's own check failed, which leaves the
/// file unchanged. `errors` is rendered as `check`'s is.
#[wasm_bindgen]
pub fn format(source: &str) -> String {
    let mut sources = SourceMap::new();
    let file = sources.add(FILE, source);
    let diagnostics = match stitchwort_fmt::format_in(file, source) {
        Ok(formatted) => {
            return format!(r#"{{"ok":true,"text":{}}}"#, json_string(&formatted));
        }
        Err(stitchwort_fmt::Error::Refused(diagnostics)) => diagnostics,
        Err(stitchwort_fmt::Error::Internal(message)) => vec![Diagnostic::error(
            "E-FORMAT-INTERNAL",
            format!(
                "The formatter could not format this file, so it was left unchanged ({message})."
            ),
        )],
    };
    let each: Vec<String> = diagnostics
        .iter()
        .map(|d| {
            let place = d.primary_span().map(|span| {
                let text = &sources.get(span.file).text;
                let before = &text[..(span.start as usize).min(text.len())];
                let line = before.matches('\n').count() + 1;
                let column = before.rsplit('\n').next().map_or(0, |l| l.chars().count()) + 1;
                format!(
                    r#","file":{},"line":{line},"column":{column}"#,
                    json_string(FILE)
                )
            });
            format!(
                r#"{{"severity":"error","code":{}{},"text":{}}}"#,
                json_string(d.code),
                place.unwrap_or_default(),
                json_string(&render(&sources, d, false))
            )
        })
        .collect();
    let rendered: String = diagnostics
        .iter()
        .map(|d| render(&sources, d, false))
        .collect();
    format!(
        r#"{{"ok":false,"errors":{},"diagnostics":[{}]}}"#,
        json_string(&rendered),
        each.join(",")
    )
}

/// The fingerprint of the sources this bundle was built from
/// (`stitchwort_driver::driver::SOURCE_FINGERPRINT`): tests that run the
/// bundle compare it with their own, to tell a stale `web/pkg`.
#[doc(hidden)]
#[wasm_bindgen]
pub fn source_fingerprint() -> String {
    stitchwort_driver::driver::SOURCE_FINGERPRINT.to_string()
}

/// `Float`'s kernel gate (docs/proposals/float.md §3.4) on this build's
/// kernel, with natives on and with the float natives off: for the test that
/// runs it on the WebAssembly kernel (web/tests/float-wasm.mjs). One line
/// per check, `PASS|FAIL [mode] name: detail`.
#[doc(hidden)]
#[wasm_bindgen]
pub fn float_gate() -> String {
    use stitchwort_driver::float_gate::{Mode, run};
    run(&[Mode::NativesOn, Mode::FloatNativesOff], session_limits())
        .iter()
        .map(|c| {
            format!(
                "{} [{}] {}: {}\n",
                if c.passed { "PASS" } else { "FAIL" },
                c.mode.name(),
                c.name,
                c.detail
            )
        })
        .collect()
}

/// Gives the compiler the standard library, as `web/bundle-std.sh` writes it
/// (`pkg/std.bundle`): call once after initialising, before any other call.
#[wasm_bindgen]
pub fn load_std(bundle: &[u8]) -> Result<(), String> {
    stitchwort_driver::nav::use_std_bundle(bundle)
}

/// The text of a library file, by the `std` value of a file of
/// the index (`List/Toolkit.sw`; `core/Int.sw` is a file of the core): empty if there's
/// none.
#[wasm_bindgen]
pub fn std_source(path: &str) -> String {
    stitchwort_driver::nav::std_source(path, session_limits().stack).unwrap_or_default()
}

/// Runs a program's tests, reusing the results in `known`:
/// `{"ok": true, "tests": [{"name": …, "passed": …, "outcome": …, "cached": …,
/// "line": …, "detail": {"op": …, "left": …, "right": …}}],
/// "added": "…"}` (`line` is where the test is declared, from 1), where the outcome is `passed`, `failed` (a test that reaches
/// an unfinished `?` also has a `why`), or what the test
/// ran out of. `known` is one `KEY passed` or `KEY failed` per line, a
/// failure perhaps followed by a space and its message (a test that failed
/// with `Fail`, D4044), with `\` and line breaks written `\\` and `\n`;
/// malformed lines are ignored; `added` is the results that weren't cached,
/// in the same format (empty if none). With `run` false nothing is
/// evaluated: a test without a cached result has `"notRun": true` (so does
/// one that can't run for an error or a `?`) and its outcome means nothing.
#[wasm_bindgen]
pub fn test(source: &str, known: &str, run: bool) -> String {
    let session = match load_shared(source) {
        Ok(session) => session,
        // The errors, with the results of the tests that don't use what has
        // them (`ok` stays false).
        Err(failed) => {
            let (session, _) = load_keeping(source);
            let tests = session.elab.tests().len() + session.elab.broken_tests().len();
            return match failed.strip_suffix('}') {
                Some(errors) if tests > 0 => {
                    format!("{errors},{}}}", test_fields(&session, known, None, run))
                }
                _ => failed,
            };
        }
    };
    test_answer(&session, known, None, run)
}

/// [`test`]'s answer for a loaded session; for a project (`Some(its name)`)
/// each result also has its `namespace` and the `file` it is in.
fn test_answer(session: &Session, known: &str, project: Option<&str>, run: bool) -> String {
    format!(
        r#"{{"ok":true,{}}}"#,
        test_fields(session, known, project, run)
    )
}

/// `"tests": […], "added": "…"`, the part of [`test_answer`] that is the
/// results.
fn test_fields(session: &Session, known: &str, project: Option<&str>, run: bool) -> String {
    let cache = Cache::memory(known_results(known).map(|(key, outcome, _)| (key, outcome)))
        .with_messages(known_results(known).filter_map(|(key, _, message)| Some((key, message?))));
    let results = if run {
        session.run_tests_fast(&cache)
    } else {
        session.list_tests_fast(&cache)
    };
    let mut results = session.with_broken_tests(results, |_| true);
    if !run {
        // Not run, so not yet known to fail.
        for r in results.iter_mut().filter(|r| r.unfinished.is_some()) {
            r.not_run = true;
        }
    }
    let tests: Vec<String> = results
        .iter()
        .map(|r| {
            let outcome = match r.outcome {
                Outcome::Passed => "passed".to_string(),
                Outcome::Failed => "failed".to_string(),
                Outcome::OutOfResources(e) => format!("no result: {e}"),
            };
            let namespace = if project.is_some() {
                format!(r#","namespace":{}"#, json_string(&r.namespace))
            } else {
                String::new()
            };
            // Where the test is declared: its line, and in a project its file.
            let place = match session.test_place(&r.namespace, &r.name) {
                Some((file, line)) => match project {
                    Some(project) => format!(
                        r#","file":{},"line":{line}"#,
                        json_string(project::project_path(project, &file))
                    ),
                    None => format!(r#","line":{line}"#),
                },
                None => String::new(),
            };
            let detail = failure_json(r.detail.as_ref());
            let detail = match r.unfinished.as_ref().or(r.stopped.as_ref()) {
                Some(why) => format!(r#","why":{}{detail}"#, json_string(why)),
                None => detail,
            };
            format!(
                r#"{{"name":{}{namespace}{place},"passed":{},"outcome":{},"cached":{},"notRun":{}{detail}}}"#,
                json_string(&r.name),
                r.outcome == Outcome::Passed,
                json_string(&outcome),
                r.cached,
                r.not_run
            )
        })
        .collect();
    let messages = cache.added_messages();
    let added: String = cache
        .added()
        .iter()
        .map(|(key, outcome)| {
            let outcome = match outcome {
                Outcome::Passed => "passed",
                Outcome::Failed => "failed",
                Outcome::OutOfResources(_) => return String::new(),
            };
            match messages.iter().find(|(k, _)| k == key).map(|(_, m)| m) {
                Some(message) => {
                    let message = message.replace('\\', "\\\\").replace('\n', "\\n");
                    format!("{key} {outcome} {message}\n")
                }
                None => format!("{key} {outcome}\n"),
            }
        })
        .collect();
    format!(
        r#""tests":[{}],"added":{}"#,
        tests.join(","),
        json_string(&added)
    )
}

/// The cached results in `known`, one `KEY passed` or `KEY failed` per line,
/// with a failure's message, if it has one, after it ([`test`]).
fn known_results(known: &str) -> impl Iterator<Item = (String, Outcome, Option<String>)> + '_ {
    known.lines().filter_map(|line| {
        // A key has no spaces.
        let (key, rest) = line.split_once(' ')?;
        let (outcome, message) = match rest.split_once(' ') {
            Some((outcome, message)) => (outcome, Some(unescape_line(message))),
            None => (rest, None),
        };
        let outcome = match (outcome, &message) {
            ("passed", None) => Outcome::Passed,
            ("failed", _) => Outcome::Failed,
            _ => return None,
        };
        Some((key.to_string(), outcome, message))
    })
}

/// A message as a line of `known` writes it, with `\\` and `\n` read back.
fn unescape_line(text: &str) -> String {
    let mut out = String::new();
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next() {
            Some('n') => out.push('\n'),
            Some(other) => out.push(other),
            None => {}
        }
    }
    out
}

/// Evaluates an expression in the context of a program:
/// `{"ok": true, "value": "…", "type": "…"}`, with a `"note": "…"` for a value
/// that isn't whole.
///
/// `imports` is the `import` lines entered so far (the Evaluate tab keeps
/// them, as the REPL does); `expr` may be empty to only check them.
#[wasm_bindgen]
pub fn evaluate(source: &str, imports: &str, expr: &str) -> String {
    let mut session = match load(source) {
        Ok(session) => session,
        Err(failed) => return failed,
    };
    evaluate_in(&mut session, imports, expr)
}

/// The answer to [`evaluate`] once the program is loaded.
fn evaluate_in(session: &mut Session, imports: &str, expr: &str) -> String {
    if !imports.trim().is_empty() {
        let diagnostics = session.add_imports("imports", imports);
        let errors: Vec<Diagnostic> = diagnostics
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .collect();
        if !errors.is_empty() {
            return failure_in(session, &errors);
        }
    }
    let expr = expr.trim();
    if expr.is_empty() {
        return r#"{"ok":true,"value":"","type":""}"#.to_string();
    }
    // `:t expr` is the CLI REPL's type-only form: the expression as typed,
    // then its type, which the Evaluate tab shows as `expr: type`.
    if let Some(type_only) = expr.strip_prefix(":t ") {
        let type_only = type_only.trim();
        let result = session
            .parse_expression("expression", type_only)
            .and_then(|e| session.elab.infer_expr(&e));
        return match result {
            Ok((_, ty)) => format!(
                r#"{{"ok":true,"value":{},"type":{}}}"#,
                json_string(type_only),
                json_string(&session.elab.show(&ty))
            ),
            Err(error) => failure_in(session, &[session.naming_goals(error)]),
        };
    }
    let result = session
        .parse_expression("expression", expr)
        .and_then(|e| session.elab.evaluate_expr(&e));
    match result {
        Ok(evaluated) => {
            let note = evaluated.note();
            format!(
                r#"{{"ok":true,"value":{},"type":{}{}}}"#,
                json_string(&evaluated.value),
                json_string(&evaluated.ty),
                note.map_or_else(String::new, |n| format!(r#","note":{}"#, json_string(&n)))
            )
        }
        Err(error) => failure_in(session, &[session.naming_goals(error)]),
    }
}

/// Extracts a program's exports: `{"ok": true, "js": "…", "dts": "…"}`.
#[wasm_bindgen]
pub fn extract(source: &str) -> String {
    let session = match load_shared(source) {
        Ok(session) => session,
        Err(failed) => return failed,
    };
    match session.extract() {
        Ok(output) => format!(
            r#"{{"ok":true,"js":{},"dts":{}}}"#,
            json_string(&output.js),
            json_string(&output.dts)
        ),
        Err(error) => failure_in(&session, &[error]),
    }
}

/// How many times a run may ask for a line after its input has run out
/// (`readLine` giving `None`). Printing is bounded by the output cap, and
/// reading lines by the input, so this bounds how many operations a run
/// performs: a program that keeps reading at the end of its input stops at
/// once with `E-INPUT`, rather than when the page's timeout stops it.
pub const MAX_READS_PAST_END: usize = 10_000;

/// Runs a program's `main`, as `stitchwort run` does, with `input` as its
/// input: `readLine` gives its lines, then `None`. Returns `{"ok": true,
/// "output": "…"}`, or `{"ok": false, "errors": "…", "output": "…"}` with
/// what was printed before the error. Each step between operations has the
/// same resource limits as a test, and the program is stopped with
/// `E-OUTPUT` once it tries to print more than `max_output` bytes, or with
/// `E-INPUT` once it has read past the end of its input more than
/// [`MAX_READS_PAST_END`] times.
#[wasm_bindgen]
pub fn run(source: &str, input: &str, max_output: usize) -> String {
    let session = match load(source) {
        Ok(session) => session,
        Err(failed) => return failed,
    };
    run_loaded(session, input, max_output, MAX_READS_PAST_END)
}

/// [`run`], in a session that's already loaded.
fn run_loaded(session: Session, input: &str, max_output: usize, max_past_end: usize) -> String {
    let mut bytes = Vec::new();
    let ran = run_in(session, input, max_output, max_past_end, &mut |b| {
        bytes.extend_from_slice(b)
    });
    // The cap can cut a character in two.
    let printed = json_string(&String::from_utf8_lossy(&bytes));
    match ran {
        Err(errors) => failure(&errors),
        Ok(Ok(())) => format!(r#"{{"ok":true,"output":{printed}}}"#),
        Ok(Err(errors)) => format!(
            r#"{{"ok":false,"errors":{},"output":{printed}}}"#,
            json_string(&errors)
        ),
    }
}

#[wasm_bindgen]
extern "C" {
    /// Where [`run_streaming`] sends a program's output as it's printed: a
    /// JavaScript object with a `write(text)` method.
    pub type OutputSink;

    #[wasm_bindgen(method)]
    fn write(this: &OutputSink, text: &str);
}

/// [`run`], but sending the output to `sink` as it's printed, a `print` at a
/// time, so that a run that's stopped still shows what it printed. Returns
/// `{"ok": true, "ran": true}`, `{"ok": false, "errors": "…", "ran": true}`
/// for an error once `main` had started, or `{"ok": false, "errors": "…"}`.
#[wasm_bindgen]
pub fn run_streaming(source: &str, input: &str, max_output: usize, sink: &OutputSink) -> String {
    let session = match load(source) {
        Ok(session) => session,
        Err(failed) => return failed,
    };
    let ran = run_by_line(
        session,
        input,
        max_output,
        MAX_READS_PAST_END,
        &mut |text| sink.write(text),
    );
    match ran {
        Err(errors) => failure(&errors),
        Ok(Ok(())) => r#"{"ok":true,"ran":true}"#.into(),
        Ok(Err(errors)) => format!(
            r#"{{"ok":false,"errors":{},"ran":true}}"#,
            json_string(&errors)
        ),
    }
}

/// [`run_in`], passing on the output a line at a time. Each `print` writes
/// its text, then a line ending, so each line is one `print`. A write is only
/// cut short at the cap; then the last piece ends with U+FFFD if the cut went
/// through a character, as in [`run`].
fn run_by_line(
    session: Session,
    input: &str,
    max_output: usize,
    max_past_end: usize,
    print: &mut dyn FnMut(&str),
) -> Ran {
    run_by_line_of(session, None, input, max_output, max_past_end, print)
}

/// [`run_by_line`] for `main` if given, else the loaded program's own.
fn run_by_line_of(
    session: Session,
    main: Option<Main>,
    input: &str,
    max_output: usize,
    max_past_end: usize,
    print: &mut dyn FnMut(&str),
) -> Ran {
    let mut line = Vec::new();
    let mut by_line = |b: &[u8]| {
        line.extend_from_slice(b);
        if b.ends_with(b"\n") {
            print(&String::from_utf8_lossy(&line));
            line.clear();
        }
    };
    let ran = match main {
        None => run_in(session, input, max_output, max_past_end, &mut by_line),
        Some(main) => run_main_in(
            session,
            &main,
            input,
            max_output,
            max_past_end,
            &mut by_line,
        ),
    };
    if !line.is_empty() {
        print(&String::from_utf8_lossy(&line));
    }
    ran
}

/// How a run went: `Err` with the rendered errors if `main` couldn't start,
/// otherwise `Ok` with the errors it stopped with, if any.
type Ran = Result<Result<(), String>, String>;

/// Runs `main` in a session that's already loaded, passing what it prints to
/// `print` as it's written.
fn run_in(
    mut session: Session,
    input: &str,
    max_output: usize,
    max_past_end: usize,
    print: &mut dyn FnMut(&[u8]),
) -> Ran {
    let main = match session.main() {
        Ok(main) => main,
        Err(error) => return Err(rendered(&session, &[error])),
    };
    run_main_in(session, &main, input, max_output, max_past_end, print)
}

#[cfg(target_arch = "wasm32")]
#[wasm_bindgen]
extern "C" {
    /// The browser's (or worker's) `crypto.getRandomValues`.
    #[wasm_bindgen(js_namespace = crypto, js_name = getRandomValues)]
    fn get_random_values(buffer: &mut [u8]);
}

#[cfg(target_arch = "wasm32")]
#[wasm_bindgen]
extern "C" {
    /// `Date.now`: milliseconds since the start of 1970.
    #[wasm_bindgen(js_namespace = Date, js_name = now)]
    fn date_now() -> f64;
}

/// `IO.randomSeed` takes its 64 bits from `crypto.getRandomValues`, and
/// the host operation `clock.now` the time from `Date.now`: the standard
/// library has no entropy source and no clock on this target.
#[cfg(target_arch = "wasm32")]
fn use_browser_host() {
    // A whole number of milliseconds, far below 2^53; the source is in
    // microseconds.
    stitchwort_rt::host::table::set_clock_source(|| (date_now() as u64).saturating_mul(1000));
    stitchwort_rt::host::set_random_source(|| {
        let mut bytes = [0u8; 8];
        get_random_values(&mut bytes);
        u64::from_le_bytes(bytes)
    });
}

#[cfg(not(target_arch = "wasm32"))]
fn use_browser_host() {}

/// [`run_in`] for a `main` that's already found.
fn run_main_in(
    session: Session,
    main: &Main,
    input: &str,
    max_output: usize,
    max_past_end: usize,
    print: &mut dyn FnMut(&[u8]),
) -> Ran {
    use_browser_host();
    let mut output = Capped {
        print,
        written: 0,
        max: max_output,
        full: false,
    };
    let mut input = Scripted {
        rest: input.as_bytes(),
        mid_line: false,
        past_end: 0,
        max_past_end,
    };
    let result = session.run_main_fast(main, &mut input, &mut output);
    Ok(result.map_err(|error| {
        let error = match error {
            RunError::Write(_) if output.full => Diagnostic::error(
                "E-OUTPUT",
                format!("the program printed more than {max_output} bytes, the playground's limit"),
            )
            .with_label(main.span, "while running this program"),
            RunError::Read(_) if input.past_end > max_past_end => Diagnostic::error(
                "E-INPUT",
                format!(
                    "the program read past the end of its input more than {max_past_end} times, \
                     the playground's limit"
                ),
            )
            .with_label(main.span, "while running this program")
            .with_note("`IO.readLine()` gives `None` at the end of the input"),
            // Unhandled `Fail` (D1048): shown like the CLI prints it.
            RunError::Failed(msg) => return format!("error: {msg}\n"),
            // `main` returned an `ExitStatus` that isn't 0.
            RunError::Exit(code) => return format!("exit status {code}\n"),
            // An operation std has, which this build has no body for.
            RunError::NoHostOperation { ref name }
                if stitchwort_rt::host::table::operation(name).is_some() =>
            {
                error
                    .diagnostic(main)
                    .with_note("a browser can't do this; `stitchwort run` on your own machine can")
            }
            error => error.diagnostic(main),
        };
        rendered(&session, &[error])
    }))
}

/// Output that passes on at most `max` bytes, and fails once more is
/// written.
struct Capped<'a> {
    print: &'a mut dyn FnMut(&[u8]),
    written: usize,
    max: usize,
    full: bool,
}

impl Write for Capped<'_> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let room = self.max - self.written;
        if room == 0 && !buf.is_empty() {
            self.full = true;
            return Err(io::Error::other("the output budget is used up"));
        }
        let n = room.min(buf.len());
        (self.print)(&buf[..n]);
        self.written += n;
        Ok(n)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// The input box's text, which fails once it has been read past its end
/// more than `max_past_end` times.
struct Scripted<'a> {
    rest: &'a [u8],
    /// Part of a last line without a line ending has been read, so the next
    /// look at the empty rest ends that line, rather than reading past the
    /// end.
    mid_line: bool,
    past_end: usize,
    max_past_end: usize,
}

impl Read for Scripted<'_> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.fill_buf()?.read(buf)?;
        self.consume(n);
        Ok(n)
    }
}

impl BufRead for Scripted<'_> {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        if self.rest.is_empty() {
            if self.mid_line {
                self.mid_line = false;
            } else {
                self.past_end += 1;
                if self.past_end > self.max_past_end {
                    return Err(io::Error::other("read past the end too often"));
                }
            }
        }
        Ok(self.rest)
    }

    fn consume(&mut self, n: usize) {
        self.mid_line = n > 0 && self.rest[n - 1] != b'\n';
        self.rest = &self.rest[n..];
    }
}

/// A session, or the answer for a source that doesn't load.
type Loaded = Result<Rc<Session>, String>;

// The module is single-threaded in a Web Worker, so the most recent load is
// kept per thread rather than behind a lock.
thread_local! {
    /// The most recent [`load`] result, with the source text it came from.
    static LAST_LOAD: RefCell<Option<(String, Loaded)>> = const { RefCell::new(None) };
    /// How many times [`load`] has run, for tests.
    #[cfg(test)]
    static LOADS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// A shared session with `source` loaded, or the answer for a source that
/// doesn't load: its errors, and its warnings, if any.
///
/// The page asks `check` and then `test` (or `extract`) for exactly the same
/// source when it opens or edits a program. A source checks the same way every
/// time, so the session from the first check can serve the rest. Only the
/// read-only users (`check`, `test` and `extract`) share it; `evaluate`, `run`
/// and `run_streaming` need a session of their own and call [`load`] directly.
fn load_shared(source: &str) -> Result<Rc<Session>, String> {
    LAST_LOAD.with(|last| {
        let mut last = last.borrow_mut();
        if let Some((cached_source, cached)) = last.as_ref()
            && cached_source.as_str() == source
        {
            return cached.clone();
        }
        let loaded = load(source).map(Rc::new);
        *last = Some((source.to_string(), loaded.clone()));
        loaded
    })
}

/// A session with `source` loaded, or the answer for a source that doesn't
/// load: its errors, and its warnings, if any.
fn load(source: &str) -> Result<Session, String> {
    let (session, loaded) = load_keeping(source);
    loaded.map(|()| session)
}

/// [`load`], also giving the session when the source has errors: the tests
/// that don't use a declaration with an error still run (D3523).
fn load_keeping(source: &str) -> (Session, Result<(), String>) {
    #[cfg(test)]
    LOADS.with(|loads| loads.set(loads.get() + 1));
    let mut session = new_session();
    let loaded = match session.load(FILE, source) {
        Ok(_) => Ok(()),
        Err(diagnostics) => {
            let (goals, diagnostics) = split_goals(diagnostics);
            let (warnings, errors): (Vec<_>, Vec<_>) = diagnostics
                .into_iter()
                .partition(|d| matches!(d.severity, Severity::Warning | Severity::Hint));
            let (hints, warnings) = split_hints(warnings);
            Err(format!(
                r#"{{"ok":false,"errors":{}{}{}{}{}}}"#,
                json_string(&rendered(&session, &errors)),
                warnings_field(&session, &warnings),
                hints_field(&session, &hints),
                goals_field(&session, &goals),
                reliance_field(&session)
            ))
        }
    };
    (session, loaded)
}

/// `,"warnings":["…",…]`, or nothing if there are none.
fn warnings_field(session: &Session, warnings: &[Diagnostic]) -> String {
    rendered_field("warnings", session, warnings)
}

/// `,"hints":["…",…]`, or nothing if there are none.
fn hints_field(session: &Session, hints: &[Diagnostic]) -> String {
    rendered_field("hints", session, hints)
}

pub(crate) fn rendered_field<'a>(
    name: &str,
    session: &Session,
    diagnostics: impl IntoIterator<Item = &'a Diagnostic>,
) -> String {
    let each: Vec<String> = (diagnostics.into_iter())
        .map(|d| json_string(&render(&session.sources, d, false)))
        .collect();
    if each.is_empty() {
        return String::new();
    }
    format!(r#","{name}":[{}]"#, each.join(","))
}

/// The hints among `diagnostics`, and the rest.
pub(crate) fn split_hints(diagnostics: Vec<Diagnostic>) -> (Vec<Diagnostic>, Vec<Diagnostic>) {
    diagnostics
        .into_iter()
        .partition(|d| d.severity == Severity::Hint)
}

/// The open goals (`?`) among `diagnostics`, and the rest.
pub(crate) fn split_goals(diagnostics: Vec<Diagnostic>) -> (Vec<Diagnostic>, Vec<Diagnostic>) {
    diagnostics
        .into_iter()
        .partition(|d| d.severity == Severity::Goal)
}

/// `,"goals":["…",…]`, each goal rendered as the CLI prints it, or nothing
/// if there are none (docs/proposals/lsp-goal-holes.md §6).
pub(crate) fn goals_field(session: &Session, goals: &[Diagnostic]) -> String {
    if goals.is_empty() {
        return String::new();
    }
    let each: Vec<String> = goals
        .iter()
        .map(|g| json_string(&render(&session.sources, g, false)))
        .collect();
    format!(r#","goals":[{}]"#, each.join(","))
}

/// `,"reliance":["…",…]`, the lines `check` ends with for what relies on
/// open goals and what can't be checked until one is filled, or nothing if
/// there is neither.
pub(crate) fn reliance_field(session: &Session) -> String {
    let (blocked, relying): (Vec<_>, Vec<_>) = (session.goal_marks(|_| true, str::to_string))
        .into_iter()
        .filter(|mark| mark.line.is_some())
        .partition(|mark| mark.waits.is_some());
    let blocked: Vec<(String, String)> = (blocked.into_iter())
        .filter_map(|mark| Some((mark.name, mark.waits?)))
        .collect();
    let lines = stitchwort_driver::reliance::summary_lines(relying.len(), &blocked, "");
    if lines.is_empty() {
        return String::new();
    }
    let each: Vec<String> = lines.iter().map(|line| json_string(line)).collect();
    format!(r#","reliance":[{}]"#, each.join(","))
}

fn rendered(session: &Session, errors: &[Diagnostic]) -> String {
    errors
        .iter()
        .map(|d| render(&session.sources, d, false))
        .collect()
}

fn failure(errors: &str) -> String {
    format!(r#"{{"ok":false,"errors":{}}}"#, json_string(errors))
}

fn failure_in(session: &Session, errors: &[Diagnostic]) -> String {
    failure(&rendered(session, errors))
}

/// A failed test's `detail` (the values of a comparison's sides, and where
/// they first differ), `part` (which part of the test is false, when it
/// isn't the whole) and `notes`, as the members of the test's object, each leading with
/// a comma.
fn failure_json(failure: Option<&stitchwort_driver::driver::Failure>) -> String {
    let Some(failure) = failure else {
        return String::new();
    };
    let mut out = String::new();
    if let Some(c) = &failure.comparison {
        out.push_str(&format!(
            r#","detail":{{"op":{},"left":{},"right":{}"#,
            json_string(c.op),
            json_string(&c.left),
            json_string(&c.right)
        ));
        if let Some(difference) = &c.difference {
            out.push_str(&format!(r#","difference":{}"#, json_string(difference)));
        }
        out.push('}');
    }
    if let Some(p) = &failure.part {
        out.push_str(&format!(
            r#","part":{{"text":{},"file":{},"line":{},"column":{}}}"#,
            json_string(&p.text),
            json_string(&p.file),
            p.line,
            p.column
        ));
    }
    if !failure.notes.is_empty() {
        let notes: Vec<String> = failure.notes.iter().map(|n| json_string(n)).collect();
        out.push_str(&format!(r#","notes":[{}]"#, notes.join(",")));
    }
    out
}

fn json_string(text: &str) -> String {
    let mut out = String::from('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_page_sets_the_guard_once_before_the_server_reads_it() {
        assert_eq!(guard(), 256 * 1024);
        assert!(set_stack_guard(192 * 1024));
        assert_eq!(guard(), 192 * 1024);
        assert_eq!(lsp::options().stack, 192 * 1024 + 256 * 1024);
        // Without a pause the background sweep restarts after every key (SW-4928).
        assert_eq!(
            lsp::options().sweep_quiet,
            std::time::Duration::from_millis(300)
        );
        assert!(!set_stack_guard(320 * 1024));
        assert_eq!(guard(), 192 * 1024);
    }

    #[test]
    fn serves_library_text() {
        assert!(std_source("core/Data.sw").contains("type List"));
        assert_eq!(std_source("nope.sw"), "");
    }

    #[test]
    fn reports_success_errors_tests_values_and_extracted_code() {
        assert_eq!(check("def x : Nat := 1\n"), r#"{"ok":true}"#);
        let errors = check("def x : Nat := byComputing\n");
        assert!(
            errors.starts_with(r#"{"ok":false,"errors":"[E-TYPE-MISMATCH]"#),
            "{errors}"
        );
        let tests = test("test \"one\" := True\ntest \"two\" := False\n", "", true);
        assert!(
            tests.starts_with(
                r#"{"ok":true,"tests":[{"name":"one","line":1,"passed":true,"outcome":"passed","cached":false,"notRun":false},{"name":"two","line":2,"passed":false,"outcome":"failed","cached":false,"notRun":false}],"added":""#
            ),
            "{tests}"
        );
        assert!(tests.ends_with(r#""}"#), "{tests}");
        assert_eq!(
            evaluate("def double (n : Nat) : Nat := n + n\n", "", "double 4"),
            r#"{"ok":true,"value":"8","type":"Nat"}"#
        );
        let js = extract("export def f (n : Nat) : Nat := n\n");
        assert!(js.contains(r#""js":"// Generated by stitchwort"#), "{js}");
    }

    /// A test that fails with `Fail` (D4044) says why, and the line the page
    /// keeps for it carries the message, line breaks and all, so a cached
    /// failure says it too.
    #[test]
    fn a_failure_keeps_its_message_in_the_pages_cache() {
        let source =
            "import Std (Fail)\n\ntest \"fails\" := (Fail.fail \"line 3:\\nno\": Nat) == 1\n";
        let first = test(source, "", true);
        assert!(first.contains(r#""why":"failed: line 3:\nno""#), "{first}");
        let added = first
            .rsplit_once(r#""added":""#)
            .map(|(_, added)| added.trim_end_matches("\"}"))
            .expect("an added field");
        // The JSON string's escapes are the line's, one level up.
        let added = unescape_line(added);
        assert!(added.ends_with(" failed line 3:\\nno\n"), "{added:?}");
        let again = test(source, &added, true);
        assert!(again.contains(r#""cached":true"#), "{again}");
        assert!(again.contains(r#""why":"failed: line 3:\nno""#), "{again}");
    }

    /// A test may run partial code (D1183). Only the Tests tab runs tests:
    /// checking never does, so a test that loops forever can't hang it.
    #[test]
    fn partial_tests_run_only_in_the_tests_tab() {
        let collatz = "def collatzSteps: Nat -> {Partial} Nat\n  | 0 => 0\n  | 1 => 0\n  | n => 1 + collatzSteps (if n % 2 == 0 then n / 2 else 3 * n + 1)\n\ntest \"27\" := collatzSteps 27 == 111\n";
        let tests = test(collatz, "", true);
        assert!(
            tests.starts_with(
                r#"{"ok":true,"tests":[{"name":"27","line":6,"passed":true,"outcome":"passed","cached":false,"notRun":false}]"#
            ),
            "{tests}"
        );
        let looping =
            "def spin (n: Nat): {Partial} Nat := spin (n + 1)\n\ntest \"loops\" := spin 0 == 0\n";
        assert_eq!(check(looping), r#"{"ok":true}"#);
    }

    /// A failed test says which part of it is false and what the sides of
    /// its comparison are (D601), for the Tests tab.
    #[test]
    fn a_failed_test_carries_its_part_and_the_values_of_its_sides() {
        let source = "test \"both\" := 1 + 1 == 2 && [1, 2, 4] == [1, 2, 3]\n";
        let answer = test(source, "", true);
        assert!(
            answer.contains(
                r#""detail":{"op":"==","left":"[1, 2, 4]","right":"[1, 2, 3]","difference":"first difference at [2]: 4 vs 3"},"part":{"text":"[1, 2, 4] == [1, 2, 3]","file":"#
            ),
            "{answer}"
        );
        assert!(answer.contains(r#""line":1,"column":30}"#), "{answer}");
        // No part when the comparison is the whole test.
        let whole = test("test \"plain\" := 1 + 1 == 3\n", "", true);
        assert!(
            whole.contains(r#""detail":{"op":"==","left":"2","right":"3"}"#),
            "{whole}"
        );
        assert!(!whole.contains(r#""part""#), "{whole}");
        // An `all` names the item it is false for.
        let item = test(
            "import Std (List)\n\ntest \"small\" := [1, 5].all (n => n < 3)\n",
            "",
            true,
        );
        assert!(
            item.contains(r#""notes":["the first item it is false for is `5`, at [1]""#),
            "{item}"
        );
    }

    #[test]
    fn tests_run_beside_an_error_that_they_dont_use() {
        let source = "def good: Nat := 1\ndef broken: Nat := \"x\"\n\
                      test \"fine\" := good == 1\ntest \"uses it\" := broken == 1\n";
        let answer = test(source, "", true);
        assert!(answer.starts_with(r#"{"ok":false,"errors":"#), "{answer}");
        assert!(
            answer.contains(r#""name":"fine","line":3,"passed":true,"outcome":"passed""#),
            "{answer}"
        );
        assert!(
            answer.contains(r#""name":"uses it","line":4,"passed":false,"outcome":"failed","cached":false,"notRun":false,"why":"it uses `broken`, which has an error"#),
            "{answer}"
        );
    }

    /// Forgets the remembered load and resets the [`load`] count.
    fn reset_loads() {
        LAST_LOAD.with(|last| *last.borrow_mut() = None);
        LOADS.with(|loads| loads.set(0));
    }

    /// How many times [`load`] has run on this thread.
    fn loads() -> usize {
        LOADS.with(std::cell::Cell::get)
    }

    #[test]
    fn check_then_test_answers_as_fresh_loads_do() {
        let passing = "test \"one\" := True\ntest \"two\" := False\n";
        let failing = "def x : Nat := byComputing\n";
        for source in [passing, failing] {
            reset_loads();
            let fresh_test = test(source, "", true);
            reset_loads();
            let fresh_check = check(source);
            reset_loads();
            let shared_check = check(source);
            let shared_test = test(source, "", true);
            assert_eq!(shared_check, fresh_check, "{source}");
            assert_eq!(shared_test, fresh_test, "{source}");
        }
    }

    #[test]
    fn evaluates_with_the_imports_entered_so_far() {
        assert_eq!(
            evaluate(
                "",
                "import Std (List)\nimport Std.Nat (add)",
                "List.length [add 1 2]"
            ),
            r#"{"ok":true,"value":"1","type":"Nat"}"#
        );
        assert!(evaluate("", "", "List.length [1]").contains("E-UNKNOWN-NAME"));
        assert!(evaluate("", "import Std (Nope)", "1").contains("E-IMPORT-UNKNOWN"));
        // An empty expression only checks the imports.
        assert_eq!(
            evaluate("", "import Std (List)", ""),
            r#"{"ok":true,"value":"","type":""}"#
        );
    }

    /// A value that an axiom keeps from being computed has the note that
    /// `stitchwort eval` prints (SW-9404).
    #[test]
    fn a_value_that_is_not_whole_has_a_note() {
        let source = "import Std (Eq, Nat, Quot)\n\n\
             def f (n: Nat): Nat := n\n\n\
             def g: (n: Nat) → Nat\n  | 0 => 0\n  | Succ n => Succ (g n)\n\n\
             theorem same ∀ (n: Nat): f n = g n := match n with\n  \
             | 0 => byComputing\n  | Succ n => Eq.cong Succ (same n)\n\n\
             def moved: Nat := J (_ _ => Nat) 7 (Quot.funext Nat (_ => Nat) f g same)\n";
        let answer = evaluate(source, "", "[moved]");
        assert!(
            answer.contains(r#""note":"this isn't a whole value: `J (_ _ => Nat) 7 ("#),
            "{answer}"
        );
        assert!(!evaluate(source, "", "f 2").contains("note"));
    }

    /// `:t expr` is the CLI REPL's type-only form: the expression as typed,
    /// then its type, without evaluating it.
    #[test]
    fn type_only_says_the_expression_and_its_type() {
        assert_eq!(
            evaluate("", "", ":t  1 + 2  "),
            r#"{"ok":true,"value":"1 + 2","type":"Nat"}"#
        );
    }

    #[test]
    fn a_second_source_replaces_the_remembered_one() {
        reset_loads();
        assert_eq!(check("def a : Nat := 1\n"), r#"{"ok":true}"#);
        let errors = check("def b : Nat := byComputing\n");
        assert!(
            errors.starts_with(r#"{"ok":false,"errors":"[E-TYPE-MISMATCH]"#),
            "{errors}"
        );
        assert!(!errors.contains("def a"), "{errors}");
        assert_eq!(loads(), 2);
    }

    #[test]
    fn read_only_calls_share_a_load() {
        let source = "test \"one\" := True\n";
        reset_loads();
        check(source);
        test(source, "", true);
        extract(source);
        assert_eq!(loads(), 1);

        reset_loads();
        check(source);
        check("def x : Nat := 1\n");
        assert_eq!(loads(), 2);

        reset_loads();
        evaluate(source, "", "1");
        evaluate(source, "", "1");
        assert_eq!(loads(), 2);
    }

    #[test]
    fn reuses_known_test_results_and_reports_new_ones() {
        let source = "test \"one\" := True\ntest \"two\" := False\n";
        let first = test(source, "", true);
        assert!(!first.contains(r#""cached":true"#), "{first}");
        let start = first.find(r#""added":""#).expect("added") + r#""added":""#.len();
        let end = start + first[start..].find('"').expect("the string ends");
        let added = first[start..end].replace(r#"\n"#, "\n");
        assert_eq!(added.lines().count(), 2, "{added}");
        assert!(
            added
                .lines()
                .all(|line| line.ends_with(" passed") || line.ends_with(" failed")),
            "{added}"
        );
        let second = test(source, &added, true);
        assert!(!second.contains(r#""cached":false"#), "{second}");
        assert!(second.contains(r#""added":"""#), "{second}");
        // Malformed lines are ignored.
        let third = test(source, &format!("nonsense\n{added}"), true);
        assert!(!third.contains(r#""cached":false"#), "{third}");
    }

    #[test]
    fn lists_tests_without_running_them() {
        let source = "test \"one\" := True\ntest \"two\" := False\n";
        let listed = test(source, "", false);
        assert_eq!(listed.matches(r#""notRun":true"#).count(), 2, "{listed}");
        assert!(listed.contains(r#""added":"""#), "{listed}");
        // A cached result shows, under the key running it would use.
        let ran = test(source, "", true);
        let start = ran.find(r#""added":""#).expect("added") + r#""added":""#.len();
        let end = start + ran[start..].find('"').expect("the string ends");
        let added = ran[start..end].replace(r#"\n"#, "\n");
        let listed = test(source, &added, false);
        assert_eq!(listed.matches(r#""notRun":false"#).count(), 2, "{listed}");
        assert_eq!(listed.matches(r#""cached":true"#).count(), 2, "{listed}");
    }

    #[test]
    fn reports_open_goals_apart_from_warnings_and_errors() {
        let source = "def two : Nat := 2\n\ntheorem t : two = 2 := ?\n";
        let checked = check(source);
        assert!(
            checked.starts_with(r#"{"ok":true,"goals":["[GOAL] Goal:"#),
            "{checked}"
        );
        assert!(!checked.contains("warnings"), "{checked}");
        // What relies on a goal is said beside them, and only then.
        assert!(!checked.contains("reliance"), "{checked}");
        let relied = check(&format!("{source}\ntheorem u : two = 2 := t\n"));
        assert!(
            relied.contains(
                r#""reliance":["1 declaration relies on open goals, checked assuming they hold"]"#
            ),
            "{relied}"
        );
        // With an error too, the goals still come out apart from it.
        let failed = check(&format!("{source}def bad : Nat := byComputing\n"));
        assert!(failed.contains(r#","goals":["[GOAL]"#), "{failed}");
        assert!(
            !failed.split_once(r#","goals""#).unwrap().0.contains("GOAL"),
            "{failed}"
        );
    }

    #[test]
    fn reports_warnings_apart_from_errors() {
        let warned = "def size : List a -> Nat\n  \
                      | Nil => 0\n  \
                      | Cons _ xs => Succ (size xs)\n\n\
                      def a : Type := Nat\n";
        let checked = check(warned);
        assert!(
            checked.starts_with(r#"{"ok":true,"warnings":["[W-MODULE-NAME] Warning:"#),
            "{checked}"
        );
        assert_eq!(checked.matches("[W-MODULE-NAME]").count(), 1, "{checked}");
        // With an error too, each is in its own field.
        let failed = check(&format!("{warned}def bad : Nat := byComputing\n"));
        let (errors, warnings) = failed.split_once(r#","warnings":"#).expect("warnings");
        assert!(
            errors.starts_with(r#"{"ok":false,"errors":"[E-TYPE-MISMATCH]"#),
            "{failed}"
        );
        assert!(!errors.contains("W-MODULE-NAME"), "{failed}");
        assert!(
            warnings.starts_with(r#"["[W-MODULE-NAME] Warning:"#),
            "{failed}"
        );
        // Other answers have them when the source doesn't load.
        assert!(
            test(&format!("{warned}def bad : Nat := byComputing\n"), "", true)
                .contains("[W-MODULE-NAME]")
        );
    }

    /// A lint's hint is no warning: it has a field of its own, so the page's
    /// count and list of warnings leave it out.
    #[test]
    fn reports_hints_apart_from_warnings() {
        let hinted =
            "def fstOf (o: Option Nat): Nat := match o with\n  | Some x => 0\n  | None => 1\n";
        let checked = check(hinted);
        assert!(
            checked.contains(r#""hints":["[L-UNUSED-PATTERN]"#),
            "{checked}"
        );
        assert!(!checked.contains(r#""warnings""#), "{checked}");
        // The same with an error in the source.
        let failed = check(&format!("{hinted}def bad : Nat := byComputing\n"));
        assert!(
            failed.contains(r#""hints":["[L-UNUSED-PATTERN]"#),
            "{failed}"
        );
        assert!(!failed.contains(r#""warnings""#), "{failed}");
    }

    /// The `"output"` field of a result from [`run`].
    fn printed(result: &str) -> &str {
        let start = result.find(r#""output":""#).expect("it has output") + 10;
        &result[start..result.len() - 2]
    }

    /// The four terminal operations (docs/proposals/terminal-io.md §4.5):
    /// no terminal, keys mode changes nothing, and `readBytes` gives the
    /// input box's remaining text in one read. The same output as `stitchwort
    /// run` and `run --reference` give it piped
    /// (crates/cli/tests/running/run_reference.rs).
    #[test]
    fn runs_the_terminal_operations_in_the_form_for_pipes() {
        let ops = include_str!("../../../examples/accept/terminal-ops.sw");
        assert_eq!(
            printed(&run(ops, "first\nhé\nx\n", 1000)),
            r"terminals: no no\nsize: 0x0\ndrawn, no line ending\nfirst\n104,195,169,10,120,10\nnone\nnone\n"
        );
        // A last line without a line ending: `readBytes` takes it all, and
        // the next is `None`, not a read past the end.
        assert_eq!(
            printed(&run(ops, "first\nab", 1000)),
            r"terminals: no no\nsize: 0x0\ndrawn, no line ending\nfirst\n97,98\nnone\nnone\n"
        );
    }

    /// `IO.randomSeed` works in the playground's runner (here with the
    /// native entropy source; in the browser it is `crypto.getRandomValues`).
    #[test]
    fn runs_main_with_a_random_seed() {
        let program = "import Std (IO, Nat)\ndef main () : {IO} () := IO.print (Nat.toText (IO.randomSeed ()))\n";
        let out = run(program, "", 1000);
        assert!(out.starts_with(r#"{"ok":true,"output":""#), "{out}");
        assert_ne!(out, run(program, "", 1000));
    }

    /// `IO.host` in the playground's runner: the clock reads (here the
    /// native one; in the browser it is `Date.now`), and a name the runner
    /// doesn't have stops the run saying so, after what was printed.
    #[test]
    fn runs_main_with_host_operations() {
        let clock = "import Std (Clock, IO)\ndef main(): {IO} () := Clock.real (() => IO.print (if (Clock.now ()).toSeconds > 1600000000 then \"after 2020\" else \"before\"))\n";
        assert_eq!(
            run(clock, "", 100_000),
            r#"{"ok":true,"output":"after 2020\n"}"#
        );
        let unknown = "import Std (Host, IO)\ndef main(): {IO} () :=\n  IO.print \"before\"\n  IO.print \"${(IO.host (\"no.such\", Host.Wire.Absent)).asNat}\"\n";
        let out = run(unknown, "", 100_000);
        assert!(
            out.contains("before") && out.contains("this runner can't perform `no.such`"),
            "{out}"
        );
    }

    /// A program is run whatever it mentions: one that listens only in a
    /// branch it doesn't take, as here with no arguments, runs to its end.
    #[test]
    fn a_program_that_never_reaches_the_network_runs() {
        let program = "import Std (IO, Net)\ndef serve(): {IO} () :=\n  Net.real (() =>\n    match Net.listen (Net.Interface.Loopback, 0) with\n      | Ok _ => IO.print \"listening\"\n      | Err _ => IO.print \"refused\")\ndef main(): {IO} () :=\n  if IO.args () == [] then IO.print \"demo\" else serve ()\n";
        assert_eq!(
            run(program, "", 100_000),
            r#"{"ok":true,"output":"demo\n"}"#
        );
    }

    #[test]
    fn runs_main_with_scripted_input() {
        let adder = include_str!("../../../examples/accept/adder.sw");
        assert_eq!(
            run(adder, "Ada\n40\ntwo\n2\n", 100_000),
            r#"{"ok":true,"output":"What's your name?\nHello, Ada! Type numbers to add, one per line, and an empty line to stop.\n  total: 40\n\"two\" isn't a number; skipped\n  total: 42\nThe sum is 42. Goodbye, Ada.\n"}"#
        );
        // No input at all: `readLine` gives `None`.
        assert!(
            run(adder, "", 100_000).contains(r"Hello, stranger!"),
            "{}",
            run(adder, "", 100_000)
        );
        // An empty line is `Some ""`, and stops adding; a final line without
        // a line ending is still a line.
        let echo = "def textOr (d : Text) : Option Text -> Text\n  \
                    | None => d\n  \
                    | Some t  => t\n\n\
                    def main () : {IO} () :=\n  \
                    IO.print (textOr \"none\" (IO.readLine ()))\n  \
                    IO.print (textOr \"none\" (IO.readLine ()))\n  \
                    IO.print (textOr \"none\" (IO.readLine ()))\n";
        assert_eq!(printed(&run(echo, "\nlast", 1000)), r"\nlast\nnone\n");
        // `readAll` gives the rest of the input as it is, then "".
        let rest = "import Std (IO, List, Nat)\n\n\
                    def main () : {IO} () :=\n  \
                    IO.print (Nat.toText (List.length (IO.readAllLines ())))\n  \
                    IO.print (IO.readAll ())\n";
        assert_eq!(printed(&run(rest, "a\r\nb", 1000)), r"2\n\n");
        let all = "def main () : {IO} () :=\n  IO.print (IO.readAll ())\n";
        assert_eq!(printed(&run(all, "a\r\nb", 1000)), r"a\r\nb\n");
        assert_eq!(printed(&run(all, "", 1000)), r"\n");
        // A pure `main` runs too, and prints nothing.
        assert_eq!(
            run("def main () : () := ()\n", "", 1000),
            r#"{"ok":true,"output":""}"#
        );
    }

    /// Effectful `List.map` over 1,000,000 elements runs in the playground
    /// (docs/proposals/effect-runtime.md stage 4c, D1163): every shape of
    /// `web/tests/effect-shapes.sw`, through [`run`], on the playground's
    /// resource limits. The output limit is the page's (256 KiB) but for
    /// `io`, which prints every element; `ioRead` reads a line per element.
    /// web/tests/browser.mjs runs them in the WebAssembly build.
    #[test]
    fn effectful_maps_run_at_a_million_elements() {
        let source = include_str!("../../../web/tests/effect-shapes.sw");
        let n: u64 = 1_000_000;
        let sum = n * (n - 1) / 2;
        let shapes = [
            ("io", sum),
            ("ioRead", sum + n * (n + 1) / 2),
            ("checked", sum + n),
            ("asked", sum + 7 * n),
            ("askedChecked", sum + 7 * n),
            ("askedIn", sum + 7 * n),
            ("emitted", sum),
            ("emittedIn", sum),
            ("searched", sum),
            ("counted", 2 * sum),
        ];
        for (name, total) in shapes {
            let mut input = format!("{name}\n{n}\n");
            if name == "ioRead" {
                for i in 1..=n {
                    input.push_str(&format!("{i}\n"));
                }
            }
            let max_output = if name == "io" { 16 << 20 } else { 256 << 10 };
            let start = std::time::Instant::now();
            let result = run(source, &input, max_output);
            let elapsed = start.elapsed();
            assert!(
                result.starts_with(r#"{"ok":true,"#),
                "{name}: {}",
                &result[..result.len().min(600)]
            );
            let last = format!(r"{name} {n}: {total}\n");
            assert!(printed(&result).ends_with(&last), "{name}");
            if name == "io" {
                assert!(printed(&result).starts_with(r"0\n1\n2\n"), "{name}");
                assert_eq!(printed(&result).matches(r"\n").count() as u64, n + 1);
            }
            eprintln!("{name}\t{} ms", elapsed.as_millis());
        }
    }

    /// Partial programs (docs/proposals/partial.md) run until they finish,
    /// or until the playground's limits stop them: here the output limit.
    #[test]
    fn runs_partial_programs() {
        let cat = include_str!("../../../examples/accept/cat.sw");
        assert_eq!(printed(&run(cat, "a\n\nb\n", 1000)), r"a\n\nb\n");
        let forever = "def forever (n : Nat) : {IO, Partial} () :=\n  \
                       IO.print \"tick\"\n  \
                       forever (n + 1)\n\n\
                       def main () : {IO, Partial} () := forever 0\n";
        let cut = run(forever, "", 1000);
        assert!(cut.contains("more than 1000 bytes"), "{cut}");
        assert!(cut.contains(r"tick\ntick\n"), "{cut}");
    }

    /// A partial `main` may fail (docs/proposals/partial-stage-2.md): the
    /// output so far, then the error, as for a total `main` with `Fail`.
    #[test]
    fn a_partial_main_that_may_fail_shows_its_output_then_the_error() {
        let source = include_str!("../../../examples/accept/main-fail-partial.sw");
        assert_eq!(
            run(source, "1\n2\n", 1000),
            r#"{"ok":true,"output":"total so far 1\ntotal so far 3\nsum 3\n"}"#
        );
        assert_eq!(
            run(source, "1\n2\nx\n4\n", 1000),
            r#"{"ok":false,"errors":"error: expected a whole number, got 'x'\n","output":"total so far 1\ntotal so far 3\n"}"#
        );
        let deep = include_str!("../../../examples/accept/main-fail-partial-deep.sw");
        assert_eq!(
            run(deep, "descend\n1000000\n", 1000),
            r#"{"ok":false,"errors":"error: hit the bottom\n","output":"going 1000000 deep\n"}"#
        );
        // A total `main` with `Fail` shows the same.
        let total = include_str!("../../../examples/accept/main-fail.sw");
        assert_eq!(
            run(total, "", 1000),
            r#"{"ok":false,"errors":"error: expected a whole number, got 'x3'\n","output":"reading the numbers\n"}"#
        );
    }

    /// A `main` returning an `ExitStatus` that isn't 0 shows its output, then
    /// the status; 0 is an ordinary finish.
    #[test]
    fn a_main_returning_an_exit_status_shows_it_unless_it_is_zero() {
        let source = include_str!("../../../examples/accept/main-exit-status.sw");
        assert_eq!(
            run(source, "", 1000),
            r#"{"ok":false,"errors":"exit status 3\n","output":"checking\n"}"#
        );
        assert_eq!(
            run(source, "ok\n", 1000),
            r#"{"ok":true,"output":"checking\n"}"#
        );
    }

    #[test]
    fn reports_why_main_cant_run() {
        let no_main = run("def x : Nat := 1\n", "", 1000);
        assert!(
            no_main.starts_with(r#"{"ok":false,"errors":"[E-NO-MAIN]"#),
            "{no_main}"
        );
        let wrong = run("def main : Nat := 1\n", "", 1000);
        assert!(
            wrong.starts_with(r#"{"ok":false,"errors":"[E-MAIN-TYPE]"#),
            "{wrong}"
        );
        let unchecked = run("def main () : {IO} () := byComputing\n", "", 1000);
        assert!(
            unchecked.starts_with(r#"{"ok":false,"errors":"[E-TYPE-MISMATCH]"#),
            "{unchecked}"
        );
        // Errors before `main` starts have no output.
        assert!(!unchecked.contains("output"), "{unchecked}");
    }

    const PRINT_MANY: &str = "def printMany : Nat -> {IO} ()\n  \
                              | 0      => ()\n  \
                              | Succ n =>\n    \
                              IO.print \"ab\"\n    \
                              printMany n\n\n\
                              def main () : {IO} () := printMany 1000\n";

    #[test]
    fn stops_a_program_that_prints_too_much() {
        // 1,000 lines of 3 bytes: exactly at the limit is fine.
        let all = run(PRINT_MANY, "", 3000);
        assert!(all.starts_with(r#"{"ok":true,"#), "{all}");
        assert_eq!(printed(&all), r"ab\n".repeat(1000));
        // One byte fewer stops it, with the output up to the limit.
        let cut = run(PRINT_MANY, "", 2999);
        assert!(
            cut.starts_with(r#"{"ok":false,"errors":"[E-OUTPUT] Error: the program printed more than 2999 bytes"#),
            "{cut}"
        );
        assert!(cut.contains("while running this program"), "{cut}");
        assert_eq!(printed(&cut), r"ab\n".repeat(999) + "ab");
        // A cut through a character keeps what's before it.
        let wide = "def main () : {IO} () := IO.print \"aé\"\n";
        let cut = run(wide, "", 2);
        assert!(cut.contains("[E-OUTPUT]"), "{cut}");
        assert_eq!(printed(&cut), "a\u{FFFD}");
    }

    #[test]
    fn reports_running_out_of_resources_with_the_output_so_far() {
        let source = "import Std (List, Nat)\n\n\
                      def replicate : Nat -> a -> List a\n  \
                      | Zero,   x => Nil\n  \
                      | Succ n, x => Cons x (replicate n x)\n\n\
                      def main () : {IO} () :=\n  \
                      IO.print \"before\"\n  \
                      IO.print (Nat.toText (List.length (replicate 100000 1)))\n";
        let mut session = load(source).expect("it checks");
        session.elab.options.limits.work = 100_000;
        let result = run_loaded(session, "", 1000, MAX_READS_PAST_END);
        assert!(
            result.starts_with(r#"{"ok":false,"errors":"[E-RESOURCE]"#),
            "{result}"
        );
        assert_eq!(printed(&result), r"before\n");
    }

    /// Reads `n` lines, printing each, or `none` for `None`.
    fn reads(n: usize) -> String {
        format!(
            "def textOr : Option Text -> Text\n  \
             | None => \"none\"\n  \
             | Some t  => t\n\n\
             def readN : Nat -> {{IO}} ()\n  \
             | 0      => ()\n  \
             | Succ n =>\n    \
             IO.print (textOr (IO.readLine ()))\n    \
             readN n\n\n\
             def main () : {{IO}} () := readN {n}\n"
        )
    }

    #[test]
    fn stops_a_program_that_keeps_reading_past_the_end_of_its_input() {
        let run_reads = |n, input| run_loaded(load(&reads(n)).expect("it checks"), input, 1000, 3);
        // Two lines, the last without a line ending, then three reads past
        // the end: within the limit.
        let within = run_reads(5, "a\nb");
        assert_eq!(within, r#"{"ok":true,"output":"a\nb\nnone\nnone\nnone\n"}"#);
        let over = run_reads(6, "a\nb");
        assert!(
            over.starts_with(r#"{"ok":false,"errors":"[E-INPUT] Error: the program read past the end of its input more than 3 times"#),
            "{over}"
        );
        assert!(over.contains("while running this program"), "{over}");
        assert_eq!(printed(&over), r"a\nb\nnone\nnone\nnone\n");
        // With the playground's limit, a runaway loop stops.
        let runaway = run(&reads(1_000_000_000), "", 100_000);
        assert!(runaway.contains("[E-INPUT]"), "{runaway}");
        assert!(runaway.contains("more than 10000 times"), "{runaway}");
    }

    /// What [`run_by_line`] passes on, piece by piece, and its result.
    fn lines(source: &str, max_output: usize) -> (Vec<String>, Ran) {
        let mut pieces = Vec::new();
        let session = load(source).expect("it checks");
        let ran = run_by_line(session, "", max_output, 3, &mut |line| {
            pieces.push(line.to_string())
        });
        (pieces, ran)
    }

    #[test]
    fn streams_output_a_line_at_a_time() {
        let (pieces, ran) = lines(PRINT_MANY, 3000);
        assert_eq!(pieces, vec!["ab\n"; 1000]);
        assert_eq!(ran, Ok(Ok(())));
        // Cut at the cap: the last piece is what fits.
        let (pieces, ran) = lines(PRINT_MANY, 2999);
        assert_eq!(pieces.len(), 1000);
        assert_eq!(pieces[999], "ab");
        assert!(matches!(ran, Ok(Err(e)) if e.starts_with("[E-OUTPUT]")));
        let (pieces, _) = lines("def main () : {IO} () := IO.print \"aé\"\n", 2);
        assert_eq!(pieces, vec!["a\u{FFFD}"]);
        // Errors stop it after what was printed, and before `main` there's
        // nothing.
        let (pieces, ran) = lines(&reads(5), 1000);
        assert_eq!(pieces, vec!["none\n"; 3]);
        assert!(matches!(ran, Ok(Err(e)) if e.starts_with("[E-INPUT]")));
        let (pieces, ran) = lines("def main : Nat := 1\n", 1000);
        assert!(pieces.is_empty());
        assert!(matches!(ran, Err(e) if e.starts_with("[E-MAIN-TYPE]")));
    }

    /// The playground's examples: `(id, source)`, unescaped as a browser
    /// would read them.
    fn playground_examples() -> Vec<(&'static str, String)> {
        let page = include_str!("../../../web/index.html");
        let tag = r#"<script type="text/plain" id=""#;
        page.split(tag)
            .skip(1)
            .map(|rest| {
                let id = &rest[..rest.find('"').expect("an id")];
                let start = rest.find('>').expect("the tag ends") + 1;
                let end = rest.find("</script>").expect("the script ends");
                (id, rest[start..end].replace("<\\/", "</"))
            })
            .collect()
    }

    #[test]
    fn the_playground_examples_check_and_pass_their_tests() {
        let examples = playground_examples();
        assert!(examples.len() >= 6, "{examples:?}");
        for (id, source) in &examples {
            assert_eq!(check(source), r#"{"ok":true}"#, "{id}");
            let tests = test(source, "", true);
            // The tests example has one failing test on purpose.
            let failures = tests.matches(r#""passed":false"#).count();
            assert_eq!(failures, usize::from(*id == "ex-tests"), "{id}: {tests}");
        }
        let (_, main) = examples
            .iter()
            .find(|(id, _)| *id == "ex-main")
            .expect("an example with `main`");
        // The input the page fills in for it.
        assert_eq!(
            printed(&run(main, "Ada\n40\ntwo\n2\n", 100_000)),
            r#"What's your name?\nHello, Ada! Type numbers to add, one per line, and an empty line to stop.\n  total: 40\n\"two\" isn't a number; skipped\n  total: 42\nThe sum is 42. Goodbye, Ada.\n"#
        );
    }

    /// The text of a string field of a JSON answer, with the escapes a
    /// result can hold undone (enough for these answers).
    fn json_field(json: &str, key: &str) -> String {
        let start = json.find(&format!(r#""{key}":""#)).expect("the field") + key.len() + 4;
        let mut out = String::new();
        let mut chars = json[start..].chars();
        while let Some(c) = chars.next() {
            match c {
                '"' => break,
                '\\' => match chars.next().expect("an escape") {
                    'n' => out.push('\n'),
                    other => out.push(other),
                },
                c => out.push(c),
            }
        }
        out
    }

    /// The text of each `<pre ...ATTRIBUTE="FILE"...>` of the guide, as
    /// `(file, text)`; the text is the block's content, with the few HTML
    /// escapes the guide uses undone.
    fn guide_blocks(page: &str, attribute: &str) -> Vec<(String, String)> {
        let mark = format!(r#"{attribute}=""#);
        page.split("<pre")
            .skip(1)
            .filter_map(|rest| {
                let head = &rest[..rest.find('>').expect("the tag ends")];
                let at = head.find(&mark)? + mark.len();
                let file = head[at..at + head[at..].find('"').expect("a file")].to_string();
                let body = &rest[head.len() + 1..rest.find("</pre>").expect("the block ends")];
                Some((
                    file,
                    body.replace("&lt;", "<")
                        .replace("&gt;", ">")
                        .replace("&amp;", "&"),
                ))
            })
            .collect()
    }

    /// The playground's Guide (web/guide/): every example it shows type-checks
    /// and passes its tests, apart from the one that is there to fail, and
    /// the output it prints beside two of them is what the compiler says.
    #[test]
    fn the_guide_examples_check() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../web/guide");
        let page = include_str!("../../../web/guide/guide.html");
        let shown: Vec<String> = guide_blocks(page, "data-src")
            .into_iter()
            .map(|(file, _)| file)
            .collect();
        assert!(shown.len() >= 15, "{shown:?}");

        // Nothing is shown twice, and no example is left out of the page.
        let mut on_disk: Vec<String> = std::fs::read_dir(&dir)
            .expect("the guide folder")
            .map(|e| {
                e.expect("an entry")
                    .file_name()
                    .to_string_lossy()
                    .into_owned()
            })
            .filter(|name| name.ends_with(".sw"))
            .collect();
        on_disk.sort();
        let mut listed = shown.clone();
        listed.sort();
        assert_eq!(listed, on_disk, "the guide page and web/guide/*.sw differ");

        // The one example meant to show a failing test, and what it prints.
        let failing = guide_blocks(page, "data-failure-of");
        assert_eq!(failing.len(), 1);
        for file in &shown {
            let source = std::fs::read_to_string(dir.join(file)).expect("an example");
            let answer = check(&source);
            assert!(answer.starts_with(r#"{"ok":true"#), "{file}: {answer}");
            let tests = test(&source, "", true);
            assert!(tests.starts_with(r#"{"ok":true"#), "{file}: {tests}");
            let failures = tests.matches(r#""passed":false"#).count();
            if let Some((_, shown_output)) = failing.iter().find(|(f, _)| f == file) {
                assert_eq!(failures, 1, "{file}: {tests}");
                // The failing test's own part of the answer.
                let at = tests.find(r#""passed":false"#).expect("a failure");
                let one = &tests[tests[..at].rfind(r#"{"name""#).expect("its start")..];
                let expected = format!(
                    "✗ {}  (`{}` is False)\n    left:  {}\n    right: {}",
                    json_field(one, "name"),
                    json_field(one, "op"),
                    json_field(one, "left"),
                    json_field(one, "right")
                );
                assert_eq!(shown_output.trim_end(), expected, "{file}");
            } else {
                assert_eq!(failures, 0, "{file}: {tests}");
            }
        }

        // The declarations the export example shows are among the generated ones.
        for (file, text) in guide_blocks(page, "data-dts-of") {
            let source = std::fs::read_to_string(dir.join(&file)).expect("an example");
            let extracted = extract(&source);
            assert!(
                extracted.starts_with(r#"{"ok":true"#),
                "{file}: {extracted}"
            );
            let dts = json_field(&extracted, "dts");
            for line in text.lines() {
                assert!(
                    dts.lines().any(|l| l == line),
                    "{file}: `{line}` is not in\n{dts}"
                );
            }
        }
    }

    #[test]
    fn escapes_json_strings() {
        assert_eq!(json_string("a \"b\"\n\\c\u{1}"), r#""a \"b\"\n\\c\u0001""#);
    }
}
