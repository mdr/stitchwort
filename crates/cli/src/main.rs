use std::collections::{BTreeMap, BTreeSet};
use std::io::{IsTerminal, Read, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{Parser, Subcommand};
use rustyline::error::ReadlineError;
use stitchwort_cli::driver::{Cache, Outcome, Session, TestResult};
use stitchwort_cli::project::{
    DiskFiles, Files, Load, Target, TheoremCount, find_project, namespace_of, project_sources,
    run_unknown_namespace, unknown_namespace,
};
use stitchwort_cli::render::{ColorChoice, render};
use stitchwort_cli::run::Main;
use stitchwort_driver::driver::LibraryReader;
use stitchwort_elab::project::FileModeContext;
use stitchwort_fmt::Error as FmtError;
use stitchwort_syntax::{
    Diagnostic, FileId, Kind, Limit, Severity, SourceMap, parse_namespace_line,
};

/// Whether anything was printed to standard output, and the `error:` lines
/// printed to standard error: what `json_contract` needs to give a failed
/// `--json` run its one JSON object. Shadowing the print macros here, before
/// the modules, covers every command's own printing.
static STDOUT_USED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static ERROR_LINES: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());

macro_rules! println {
    ($($t:tt)*) => {{
        $crate::STDOUT_USED.store(true, std::sync::atomic::Ordering::Relaxed);
        std::println!($($t)*)
    }};
}

macro_rules! print {
    ($($t:tt)*) => {{
        $crate::STDOUT_USED.store(true, std::sync::atomic::Ordering::Relaxed);
        std::print!($($t)*)
    }};
}

macro_rules! eprintln {
    () => { std::eprintln!() };
    ($($t:tt)*) => {{
        let line = format!($($t)*);
        if let Some(message) = line.strip_prefix("error: ")
            && let Ok(mut lines) = $crate::ERROR_LINES.lock()
        {
            lines.push(message.to_string());
        }
        std::eprintln!("{line}")
    }};
}

mod agent_cmd;
mod breaks_cmd;
mod build;
mod check_fix;
mod doc_cmd;
mod explain_cmd;
mod hashes_cmd;
mod lint_cmd;
mod lint_std;
mod oracle_cmd;
mod oracle_sites;
mod phases;
mod profile_native;
mod rename_cmd;
mod rename_library_cmd;
mod sweep_cmd;
mod trial_cmd;
mod verdicts_cmd;

#[derive(Parser)]
#[command(name = "stitchwort", version = VERSION.as_str(), about = "The Stitchwort language")]
struct Cli {
    #[command(subcommand)]
    command: Command,
    /// Read the standard library from this directory (laid out as
    /// `crates/elab/src/std`), overriding the lookup that otherwise finds it
    /// (an installed copy, or a checkout's; its files are read at run time),
    /// so edits to it take effect without a rebuild. The environment
    /// variable `STITCHWORT_STD_DIR` does the same; this wins. A library
    /// file is checked only when a program needs it: `check --std` checks
    /// named ones
    #[arg(long, global = true, value_name = "DIR")]
    std_dir: Option<PathBuf>,
    /// Show each goal in full. Without it, a line of a goal (a hypothesis,
    /// or the target) longer than 400 characters is cut in the middle,
    /// saying how much is left out; `check --index` always has the whole
    /// goal. Also shows the terms in error messages' labels and notes in
    /// full (as `STITCHWORT_FULL_TERMS=1` does), not cut with `…`
    #[arg(long, global = true)]
    full_goals: bool,
    /// When to colour error messages: `auto` (the default) colours them
    /// when stderr is a terminal and the environment variable `NO_COLOR`
    /// isn't set to anything; `always` and `never` decide it whatever the
    /// output is or `NO_COLOR` says. The text is the same either way:
    /// colour only adds to it
    #[arg(long, global = true, value_enum, default_value_t = ColorArg::Auto, value_name = "WHEN")]
    color: ColorArg,
    /// The colour theme, for terminals with a dark or a light background:
    /// `dark` (Catppuccin Mocha) or `light` (Latte). `auto` (the default)
    /// uses the environment variable `STITCHWORT_THEME` (`dark` or `light`)
    /// if set, else asks the terminal for its background colour (when
    /// stdin and stdout are terminals), else reads `COLORFGBG`, else is
    /// dark. 24-bit colours are used when `COLORTERM` is `truecolor` or
    /// `24bit`, else the nearest of 256
    #[arg(long, global = true, value_enum, default_value_t = ThemeArg::Auto, value_name = "THEME")]
    theme: ThemeArg,
}

/// `--theme`'s values.
#[derive(Clone, Copy, clap::ValueEnum)]
enum ThemeArg {
    Auto,
    Dark,
    Light,
}

/// `--color`'s values.
#[derive(Clone, Copy, clap::ValueEnum)]
enum ColorArg {
    Auto,
    Always,
    Never,
}

/// Why this run couldn't reserve the native stack (SW-605), when a command
/// that runs natively where it can found out.
static NATIVE_STACK_REFUSED: std::sync::OnceLock<String> = std::sync::OnceLock::new();

/// What `--native` says in a build without native code.
#[cfg_attr(feature = "native", allow(dead_code))]
const NO_NATIVE_FEATURE: &str = "this `stitchwort` was built without the `native` feature, so it \
     has no native code (build with `--features native`, which is the default)";

/// How `--color` was given; see [`report`].
static COLOR: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

/// Whether diagnostics on stderr are coloured: `--color`, then `NO_COLOR`
/// (<https://no-color.org>: any non-empty value), then whether stderr is
/// a terminal.
fn color_on_stderr() -> bool {
    let choice = match COLOR.load(std::sync::atomic::Ordering::Relaxed) {
        1 => ColorChoice::Always,
        2 => ColorChoice::Never,
        _ => ColorChoice::Auto,
    };
    let no_color = std::env::var("NO_COLOR").ok();
    let on = choice.enabled(std::io::stderr().is_terminal(), no_color.as_deref());
    if on {
        stitchwort_cli::theme::init();
    }
    on
}

/// When this build was made, if its sources had changes in no commit
/// (`build.rs`).
fn built() -> Option<&'static str> {
    Some(env!("STITCHWORT_BUILT")).filter(|time| !time.is_empty())
}

/// The version, and the sources the build is of.
static VERSION: std::sync::LazyLock<String> = std::sync::LazyLock::new(|| {
    let time = built().map(|time| format!(", built {time}"));
    format!(
        "{} ({}{})",
        env!("CARGO_PKG_VERSION"),
        env!("STITCHWORT_GIT_COMMIT"),
        time.unwrap_or_default()
    )
});

/// Whether goals are shown in full (`--full-goals`).
static FULL_GOALS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
/// `stitchwort lint`: hints are printed, and a warning-level lint fails the
/// run (docs/proposals/lint.md §1.3). Otherwise `check` only counts hints.
static LINT_MODE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

fn lint_mode() -> bool {
    LINT_MODE.load(std::sync::atomic::Ordering::Relaxed)
}

/// Lint diagnostics of namespaces a `lint` run didn't name (what they use),
/// which `load_project_counting` leaves out of the report and counts here.
static DEPENDENCY_LINTS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// What the lints among `reported` add to a check's result: whether they
/// fail it (one at level `error`, or in `stitchwort lint` one at
/// `warning`), and the line saying how many there are, if any. `counted` is
/// false when the check stopped before it got to the lints (an unknown
/// namespace, a project file named by path): `lint` then says so instead of
/// counting none.
fn lint_summary(reported: &[Diagnostic], counted: bool) -> (bool, Option<String>) {
    let lints = || reported.iter().filter(|d| stitchwort_cli::lint::is_lint(d));
    let count = |severity: Severity| lints().filter(|d| d.severity == severity).count();
    let (errors, warnings, hints) = (
        count(Severity::Error),
        count(Severity::Warning),
        count(Severity::Hint),
    );
    let plural = |n: usize, what: &str| format!("{n} {what}{}", if n == 1 { "" } else { "s" });
    if lint_mode() {
        if !counted {
            let line = "lints: not counted, the check stopped at the errors above".to_string();
            return (true, Some(line));
        }
        let failed = errors + warnings > 0;
        let mut line = format!(
            "lints: {}, {}, {}",
            plural(errors, "error"),
            plural(warnings, "warning"),
            plural(hints, "hint")
        );
        let used = DEPENDENCY_LINTS.load(std::sync::atomic::Ordering::Relaxed);
        if used > 0 {
            line.push_str(&format!(
                "; {} more {} in what they use, not shown (lint those namespaces to see them)",
                used,
                if used == 1 { "lint" } else { "lints" }
            ));
        }
        (failed, Some(line))
    } else {
        let line = (hints > 0).then(|| {
            format!(
                "{}, not shown: `stitchwort lint` lists them",
                plural(hints, "lint hint")
            )
        });
        (errors > 0, line)
    }
}

/// A session for the compiler thread.
fn new_session(navigation: bool) -> Session {
    let session = started(if navigation {
        Session::try_navigable_for_stack(STACK)
    } else {
        Session::try_for_stack(STACK)
    });
    #[cfg(test)]
    session_tests::count(&session);
    session
}

/// Whether the run was given `--json` (set by `main`).
static JSON_ASKED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// The session, or, if the standard library's own source is broken
/// (`--std-dir` may name such a library), its fault reported as the
/// ordinary diagnostics it is and the run ended with status 1. It exits
/// rather than returns because the sessions are made deep inside every
/// command, and on `--jobs` worker threads too.
fn started(session: Result<Session, stitchwort_driver::driver::StartFault>) -> Session {
    session.unwrap_or_else(|fault| exit_on_start_fault(&fault))
}

fn exit_on_start_fault(fault: &stitchwort_driver::driver::StartFault) -> ! {
    report(&fault.sources, &fault.diagnostics);
    if JSON_ASKED.load(std::sync::atomic::Ordering::Relaxed) {
        println!("{}", start_fault_json(fault));
    }
    std::process::exit(1)
}

/// The `--json` object for a [`StartFault`]: the failure shape every
/// `--json` error has (`ok`, `version`, `error: {code, message}`, the first
/// diagnostic), with all the diagnostics under `diagnostics`, each with its
/// `severity`, `notes` and, where it points at a library file, its `file`
/// and `line`.
fn start_fault_json(fault: &stitchwort_driver::driver::StartFault) -> serde_json::Value {
    let diagnostics: Vec<serde_json::Value> = fault
        .diagnostics
        .iter()
        .map(|d| {
            let place = (d.primary_span())
                .map(|span| stitchwort_driver::render::location(&fault.sources, span));
            serde_json::json!({
                "code": d.code,
                "severity": format!("{:?}", d.severity).to_lowercase(),
                "message": d.message,
                "notes": d.notes,
                "file": place.as_ref().map(|(file, _)| file),
                "line": place.as_ref().map(|(_, line)| line),
            })
        })
        .collect();
    let first = &fault.diagnostics[0];
    serde_json::json!({
        "ok": false,
        "version": 1,
        "error": {"code": first.code, "message": first.message},
        "diagnostics": diagnostics,
    })
}

#[derive(Subcommand)]
enum SweepCommand {
    /// Move theorems' `∀` variables, and the premises their proofs name,
    /// before the colon; a proof by arms becomes `:= match x with`
    /// (docs/proposals/theorem-binders.md §5). Each rewrite is checked to
    /// keep its statement's hash; one that doesn't is refused and listed.
    /// Exit status: 0 done, 1 not clean (nothing written), 2 refused
    TheoremBinders {
        /// Files (`.sw`) or folders to sweep
        paths: Vec<PathBuf>,
        /// The files are the standard library's: check an edited copy
        /// against the library as it is
        #[arg(long)]
        std: bool,
        /// The paths are single files, each checked on its own: no project
        /// is needed
        #[arg(long, conflicts_with_all = ["std", "project"])]
        files: bool,
        /// With --std: the library's source folder (default:
        /// `crates/elab/src/std` here or above)
        #[arg(long, value_name = "DIR", requires = "std")]
        std_root: Option<PathBuf>,
        /// Check, but write nothing
        #[arg(long)]
        dry_run: bool,
        /// Only list what would be rewritten and skipped: no check, nothing
        /// written
        #[arg(long)]
        plan: bool,
        /// Print the result as JSON (version 1)
        #[arg(long)]
        json: bool,
        /// Leave this theorem as it is (a full name, or as written; may be
        /// repeated): listed as refused
        #[arg(long, value_name = "NAME")]
        keep: Vec<String>,
        /// The project folder, if not the folder you're in or the nearest
        /// one above it
        #[arg(long)]
        project: Option<PathBuf>,
        #[command(flatten)]
        cache: CacheArgs,
    },
}

#[derive(Subcommand)]
enum OracleCommand {
    /// Delete each `.read` in turn and check the file: it must then fail
    /// (the `.read` was needed) or keep every statement and definition
    /// (redundant); anything else changed meaning silently (SW-3105 §4.6).
    /// Exit status: 0 nothing changed meaning, 1 something did, 2 refused
    Readings(OracleArgs),
    /// Replace each call of a build helper (`Bool.falseOfNotTrue x p`,
    /// `(r ..).backward p`, ...) by its proof and check the file: still
    /// failing (needed), or meaning kept (removable: the sweep's work list),
    /// or a statement changed (bad). Exit status as for `readings`
    Builds(OracleArgs),
}

#[derive(clap::Args)]
struct OracleArgs {
    /// Files (`.sw`) or folders to try
    paths: Vec<PathBuf>,
    /// The files are the standard library's: check an edited copy against
    /// the library as it is (one full library load per site)
    #[arg(long)]
    std: bool,
    /// The paths are single files, each checked on its own: no project is
    /// needed
    #[arg(long, conflicts_with_all = ["std", "project"])]
    files: bool,
    /// The library's source folder (default: `crates/elab/src/std` here or
    /// above): the `@[reading]` theorems whose `.backward` the `builds`
    /// half looks for are listed from it, and with --std it is what is
    /// edited
    #[arg(long, value_name = "DIR")]
    std_root: Option<PathBuf>,
    /// Try at most this many sites, in file and line order
    #[arg(long, value_name = "N")]
    limit: Option<usize>,
    /// Print the result as JSON (version 1)
    #[arg(long)]
    json: bool,
    /// The project folder, if not the folder you're in or the nearest one
    /// above it
    #[arg(long)]
    project: Option<PathBuf>,
    #[command(flatten)]
    cache: CacheArgs,
}

#[derive(Subcommand)]
enum DevCommand {
    /// Rename a declaration of the standard library, in the library and in
    /// this repository's programs that use it (aoc, games, tools, examples,
    /// the guide's), for the library's maintainers. Nothing is written unless
    /// the library and those programs check as before and every declaration
    /// keeps its hash. Lists where the old name is left: the compiler's
    /// sources, documents, comments, snapshots. Takes minutes, since it
    /// checks the whole library twice. Exit status 0 renamed, 1 problems and
    /// 2 refused, with nothing written (SW-5145)
    RenameLibrary {
        /// The declaration's full name (`Std.Int.signCases`), then its new
        /// name, without what is before the last dot; more pairs rename as many
        /// functions and theorems in the time of one
        #[arg(required = true, num_args = 2.., value_names = ["OLD", "NEW"])]
        names: Vec<String>,
        /// Do all but write the files
        #[arg(long)]
        dry_run: bool,
        /// The repository (default: the one this folder is in). Its library
        /// must be the one read: see `--std-dir`
        #[arg(long, value_name = "DIR")]
        root: Option<PathBuf>,
        /// The command's own: check what it asks of the edited files
        #[arg(long, value_name = "FILE", hide = true)]
        after: Option<PathBuf>,
    },
    /// Load the whole standard library, generate JavaScript for every
    /// `@[tailrec]` definition in it (and for the empty-row variant of each
    /// that has one), and print their paths, one per line. Exit status 1,
    /// with the internal error, if the JavaScript backend can't make a loop
    /// of one (the test that every std `@[tailrec]` definition loops)
    JsTailrec,
    /// Print each `STITCHWORT_*` environment variable listed in
    /// `docs/testing.md` ("Every STITCHWORT_ environment variable") that is
    /// set in this environment, as `NAME=VALUE`, then the names of the ones
    /// that aren't (SW-7355)
    Env,
    /// Build the lossless syntax tree of every `.sw` file under the paths
    /// and check that each reads back as the file, byte for byte. Prints
    /// the files that don't, and totals: declarations, ones that didn't
    /// parse, nodes, ones whose marks don't nest and internal errors. Exit
    /// status 1 if any file fails, a declaration doesn't parse or its marks
    /// don't nest, or it is an internal error, or (with --spans) a span is
    /// no node
    Tree {
        /// Files or folders
        paths: Vec<PathBuf>,
        /// Print each file's tree
        #[arg(long)]
        print: bool,
        /// Also time parsing every file this many times, and print the best
        /// time of each: as `check` parses (the lossless tree, then the
        /// compiler's tree lowered from it), and the lossless tree alone,
        /// so the difference is the lowering
        #[arg(long, value_name = "ROUNDS")]
        time: Option<u32>,
        /// With --time, time only parsing as `check` does, and skip the
        /// round trip: for counting the instructions of that alone
        #[arg(long, requires = "time")]
        parse_only: bool,
        /// Also check that every span in the compiler's tree is a node of
        /// the lossless tree or a single token, and print each that isn't
        #[arg(long)]
        spans: bool,
        /// Parse each file as one expression, as a search query is, and
        /// print its tree (`Expression` and the expression), or on standard
        /// error `error: MESSAGE` and exit 1 if it doesn't parse (the
        /// self-hosted formatter's stage 2a gate, SW-3819)
        #[arg(long, conflicts_with_all = ["time", "spans"])]
        expression: bool,
    },
    /// The one-line-break oracle of syntax error recovery
    /// (docs/proposals/syntax-error-recovery.md §6): break each line of
    /// every file under the paths that checks, one at a time (its last
    /// token dropped; a stray `)` before its middle token), check the
    /// broken file, and count the errors other than the syntax error, which
    /// are false ones, by the recovery point the parser used. Lists the
    /// worst breaks. In a project by default; `--files` checks each file on
    /// its own, `--std` library files. Prints progress on stderr after each
    /// file
    Breaks {
        /// Files or folders
        paths: Vec<PathBuf>,
        /// The paths are standard library files or folders, each break
        /// checked in a copy of the library by `check --std`
        #[arg(long, conflicts_with_all = ["files", "project"])]
        std: bool,
        /// The paths are files each checked on its own, as `check FILE` does
        #[arg(long, conflicts_with = "project")]
        files: bool,
        /// With --std, the library's source (default: the nearest
        /// `crates/elab/src/std` above this folder)
        #[arg(long, requires = "std")]
        std_root: Option<PathBuf>,
        /// Try at most this many breaks
        #[arg(long)]
        limit: Option<usize>,
        /// How many of the worst breaks to list
        #[arg(long, default_value_t = 20)]
        worst: usize,
        /// Print the results as one JSON object
        #[arg(long)]
        json: bool,
        /// Append one JSON object per finished file to PATH as soon as that
        /// file is done, flushed, so a killed run keeps every finished
        /// file's results
        #[arg(long, value_name = "PATH")]
        jsonl: Option<PathBuf>,
        /// The project folder, if not the folder you're in or the nearest
        /// one above it
        #[arg(long)]
        project: Option<PathBuf>,
        #[command(flatten)]
        cache: CacheArgs,
    },
    /// Print every `.sw` file's tokens with their trivia after the
    /// formatter's rule N, one line a token (the dump the self-hosted
    /// formatter's lexer is compared with, `task fmt:twin`). A file that
    /// doesn't lex prints `error: MESSAGE` on standard error; exit status 1
    Tokens {
        /// Files or folders
        paths: Vec<PathBuf>,
    },
    /// Print the layout document the formatter's rules build for each
    /// declaration of every `.sw` file, with the text the engine prints for it
    /// (the dump the self-hosted formatter's engine is compared with,
    /// `task fmt:twin`): per declaration a line `decl N`, a line `size N`, a line `text
    /// ESCAPED`, then the document one node a line in pre-order. A file the
    /// formatter refuses prints `error: MESSAGE` on standard error; exit
    /// status 1
    Doc {
        /// Files or folders
        paths: Vec<PathBuf>,
    },
    /// Check the project as `check` does, with its check cache, and print
    /// each namespace's cache entry (`ns.NAME-KEY`, the entry's file name
    /// without the build prefix) and digest, then what it uses directly and
    /// what it depends on, in canonical order. The keys are the ones the
    /// check wrote or read, so two builds that print the same lines kept
    /// the keys; `dev cache-compare` does the same for whole cache folders.
    /// A namespace the check couldn't key says `no key`
    Keys {
        /// The project folder (default: the nearest one above this folder)
        #[arg(long)]
        project: Option<PathBuf>,
        #[command(flatten)]
        cache: CacheArgs,
    },
    /// Compare two check cache folders (a `--cache-dir`, or its `check`
    /// folder), ignoring what depends on the build: each entry is its unit
    /// and key with the build prefix stripped. Prints the entries only in A,
    /// only in B, and how many are the same; `scan`, `ran` and other
    /// build-specific entries are left out and counted. Exit status 0 if the
    /// two hold the same entries, 1 if not
    CacheCompare { a: PathBuf, b: PathBuf },
    /// Recurse with no depth guard until the stack runs out, to test what
    /// the CLI says when a pass overflows it (SW-5126). Doesn't return
    OverflowStack {
        /// In keys mode, as a program that reads single keys is, to test that
        /// the terminal is put back
        #[arg(long)]
        keys_mode: bool,
    },
    /// Check the whole standard library as this binary's `check` and
    /// `search` do and write its check cache to OUT, to install as
    /// `share/stitchwort/std.cache` beside the binary (the flake does): the
    /// binary then reads library entries from it when the project's cache
    /// directory has none. Fails unless every file checks and replays from
    /// the file just made. Prints what it holds
    StdCache { out: PathBuf },
    /// Fill the caches of the standard library that the tests in
    /// `crates/cli/tests/server` share, in cargo's folder for tests TMP
    /// (`target/tmp`), unless they are full: nextest's setup step for those
    /// tests (`dev/warm-server-tests`). Prints what it filled and how long
    /// it took
    WarmServerTests { tmp: PathBuf },
    /// Fill every cache of the standard library that tests share, in cargo's
    /// folder for tests TMP (`target/tmp`) and beside it, unless they are
    /// full, so that no test of a run spends its own time on that (`task
    /// test:warm`). Prints what it filled and how long it took
    WarmTests {
        tmp: PathBuf,
        /// How many to fill at a time: the language server's on one thread,
        /// the others by up to four, one after the other
        #[arg(long, default_value_t = 2)]
        jobs: usize,
        /// Only those that the driver's tests read (`driver`)
        #[arg(long, value_name = "WHOSE", value_parser = ["driver"])]
        only: Option<String>,
    },
    /// Check the examples of a library file's docs, or of a guide chapter, and
    /// run their tests, printing what failed: what the tests
    /// `doc_examples::` and `guide::` do for all of them, for the ones named
    /// and with no build. Of a library file, the blocks that start with a
    /// declaration and hold no `…` are read, as whole programs with their
    /// `import`s; of a chapter, the files in `examples/` that it quotes.
    /// Exit status 1 if anything failed
    Examples {
        /// Library files (`Sql/Laws.sw`, or a path to one), or chapters
        /// (`docs/guide/04-functions.md`)
        #[arg(required = true)]
        targets: Vec<String>,
        /// Where the library's checked parts are kept (default:
        /// `.stitchwort/cache` in this folder)
        #[arg(long)]
        cache_dir: Option<PathBuf>,
    },
    /// Print what the hash snapshots hold for a program: the content hash of
    /// each declaration it adds, as the `hash_stability` tests make them, with
    /// no test binary to build. With `--compare` or `--write`, compare them
    /// with the snapshot in the program's checkout, or record them in it. Exit
    /// status 1 if a program doesn't check, or isn't as recorded
    #[command(after_help = "\
Whether a snapshot was stale before your change: compare it with a compiler
from before, with that compiler's own library:
  ver-batchN/stitchwort --std-dir ver-batchN/std dev hashes --compare FILE
`task test:hashes NAME=… BASE=ver-batchN/stitchwort` asks both at once.")]
    Hashes {
        /// Files, project folders, or `prelude` for the whole library
        /// (checked from source, which takes minutes)
        #[arg(required = true)]
        targets: Vec<String>,
        /// Compare with the snapshots, and say what differs
        #[arg(long, conflicts_with = "write")]
        compare: bool,
        /// Record the snapshots that differ or are missing
        #[arg(long)]
        write: bool,
        /// Where the library's checked parts are kept, in a folder `hashes`
        /// of their own (default: `.stitchwort/cache` in this folder)
        #[arg(long)]
        cache_dir: Option<PathBuf>,
    },
    /// Print the lossless tree of every `.sw` file after each of the
    /// formatter's four tidy passes (`== P1 ==`, the tree, `== P2 ==`, ...),
    /// for the self-hosted formatter's comparison (`task fmt:twin`). A file
    /// that doesn't lex prints `error: MESSAGE` on standard error; exit
    /// status 1
    Passes {
        /// Files or folders
        paths: Vec<PathBuf>,
    },
    /// The formatter's report over a tree of files: format every `.sw` file
    /// under the paths, without writing anything, and check each result: the
    /// same tokens up to the tidy passes' rewrites, the same comments on the
    /// same tokens, the same syntax tree, and the same text when formatted
    /// again. Prints each file that fails a check, then totals: declarations,
    /// parameter groups merged, and code lines over 120 before and after.
    /// Exit status 1 if any file fails a check or isn't idempotent
    FmtTree {
        /// Files or folders
        paths: Vec<PathBuf>,
        /// Print each formatted file
        #[arg(long)]
        print: bool,
    },
    /// Which machine instructions a program's reachable code uses, and
    /// whether it fits native compilation's N1 subset
    /// (docs/proposals/native-compilation.md, Appendix: N1 coverage census)
    OpcodeCensus {
        /// A file, or the full name of a function in the project
        target: String,
        /// Also list every reachable body with its instructions
        #[arg(long)]
        functions: bool,
        /// The project folder, if not the folder you're in or the nearest
        /// one above it
        #[arg(long)]
        project: Option<PathBuf>,
        #[command(flatten)]
        cache: CacheArgs,
    },
    /// Print the elaborated kernel terms of declarations, as the kernel is
    /// given them (zonked, saturated), with `--type` their types too. Each
    /// NAME is a full name (`Main.double`, `List.length`), also a derived
    /// one the elaborator made (`List.length.time`, `Main.f.%step`). With
    /// several names each is printed under its own `== NAME` heading. A
    /// project's namespace is loaded, or the file given first and then the
    /// names in it (`dev term hello.sw Main.double`, checked as `check FILE`
    /// is, with no project). A name that is in neither is looked up in the
    /// library, with or without its `Std.`. What `check` has kept in its cache
    /// is read from there. An unknown name is an error, exit status 1, after
    /// the other names are printed
    Term {
        /// Declarations' full names, or a file (`.sw`, or a path with a
        /// `/`) and then the names in it
        #[arg(value_name = "NAME", required = true)]
        names: Vec<String>,
        /// Print the type as well, as `type: …` before `value: …`
        #[arg(long)]
        r#type: bool,
        /// Print case trees with their arms, not as `case x of …`; with
        /// `--core`, print implicit arguments and types as well
        #[arg(long)]
        full: bool,
        /// Print each term as the kernel's own tree (Rust's Debug form), every
        /// node visible — the `done`/`pure` wrappers the readable form hides
        /// included — for explaining a hash move
        #[arg(long)]
        raw: bool,
        /// Print each term as the core term it is, on one line, with names
        /// but no notation: a bind as `Effect.bind m (x => …)` rather than
        /// `let x := m; …`, the `doneIn`/`doneD` wrappers, handlers, lifted
        /// matches' calls and case trees' arms all written out. Implicit
        /// arguments and types (annotations, a `let`'s, an equation's) are
        /// left out unless `--full` is given too; source locations always
        /// are (`--raw` shows those)
        #[arg(long, conflicts_with = "raw")]
        core: bool,
        /// Also list the helpers the elaborator lifted out of the declaration
        /// (`NAME.%match1`, `NAME.%if1`, …), with their hashes
        #[arg(long)]
        helpers: bool,
        /// Print, after `value: …`, what the runtimes run for it as
        /// `run: …`, or `run: (the value)` when it has no run body of its
        /// own. Run bodies (a local definition's calls routed through run
        /// twins, say) are trusted, not checked against the value
        #[arg(long)]
        run: bool,
        /// NAME is in the standard library, not the project
        #[arg(long)]
        std: bool,
        /// The project folder, if not the folder you're in or the nearest
        /// one above it
        #[arg(long, conflicts_with = "std")]
        project: Option<PathBuf>,
        #[command(flatten)]
        cache: CacheArgs,
    },
    /// What a definition's array changes cost, side by side: its time
    /// function, the last-use analysis's verdict at each call that changes
    /// an array (in place or a copy, and why), and the copies the machine
    /// makes when the file's `main` runs. Also for each helper lifted out of
    /// it (`NAME.%match1`), with its body as the analysis and the runtime
    /// read it. `main` runs with no input and its output isn't shown
    Verdicts {
        /// The `.sw` file, checked as `check FILE` checks it
        file: PathBuf,
        /// The definition's full name (`Main.f`)
        name: String,
    },
    /// Stage N0 of docs/proposals/native-compilation.md: JIT-compile the
    /// Cranelift spike, check it and print its measurements. Needs a build
    /// with the `native` feature (`cargo build --release -p stitchwort-cli
    /// --features native`)
    NativeSpike {
        /// How many calls of `sum(20)` to time for the per-call cost
        #[arg(long, default_value_t = 1_000_000)]
        rounds: u64,
        /// Where compiled code goes: `system` (cranelift-jit's own memory)
        /// or, on macOS on Apple Silicon, `map-jit` (the default there)
        #[arg(long)]
        memory: Option<String>,
    },
}

#[derive(Subcommand)]
enum Command {
    /// Type-check source files, or namespaces of the project, each with every
    /// namespace under it (all of them if none are named)
    Check {
        /// Files (a name ending in `.sw`, or with a `/`), or namespaces of
        /// the project, each with every namespace under it (`Day04` also
        /// checks `Day04.Proofs`, not `Day040`); not both
        targets: Vec<String>,
        /// Check only the namespaces named, not the namespaces under them
        /// (`Day04` without `Day04.Proofs`), and what they import, as
        /// imports are always checked or loaded from the cache. For a
        /// namespace with many sub-namespaces, such as a commit hook's
        /// check of one edited file, in a project (not with `--std`)
        #[arg(long, conflicts_with_all = ["std", "only", "fix"])]
        exact: bool,
        /// Make an open goal (`?`) an error, so a check with one fails. By
        /// default an open goal is a warning (D3817); `check: open-goals:
        /// error` in `stitchwort.yaml` does the same for a project. Only
        /// open goals: other warnings stay warnings
        #[arg(long)]
        strict: bool,
        /// The targets are standard library files or folders, not a
        /// project's: `Nat/Arith.sw`, `Nat`, or `Std.Nat.Arith`. Each is
        /// checked in full, theorem bodies included, with the files it
        /// needs, from the library `--std-dir` names (or the usual one).
        /// The named files' tests are checked too (not run: `test --std`
        /// runs them), so those files are checked afresh each time; the
        /// files they need come from the check cache. A library file is
        /// only checked when something needs it, so `check FILE` of a
        /// program that doesn't use an edited library file doesn't see it.
        /// With --counterexamples, the theorems the named files declare are
        /// searched, not those of the files they need
        #[arg(
            long,
            requires = "targets",
            conflicts_with_all = ["project", "index", "only"]
        )]
        std: bool,
        /// With --std: also print the warnings the core and the library
        /// files give (programs never see them), and a count by code and
        /// file. Checks every file in full, without the check cache, since
        /// a file the cache answers for has no warnings to give. Without
        /// --std it changes nothing: a check of your own files always
        /// prints their warnings
        #[arg(long)]
        warnings: bool,
        /// The project folder (the one with `stitchwort.yaml`), if not the
        /// folder you're in or the nearest one above it
        #[arg(long)]
        project: Option<PathBuf>,
        /// Also write the code navigation index (JSON; see
        /// docs/proposals/code-navigation.md) to this file, or to standard
        /// output for `-`. One file or any number of namespaces
        #[arg(long, value_name = "FILE")]
        index: Option<String>,
        /// Check only this theorem (its full name; repeat the option, or
        /// separate names with commas, for several), and the theorems it
        /// needs, in the namespaces named (each with every namespace under
        /// it), or in its own namespace if none is; or in the files named,
        /// if they are in no project. The other theorems of those
        /// namespaces or files are not checked, and the output says how
        /// many were. Everything that isn't a theorem is checked as usual.
        /// Doesn't apply with `--std`
        #[arg(
            long,
            value_name = "THEOREM",
            value_delimiter = ',',
            conflicts_with_all = ["index", "counterexamples"]
        )]
        only: Vec<String>,
        /// Replace each `rewrite repeatedly` in the files checked by the
        /// `rewrite` steps it made (`rewrite r1, r2 then t`), writing the
        /// files back. Checks without the check cache, which skips what it
        /// answers for. A call that rewrites differently in the cases it is
        /// checked in (under `cases then`) is left as it is, and listed
        #[arg(long, conflicts_with_all = ["index", "counterexamples"])]
        expand_repeatedly: bool,
        /// Replace each walk (`byWalking [lemmas] then t`) in the files
        /// checked by the chain of lemmas it stands for, writing the files
        /// back, and print which lemma each walk used at each call. A walk
        /// that stops is written as far as it got, with `?` where it
        /// stopped. Checks without the check cache
        #[arg(long, conflicts_with_all = ["index", "counterexamples"])]
        expand_walk: bool,
        /// Replace each `byFacts` in the files checked by the term it found
        /// (`imp h.left`), writing the files back. A `byFacts` that left a
        /// part to `then t`, or used an equation's field, is left as it is.
        /// Checks without the check cache
        #[arg(long, conflicts_with_all = ["index", "counterexamples", "expand_walk", "expand_repeatedly"])]
        expand_facts: bool,
        /// With --expand-walk or --expand-facts: print each file's expanded
        /// text on standard output instead of writing it back, leaving the
        /// file unchanged. A walk's trace lines then go to standard error,
        /// so standard output is just the file text
        #[arg(long)]
        stdout: bool,
        #[command(flatten)]
        counterexamples: CounterexampleArgs,
        #[command(flatten)]
        cache: CacheArgs,
        /// Also use check-cache entries carried over from another build of
        /// Stitchwort: ones it wrote from the same source, when its kernel
        /// side (`crates/core` and what that is built with) is this
        /// build's. This kernel accepted their terms, but this build's
        /// elaborator hasn't confirmed they are what the source now means:
        /// a new error, warning or reading of a statement can be hidden
        /// until a check without this option. The output says how many were
        /// carried over (docs/proposals/check-cache-across-updates.md). Also
        /// on with STITCHWORT_CARRY_OVER=1 when standard error is a terminal
        #[arg(long, conflicts_with_all = ["std", "expand_repeatedly", "expand_walk", "expand_facts", "no_cache"])]
        carry_over: bool,
        /// Check every check-cache entry used again with the kernel, rather
        /// than trusting it: its terms go through the kernel's checks, and
        /// only elaboration is skipped. No namespace is left out unloaded.
        /// An entry the kernel refuses is elaborated instead. The output
        /// says how many were checked again, and how many refused. With
        /// --carry-over, the entries carried over are checked too (those
        /// from a build with another kernel side always are)
        #[arg(long, conflicts_with_all = ["std", "expand_repeatedly", "expand_walk", "expand_facts", "no_cache"])]
        recheck: bool,
        /// Check the check cache itself: elaborate every namespace and every
        /// proof as --no-cache does, and compare each with what the cache
        /// holds for it. An entry or proof record that isn't what checking
        /// gives is an error (E-CACHE-STALE), so the check fails. Writes
        /// nothing; one job. For a project's namespaces: it does nothing for
        /// a file
        #[arg(long, conflicts_with_all = ["std", "expand_repeatedly", "expand_walk", "expand_facts", "no_cache", "recheck", "carry_over"])]
        verify_cache: bool,
        /// After the check, print stderr tables of where the time went: each
        /// namespace (a cached one is marked, not timed), then each
        /// declaration checked with its elaboration, kernel and total time,
        /// slowest first. `--timings=N` lists the N slowest declarations,
        /// `--timings=all` every one; 20 without a value
        #[arg(
            long,
            value_name = "all|N",
            num_args = 0..=1,
            require_equals = true,
            default_missing_value = "20",
            value_parser = parse_timings
        )]
        timings: Option<usize>,
        /// Check a project with N workers side by side: they fill the check
        /// cache, then the check runs as with one job over what they wrote,
        /// so its messages and result are the same. With --no-cache their
        /// entries are kept in memory for the run. One job, whatever this
        /// says, with --recheck, --carry-over, --only, --no-project-cache,
        /// the --expand options or a file. `auto` (the default) is the
        /// cores, at most 8 and one per 2 GB of memory. Also
        /// STITCHWORT_JOBS; `--jobs 1` runs one job
        #[arg(short = 'j', long, value_name = "N", value_parser = parse_jobs)]
        jobs: Option<usize>,
        /// Apply the fixes the checker is certain of, check again, and
        /// repeat until none is left, a round changes nothing, or 5 rounds
        /// have been made. Today those are: `import` for an unknown name
        /// (E-UNKNOWN-NAME), the missing arms of a `match`
        /// (E-NONEXHAUSTIVE; the new arms' bodies are `?`, one arm each,
        /// never the or-pattern alternative) and `some` in a refutable
        /// `for` pattern (E-FOR-REFUTABLE). A fix marked `check` (a nearest
        /// name for an unknown field, `filterMap` to `map`) is never
        /// applied, and nor is a lint's: `lint --fix` does those, each tried
        /// first. Prints each change (file:line, code, what), then what
        /// `check` still reports; exits as `check` does on the final state.
        /// Files or namespaces of the project, not `--std`
        #[arg(
            long,
            conflicts_with_all = ["std", "index", "only", "counterexamples", "expand_repeatedly", "expand_walk", "expand_facts", "stdout"]
        )]
        fix: bool,
        /// With --fix: print the diff of the first round and write nothing
        /// (the later rounds need the files written; run without it to
        /// see them)
        #[arg(long, requires = "fix")]
        dry_run: bool,
        /// With --fix: print the result as JSON (version 1, as `lint --fix
        /// --json`): `applied`, `rounds`, `files` (a diff each) and
        /// `remaining`, the diagnostics `check` still reports
        #[arg(long, requires = "fix")]
        json: bool,
    },
    /// Report the lints, style suggestions with fixes (docs/syntax.md,
    /// "Lints"): what `check` reports, with every lint shown at its level,
    /// hints too. Fails if a lint at level `warning` or `error` fires, so
    /// a clean run can be required
    Lint {
        /// Files (a name ending in `.sw`, or with a `/`), or namespaces of
        /// the project, each with every namespace under it (all of them if
        /// none are named); not both. With --std: library files or folders
        /// (`Nat/Arith.sw`, `Nat` or `Std.Nat.Arith`, with everything
        /// under them), all of the library if none are named
        targets: Vec<String>,
        /// The targets are the standard library's: list the lints its files
        /// give, which `check` never shows (they are pinned for programs),
        /// without the check cache; the files they need are loaded but
        /// their lints not listed. Reads the library `--std-dir` names (or
        /// the usual one). With --fix, changes the library's source (see
        /// --std-root), each fix tried on an edited copy of it, as the
        /// fix's class promises, judged by declaration hashes: a convertible
        /// fix may move one if the kernel finds the new declaration
        /// convertible with the old, and proved-equal ones are skipped
        /// unless the whole library is the target
        #[arg(long, conflicts_with = "project")]
        std: bool,
        /// With --std --fix: the library's source folder (default:
        /// `crates/elab/src/std` here or above)
        #[arg(long, value_name = "DIR", requires = "std")]
        std_root: Option<PathBuf>,
        /// The project folder, if not the folder you're in or the nearest
        /// one above it
        #[arg(long)]
        project: Option<PathBuf>,
        #[command(flatten)]
        cache: CacheArgs,
        /// Check with N workers side by side, as `check --jobs`
        #[arg(short = 'j', long, value_name = "N", value_parser = parse_jobs)]
        jobs: Option<usize>,
        /// Apply the fixes, each tried first with the promise its class
        /// makes: alone, those of warning-level lints that keep meaning
        /// (same term, same statement, convertible); `--fix=NAME`, every
        /// fix of that lint, proved-equal ones too; `--fix=NAME,NAME`, those
        /// of each lint named (also `--fix=NAME --fix=NAME`). In a theorem's statement
        /// only same-term fixes are applied (and `theorem-binders`); fixes in
        /// excluded files are left alone. A plain `--fix` leaves hints
        /// alone and says how many it found and which `--fix=NAME` fixes
        /// them. Each fixed declaration is formatted if it was
        /// formatted before the fix, and so are the imports a fix changed
        /// if they were; others are left as the fix wrote them, with a
        /// `not formatted:` line each. Errors left in what was
        /// checked are printed as `check`
        /// prints them: fixes are found in each declaration that checks, not
        /// in one that doesn't. With targets, only they, the
        /// namespaces that use them and what those use are checked, so a
        /// failure elsewhere doesn't stop a fix. Exit status: 0
        /// done, 1 a problem no fix accounts for, or an error in what was checked (what earlier rounds kept stays written), 2
        /// refused
        #[arg(long, value_name = "NAME", num_args = 0..=1, require_equals = true,
              default_missing_value = "", action = clap::ArgAction::Append)]
        fix: Vec<String>,
        /// With --fix: print the diff, and write nothing
        #[arg(long, requires = "fix")]
        dry_run: bool,
        /// With --fix: print the result as JSON (version 1). With --std
        /// alone: print the library's lints and declaration hashes as JSON
        #[arg(long)]
        json: bool,
        /// With --std --json (for the `--std --fix` trial's own use): add
        /// the old terms of the declarations FILE lists (a JSON array of
        /// full names) to the output, as `terms`
        #[arg(long, value_name = "FILE", requires = "std", hide = true)]
        terms_of: Option<PathBuf>,
        /// With --std --json (for the `--std --fix` trial's own use): FILE
        /// is a `terms` of another reading of the library; add to the
        /// output, as `convertible`, whether each of its declarations is
        /// convertible with the one this reading has
        #[arg(long, value_name = "FILE", requires = "std", hide = true)]
        old_terms: Option<PathBuf>,
    },
    /// Explain a diagnostic code (`E-TYPE-MISMATCH`): what it means, an
    /// example that gives it and the fixed example (`docs/codes/`). A code
    /// without an explanation yet says so and exits 0; a code that doesn't
    /// exist exits 1 with the nearest ones. `--list` lists every code with
    /// its title
    Explain {
        /// The code, such as `E-PARSE`
        code: Option<String>,
        /// List every code with its title, instead
        #[arg(long)]
        list: bool,
        /// With `--list`, print JSON (version 1): `codes`, each with `code`,
        /// `title` (null if there is no explanation yet) and `explained`
        #[arg(long, requires = "list")]
        json: bool,
    },
    /// Print the guide for an AI agent writing Stitchwort (the language's
    /// shape, how to prove, the agent tools). It is built into the
    /// compiler, so it matches this version; its first line names it
    AgentGuide,
    /// Make a new project folder NAME with `stitchwort.yaml` and a first
    /// namespace. With `--agent`, also an `AGENTS.md` that tells an AI agent
    /// to run `stitchwort agent-guide` and lists the key commands
    New {
        /// The folder to create (empty or not yet there); its name gives the
        /// namespace (`my-shop` is `MyShop`)
        name: PathBuf,
        /// Also write `AGENTS.md`
        #[arg(long)]
        agent: bool,
    },
    /// Print the version, where the standard library is read from, and a
    /// fingerprint of its files: which copy a run uses isn't otherwise
    /// visible
    Version {
        /// Print the result as JSON (version 1)
        #[arg(long)]
        json: bool,
    },
    /// Print an embedded standard library file (`List/Toolkit.sw`;
    /// `core/Int.sw` is a file of the core), as the index's `std` markers name them
    StdSource { path: String },
    /// Run tests, reusing cached results where nothing they depend on has
    /// changed: a file's, or a namespace's (with every namespace under it,
    /// and those they use), or the whole project's. Each target that has no
    /// tests, and a project that has none, is a warning and a failure
    Test {
        /// Files (a name ending in `.sw`, or with a `/`), or namespaces of
        /// the project, each with every namespace under it (all of them if
        /// none are named); not both. Each target's tests run, and the
        /// command fails if any target fails
        targets: Vec<String>,
        /// Make an open goal (`?`) an error, so a check with one fails. By
        /// default an open goal is a warning (D3817); `check: open-goals:
        /// error` in `stitchwort.yaml` does the same for a project. Only
        /// open goals: other warnings stay warnings
        #[arg(long)]
        strict: bool,
        #[command(flatten)]
        cache: CacheArgs,
        /// The project folder, if not the folder you're in or the nearest
        /// one above it
        #[arg(long)]
        project: Option<PathBuf>,
        /// Run the tests on the reference evaluator (the type checker's own,
        /// which is much slower) instead of native code or the machine
        #[arg(long)]
        reference: bool,
        /// Run the tests on the machine (the bytecode runtime) instead of
        /// as native code
        #[arg(long, conflicts_with_all = ["reference", "native"])]
        machine: bool,
        /// Native code is already the default: run the tests as native code,
        /// compiled together. This only makes that explicit; a test that
        /// can't run natively still runs on the machine, with the same
        /// outcome. Fails in a build without the `native` feature
        #[arg(long, conflicts_with = "reference")]
        native: bool,
        /// Say on standard error what ran natively, and why anything didn't
        #[arg(long, conflicts_with_all = ["reference", "machine"])]
        verbose: bool,
        /// Run every test afresh and compare each result with the cached
        /// one, failing on any that differs; the cache is not written. A
        /// check that the cache's key covers everything a result depends on.
        /// It runs the same way a plain `test` does (so it compares with what
        /// that cached), or the way `--machine` or `--reference` says
        #[arg(long, conflicts_with = "no_cache")]
        verify_cache: bool,
        /// Run only the test with this name (as written between the quotes
        /// in `test "name" := …`)
        #[arg(long, value_name = "NAME")]
        only: Option<String>,
        /// Print the results as one JSON object on standard output, for
        /// editors: `{"ok", "tests": [{"namespace", "name", "outcome"
        /// ("passed", "failed" or "unfinished"), "cached", "file", "line",
        /// "column", "message", "failure"?}]}`
        #[arg(long)]
        json: bool,
        /// The targets are standard library files or folders, not a
        /// project's: `Nat/Arith.sw`, `Nat` or `Std.Nat.Arith`. Runs the
        /// `test`s declared in those files only (not those of the files
        /// they need), after checking them in full without the check
        /// cache, so it takes seconds to a minute. They run on the
        /// reference evaluator unless `--machine` or `--native` (with
        /// `--verbose`, if wanted) says otherwise; no results are cached.
        /// From the library `--std-dir` names (or the usual one). Takes
        /// `--only` and `--json`
        #[arg(
            long,
            requires = "targets",
            conflicts_with_all = ["project", "verify_cache"]
        )]
        std: bool,
    },
    /// Type-check a file, then run its `main`; or run a function of the
    /// project by its full name (`Day05.main`). A project function needn't
    /// be called `main`: any of type `() → ()` whose abilities are among
    /// `IO`, `Fail` and `Partial` runs (`Day05.runPart1`). Reads
    /// standard input and writes standard output. The program runs as native code where it
    /// compiles to it, else on the machine, with a warning saying why
    Run {
        /// A file, or the full name of a function in the project: any
        /// `() → ()` function with abilities among `IO`, `Fail` and
        /// `Partial`, not only `main`
        target: String,
        /// Make an open goal (`?`) an error, so a check with one fails. By
        /// default an open goal is a warning (D3817); `check: open-goals:
        /// error` in `stitchwort.yaml` does the same for a project. Only
        /// open goals: other warnings stay warnings
        #[arg(long)]
        strict: bool,
        /// Compile the program to JavaScript and run it with Node.js (`node`
        /// on the PATH), which is much faster. The trace of host calls that
        /// `STITCHWORT_TRACE_HOST=1` prints on every other runner isn't
        /// available with it
        #[arg(long)]
        js: bool,
        /// Run on the reference evaluator (the type checker's own, which is
        /// much slower and recurses less deeply) instead of native code
        #[arg(long, conflicts_with_all = ["js", "machine"])]
        reference: bool,
        /// Run on the machine (the bytecode runtime) instead of native code.
        /// With --profile, profile the machine's run, which also counts each
        /// definition's calls, who called each of the top five rows most, and
        /// the array copies the run made and which definitions made them
        #[arg(long, conflicts_with_all = ["js", "reference", "native"])]
        machine: bool,
        /// Native code is already the default. With this, don't fall back to
        /// the machine: stop with an error if the program, or this host,
        /// can't run natively (or, with --profile, be profiled natively).
        /// Fails in a build without the `native` feature
        #[arg(long, conflicts_with_all = ["js", "reference", "machine"])]
        native: bool,
        /// Say on standard error what ran natively, and why anything didn't
        #[arg(long, conflicts_with_all = ["js", "reference", "machine"])]
        verbose: bool,
        /// After the run, print on standard error where its time went: each
        /// definition's self and total time, sampled every millisecond, most
        /// self time first. The program is built to a temporary native
        /// executable and sampled with samply (https://github.com/mstange/samply),
        /// which must be on the PATH. Where it can't be (no samply, or a
        /// program that doesn't compile to native code), it's profiled on
        /// the machine instead, with a warning. An interrupted run (Ctrl-C,
        /// `timeout`) prints the profile so far
        #[arg(long, conflicts_with_all = ["js", "reference", "alloc_trace"])]
        profile: bool,
        /// With --profile, how many definitions to show, most self time
        /// first (0 for all)
        #[arg(long, value_name = "N", default_value_t = 25, requires = "profile")]
        profile_top: usize,
        /// The project folder, if not the folder you're in or the nearest
        /// one above it
        #[arg(long)]
        project: Option<PathBuf>,
        /// Write the allocation trace (`alloc`, `reuse`, `inc`, `dec`,
        /// `free` of constructor cells, identities numbered by first
        /// appearance) to FILE. Only in a build with the `alloc-trace`
        /// feature; for comparing native code with the machine, which runs
        /// the program unless `--native` is given
        #[arg(long, hide = true, value_name = "FILE", conflicts_with_all = ["js", "reference"])]
        alloc_trace: Option<PathBuf>,
        #[command(flatten)]
        cache: CacheArgs,
        /// The program's arguments, after `--`, which `IO.args` gives:
        /// `stitchwort run Main.main -- 11 7`
        #[arg(last = true, value_name = "ARGS")]
        args: Vec<String>,
    },
    /// List the axioms definitions or theorems depend on, directly or
    /// through what they use, one per line, sorted (today only `Quot.sound`).
    /// A definition that uses none is reported as such; that does not mean
    /// the term computes to data in the kernel (a proof built from
    /// `Quot.ind` can still be stuck). With several names, each is reported
    /// under its own heading. In a project only the names' namespaces and
    /// what they import are checked: errors there are reported and fail the
    /// command, errors elsewhere are not
    Axioms {
        /// A file, or the full name of a definition in the project
        /// (`Main.total`)
        target: String,
        /// The definitions' names in the file, when the target is a file;
        /// more full names, when it is a definition in the project
        names: Vec<String>,
        /// The project folder, if not the folder you're in or the nearest
        /// one above it
        #[arg(long)]
        project: Option<PathBuf>,
        #[command(flatten)]
        cache: CacheArgs,
    },
    /// Check that theorems can be trusted, as a proof lane does before it
    /// reports (SW-912): each fails if it depends on an axiom beyond the
    /// allowed ones or is unfinished (it, or something it uses, has a `?`),
    /// and warns if no input the counterexample search made satisfied its
    /// hypotheses (it may be vacuous). Exits with status 1 if any theorem
    /// fails, or with --strict if any warns. With --coverage it
    /// reports which definitions have theorems about them instead
    Audit {
        /// Files, or namespaces (each with every namespace under it) or full
        /// theorem names of the project (all of its theorems if none are
        /// named), or a program's `main` in full (`Shop.Desk.main`), for
        /// what it trusts; `Std` or `Std.List` for the
        /// standard library's. After one file, names of theorems in it
        targets: Vec<String>,
        /// Print JSON (one object: `ok`, `allowed_axioms`, `theorems`,
        /// `summary`) instead of text
        #[arg(long)]
        json: bool,
        /// Fail on warnings too
        #[arg(long)]
        strict: bool,
        /// The axioms allowed, comma-separated (`--allowed-axioms ''` for
        /// none), instead of the project's `audit: allowed-axioms:` or the
        /// default, `Quot.sound`
        #[arg(long, value_name = "LIST")]
        allowed_axioms: Option<String>,
        /// Don't search for counterexamples (no vacuity warnings)
        #[arg(long)]
        no_search: bool,
        /// The time each theorem's search may take, as `500ms` or `2s`
        /// (by default the limit is evaluation steps, not time: about 2s of
        /// them, after up to 1500 inputs)
        #[arg(long, value_name = "TIME", value_parser = parse_millis)]
        counterexample_budget: Option<u64>,
        /// Print a line for every theorem, not only those with findings
        #[arg(long)]
        verbose: bool,
        /// Explain what the program's `main` trusts beyond the kernel (the
        /// file's, or in a project the one in or under the namespace
        /// named), in place of the two or three lines that name it: each operation it
        /// can perform outside itself (`IO`'s, and the host's behind
        /// `IO.host`) with what the operation does, and each definition
        /// the runtime runs as code of its own
        #[arg(long)]
        trust: bool,
        /// Report proof coverage instead of auditing: each written
        /// definition (not a theorem, type, instance or test) of the named
        /// namespaces (the project's, outside the library, if none; `Std`
        /// for the library) is `proved` if a theorem's statement mentions
        /// it, `tested` if only a test's body or the statement of an
        /// `…Example` theorem does, `untouched` otherwise. Mentions in a
        /// proof or in another definition's body don't count, and only the
        /// named namespaces (with those under them and what they import) are
        /// searched for mentions: name a namespace of theorems or tests to
        /// have it count. In the library, its tests count. Lists untouched
        /// first, with the counts per namespace; with --json, one object
        /// (`namespaces`, `total`, `definitions`). Always exits with status 0
        #[arg(long)]
        coverage: bool,
        /// The project folder, if not the folder you're in or the nearest
        /// one above it
        #[arg(long)]
        project: Option<PathBuf>,
        #[command(flatten)]
        cache: CacheArgs,
    },
    /// Search the library's and the project's theorems, definitions and
    /// constructors by the shape of their type (docs/syntax.md, "Lemma
    /// search"). Exits with status 0 with results, 1 with none, 2 if the
    /// query doesn't elaborate
    Search {
        /// Comma-separated parts: a pattern (`_` any term, `?x` a named
        /// hole, a leading `⊢` for conclusions only), names the type must
        /// mention (`List.length`), and `"text"` the name must contain.
        /// Not with --at
        query: Option<String>,
        /// A file to search with the library, instead of the project
        file: Option<PathBuf>,
        /// The project folder, if not the folder you're in or the nearest
        /// one above it (with neither a file nor a project, the library
        /// alone)
        #[arg(long)]
        project: Option<PathBuf>,
        /// Instead of a query: for each theorem of NAMESPACE (in the file,
        /// or the project's), the library's lemmas and the project's
        /// outside it that already state it, so the theorem is a
        /// restatement (docs/syntax.md, "Lemma search"). Exits with
        /// status 0 whatever it finds
        #[arg(long, value_name = "NAMESPACE")]
        duplicates: Option<String>,
        /// Match the pattern against either side of conclusions stated as
        /// `=` or `Iff` (rewrite rules), conditional ones included
        #[arg(long)]
        rewrite: bool,
        /// Print JSON (version 1)
        #[arg(long)]
        json: bool,
        /// How many results to show
        #[arg(long, default_value_t = 10)]
        limit: usize,
        /// Also the library's hidden helpers (`%` in the name) and
        /// `…Example` theorems
        #[arg(long)]
        all: bool,
        /// Theorems only (with --definitions or --constructors: those too)
        #[arg(long)]
        theorems: bool,
        /// Definitions (functions and values) only, or with the others named
        #[arg(long)]
        definitions: bool,
        /// Constructors only, or with the others named
        #[arg(long)]
        constructors: bool,
        /// Only declarations in this namespace, written in full
        /// (`Std.List`, `Aoc.Year2021.Day16`; the library's also as `List`),
        /// or one inside it; repeat for more than one. With --at, the induction hypothesis and the
        /// goal's hypotheses are offered too
        #[arg(long = "in", value_name = "NAMESPACE")]
        within: Vec<String>,
        /// Append a line of JSON describing this search (the query, what it
        /// elaborated to, the results with their ranks, the time) to this
        /// file; also from the environment variable STITCHWORT_SEARCH_LOG
        #[arg(long, value_name = "FILE")]
        log: Option<PathBuf>,
        /// What closes the goal `?` at FILE:LINE[:COL] (or with --goal N, the
        /// file's N-th goal): lemmas applied to it, kernel-checked, and
        /// rewrites (docs/syntax.md, "What closes this ?")
        #[arg(long, value_name = "FILE:LINE[:COL]")]
        at: Option<String>,
        /// With --at FILE: the file's N-th goal, in source order
        #[arg(long, value_name = "N")]
        goal: Option<usize>,
        /// With --at: answer with the simplest closer alone if one closes
        /// the goal (`byComputing`, a hypothesis, `byDecision`, `arithmetic`, `algebra`,
        /// `cases`, in that order), as the editor's "Search for a proof"
        /// does, instead of searching
        #[arg(long)]
        simplest_first: bool,
        /// With --at: list the lemmas that close the goal even when a
        /// tactic closes it alone (otherwise only a few of this namespace
        /// or std, and no applicable lemmas or rewrites)
        #[arg(long)]
        lemmas: bool,
        /// With --at: how many matching declarations to try
        #[arg(long, value_name = "N", default_value_t = 50)]
        candidates: usize,
        /// How long the search may take, as `30s` or `500ms`, once the library
        /// and the project are loaded: comparing declarations (20s if not
        /// given), or with --at, comparing and checking (10s)
        #[arg(long, value_name = "TIME")]
        time: Option<String>,
        #[command(flatten)]
        cache: CacheArgs,
    },
    /// Without `--at`, every open goal (`?`) of the project and what relies
    /// on it or can't be checked until it is filled (docs/syntax.md, "Goals").
    /// With `--at`, the goal at a point of a proof, and the names in scope
    /// there: `⊢ goal` in a proof, `expected T` in program code
    /// (docs/syntax.md, "The goal at a point"). Exits with status 0 with an
    /// answer, 2 with none there or for a bad argument, 1 if the file
    /// doesn't parse
    Goal {
        /// Namespaces of the project, each with every namespace under it
        /// (`A` also takes `A.B`, not `AB`): list only the open goals in
        /// them, checking just these and what they use (as `check
        /// NAMESPACE…` does), not the whole project
        #[arg(conflicts_with_all = ["at", "summary"])]
        targets: Vec<String>,
        /// FILE:LINE[:COL], 1-based; without COL, the line's first
        /// character that isn't a blank
        #[arg(long, value_name = "FILE:LINE[:COL]")]
        at: Option<String>,
        /// Count the open goals per namespace, in the project's order, with
        /// the total, instead of listing them: for a book's chapters
        #[arg(long)]
        summary: bool,
        /// The answer as a JSON object (docs/syntax.md, "The goal at a
        /// point")
        #[arg(long)]
        json: bool,
        /// The project folder, if not the nearest one above the file
        #[arg(long)]
        project: Option<PathBuf>,
        #[command(flatten)]
        cache: CacheArgs,
    },
    /// Which declarations of the project refer to each NAME (a full name,
    /// or a short one that only one declaration has), read off the checked
    /// terms, not the text, so two namespaces that define the same short
    /// name are told apart. Listed by namespace, with FILE:LINE. With
    /// `--unused NAMESPACE…`, the definitions in those namespaces nothing
    /// else in the project refers to (tests and `…Example` theorems left
    /// out). With `--unused --dead`, the definitions no root reaches instead:
    /// the roots are tests, `…Example` theorems, declarations outside the
    /// namespaces, and each `--root NAME`. Exits with status 0 with an
    /// answer, 2 when a name is unknown or ambiguous (the candidates are
    /// listed), 1 if the project doesn't load (docs/syntax.md, "Who uses a
    /// declaration")
    Uses {
        /// Declarations to look up; with `--unused`, namespaces to list in
        #[arg(value_name = "NAME", required = true)]
        names: Vec<String>,
        /// List unused definitions of the namespaces instead
        #[arg(long)]
        unused: bool,
        /// With `--unused`, list the definitions no root reaches instead
        #[arg(long, requires = "unused")]
        dead: bool,
        /// With `--dead`, an extra root to reach from; may be repeated
        #[arg(long, value_name = "NAME", requires = "dead")]
        root: Vec<String>,
        /// The answer as a JSON object: version 1; `declarations`, each
        /// with `name` and `users` (`declaration`, `namespace`, `file`,
        /// `line`); with `--unused`, `unused` (`dead` with `--dead`)
        #[arg(long)]
        json: bool,
        /// The project folder, if not the nearest one above the current one
        #[arg(long)]
        project: Option<PathBuf>,
        #[command(flatten)]
        cache: CacheArgs,
    },
    /// What a declaration does: its header, doc, examples (tests and
    /// `…Example` theorems named after it) and theorems about it, or a
    /// namespace's docs and what it declares (docs/syntax.md, "Doc
    /// comments"). Exits with status 0 when the name is found, 1 when it
    /// isn't, 2 when it is more than one. With `--coverage`, how much of
    /// each namespace is documented instead (exit 0; 2 for an error)
    #[command(group(clap::ArgGroup::new("what").required(true).multiple(true).args(["name", "coverage"])))]
    Doc {
        /// A full name (`Std.List.filterMap`), a library name without `Std.`
        /// (`List.filterMap`), or a name of the project (as `import N (..)`
        /// sees it), or a namespace. With `--coverage`, the namespaces
        name: Option<String>,
        /// A file to read with the library, instead of the project. With
        /// `--coverage`, a namespace
        file: Option<PathBuf>,
        /// With `--coverage`, more namespaces
        #[arg(hide = true)]
        more: Vec<String>,
        /// Report how much is documented, from parsing alone: per namespace
        /// (none: the library, or the project's), the definitions, types,
        /// interfaces and abilities with a doc and with an example, the
        /// theorems with a doc (apart), the undocumented names (the library's; a
        /// project's with `--list`) and the
        /// `…Example` theorems that attach to nothing. Only `--|` docs count:
        /// a plain `--` comment is no doc
        #[arg(long)]
        coverage: bool,
        /// With `--coverage` on a project, also list the declarations without
        /// a doc. The library's report always lists them: documenting it all
        /// is the aim there, not in a project's code
        #[arg(long, requires = "coverage")]
        list: bool,
        /// The project folder, if not the folder you're in or the nearest
        /// one above it (with neither a file nor a project, the library
        /// alone). For a library name it adds the project's theorems
        #[arg(long)]
        project: Option<PathBuf>,
        /// Print JSON (version 1)
        #[arg(long)]
        json: bool,
        /// How many theorems about it to show; `0` for none, which also
        /// skips checking (no elaborated type)
        #[arg(long, default_value_t = 8, value_name = "N")]
        theorems: usize,
        #[command(flatten)]
        cache: CacheArgs,
    },
    /// Rename a local, hypothesis, function, theorem, type, constructor,
    /// field, interface method, ability operation or namespace everywhere in
    /// the project, moving the files named after a renamed namespace
    /// (docs/proposals/refactoring.md). The renamed project is
    /// checked first, and compared with the project now: its diagnostics,
    /// and the meaning (content hash) of every declaration. Only what can
    /// reach the renamed declaration is checked (its namespace, those that
    /// use it and what they use), so a failure elsewhere doesn't stop it.
    /// Written only if that finds no problem, or with `--anyway`. Where many namespaces
    /// must be checked again, as many workers as `check` uses check them
    /// side by side first (STITCHWORT_JOBS; not with --no-cache), with the
    /// same result. A data type's, constructor's and field's names are part
    /// of its hash, so for those the hashes are compared with the old names
    /// put back; a derived `Show` prints the new names, which a note says.
    /// The case of a name is the parser's (a local, field or operation
    /// lowercase, a type, constructor or namespace uppercase). `--anyway`
    /// also overrides the refusals where the edits can still be made as text
    /// (a name in the wrong case, a project that can't be checked or
    /// has a file that doesn't parse, a place that can't be edited, which is
    /// listed). Exit status: 0 renamed
    /// cleanly, 1 problems and nothing written, 2 refused or not understood
    /// (nothing written; `--anyway` doesn't override a target not found, a
    /// new name that isn't one identifier or is a keyword, a kind of name not
    /// supported, or edits to the standard library), 3 written with
    /// problems or refusals left to fix
    Rename {
        /// A declaration's full name (`Shop.step`, a type's `Shop.Shape`, a
        /// constructor's `Shop.Shape.Circle`, a field's `Shop.Pt.x`, an
        /// operation's `Shop.Ask.ask`), a namespace's (`Shop.Report`: its
        /// files named after it move), or a position in a project file,
        /// `src/shop.sw:12:5` (line and column from 1): a declaration's name,
        /// a use of it, a local's binder or use, or a namespace in a
        /// `namespace` or `import` line
        target: String,
        /// The new name: one identifier, not a keyword, in the case the
        /// parser wants for its kind (lowercase for a local, field or
        /// operation; uppercase for a type, constructor or namespace; either
        /// for a function or theorem)
        new_name: String,
        /// Write the edits even if the check finds problems or the rename is
        /// refused where text can still be edited, and list them as what is
        /// left to fix by hand
        #[arg(long)]
        anyway: bool,
        /// Write nothing: list the edits, and the problems
        #[arg(long)]
        dry_run: bool,
        /// Print the result as JSON (version 1)
        #[arg(long)]
        json: bool,
        /// The project folder, if not the folder you're in or the nearest
        /// one above it
        #[arg(long)]
        project: Option<PathBuf>,
        #[command(flatten)]
        cache: CacheArgs,
    },
    /// Developer tool for sweeps: try edits on the checked project, or an
    /// edited copy of the standard library, and list the new diagnostics and
    /// the declarations whose content hash moved. Writes nothing unless
    /// `--apply`. Exit status: 0 nothing found, 1 problems, 2 refused
    #[command(hide = true)]
    TrialEdits {
        /// JSON: a list of edits (or an object with an `edits` list, as
        /// `rename --dry-run --json` prints). An edit is `{file, line,
        /// column, endLine, endColumn, newText}` (from 1), or `{file, text}`
        /// to replace a whole file
        edits: Option<PathBuf>,
        /// Accept a theorem's changed proof if its statement (type hash)
        /// held; definitions must keep their hash. Default: every
        /// declaration keeps its hash
        #[arg(long)]
        same_statement: bool,
        /// Accept any declaration whose hash with its proofs left out held:
        /// only proofs changed, a theorem's or those a definition embeds
        /// (its statement still says the same, and it computes the same)
        #[arg(long, conflicts_with = "same_statement")]
        proofs_only: bool,
        /// Write the edited files if nothing was found
        #[arg(long)]
        apply: bool,
        /// With `--apply`, write them even if problems were found
        #[arg(long, requires = "apply")]
        anyway: bool,
        /// Print the result as JSON (version 1)
        #[arg(long)]
        json: bool,
        /// With the global `--std-dir EDITED`: compare the whole library as
        /// `EDITED` has it with the library as it was, from this directory
        /// (default: what the environment picks without `--std-dir`)
        #[arg(long, value_name = "DIR")]
        std_before: Option<PathBuf>,
        /// The project folder, if not the folder you're in or the nearest
        /// one above it
        #[arg(long)]
        project: Option<PathBuf>,
        #[command(flatten)]
        cache: CacheArgs,
    },
    /// Developer tool: print the content hashes of declarations (their
    /// names, or all of them): the hash, the hash of the statement alone,
    /// the kind and the full name. Given names, it checks only the namespaces
    /// (with `--std`, the library files) they are in and what those use
    #[command(hide = true)]
    Hash {
        /// Full names, of declarations or namespaces; a name includes what is
        /// declared under it. With `--std`, library files too (`Nat/Arith.sw`,
        /// `Std.Nat.Arith`)
        names: Vec<String>,
        /// Hash the standard library instead of the project
        #[arg(long)]
        std: bool,
        /// Print JSON (version 1)
        #[arg(long)]
        json: bool,
        /// With --json, list the declarations each definition mentions
        #[arg(long, requires = "json")]
        uses: bool,
        /// With --std --json, also list the library's warnings and where
        /// they are
        #[arg(long, requires_all = ["std", "json"])]
        warnings: bool,
        /// The project folder, if not the folder you're in or the nearest
        /// one above it
        #[arg(long)]
        project: Option<PathBuf>,
        #[command(flatten)]
        cache: CacheArgs,
    },
    /// Developer tools for measuring the implementation (not a stable interface)
    #[command(hide = true, subcommand)]
    Dev(DevCommand),
    /// Developer tools that rewrite many declarations, writing only what
    /// the trial check accepts
    #[command(hide = true, subcommand)]
    Sweep(SweepCommand),
    /// The deletion oracle: try deleting each `.read`, or replacing each
    /// build helper by its proof, and check what the edit does
    #[command(hide = true, subcommand)]
    Oracle(OracleCommand),
    /// Format source files in place: indentation, spacing, blank lines and brackets, in the house style. Prints the files it changed
    Fmt {
        /// Files (`.sw`) or folders to format; `-` reads standard input and
        /// writes standard output. None: the project's sources
        files: Vec<PathBuf>,
        /// Write nothing; list the files that would change, and exit with
        /// status 1 if any would
        #[arg(long)]
        check: bool,
        /// The project folder, if not the folder you're in or the nearest
        /// one above it
        #[arg(long)]
        project: Option<PathBuf>,
    },
    /// Evaluate an expression in the context of a file
    Eval {
        file: PathBuf,
        expr: String,
        #[command(flatten)]
        cache: CacheArgs,
    },
    /// Start an interactive session, optionally with a file loaded
    Repl { file: Option<PathBuf> },
    /// Run the language server, speaking LSP on standard input and output
    /// (docs/proposals/language-server.md). STITCHWORT_STARTUP_WORKERS
    /// (`off`, `auto` or a number; `auto` by default) fills a project's check cache
    /// with that many workers when it is opened, as the editor's
    /// `startupWorkers` setting does
    Lsp,
    /// Build a standalone executable that runs a file's `main`, a project
    /// folder's (its one namespace with a `main`), or a function of the
    /// project by its full name (`Rogue.main`; any `() → ()` function with
    /// abilities among `IO`, `Fail` and `Partial` will do, as for
    /// `run`), and needs neither
    /// `stitchwort` nor the source. It links with the system's C compiler
    /// (`$CC`, or `cc`). With --js, extract a file's exports, or a
    /// namespace's, to JavaScript instead
    Build {
        /// A file, a project folder, or the full name of a function in the
        /// project (not only `main`; see above); with --js, a file or a
        /// namespace of the project
        target: String,
        /// Refuse to build while an open goal (`?`) is among what is
        /// built. By default a program with holes is built, with a
        /// warning, and stops with a message if it reaches one that stands
        /// for data (D3818). Only open goals: other warnings stay warnings
        #[arg(long)]
        strict: bool,
        /// Generate an ES module and TypeScript declarations
        #[arg(long)]
        js: bool,
        /// The executable to write (default: the file's, folder's or
        /// namespace's name, in this folder); with --js, the output
        /// directory (default: this folder)
        #[arg(short, long)]
        out: Option<PathBuf>,
        /// With --js, also write a source map (`NAME.js.map`) from the
        /// generated module to the `.sw` source, one entry per definition,
        /// and refer to it from the module
        #[arg(long, requires = "js")]
        source_map: bool,
        /// Native code is already the default. With this, don't fall back to
        /// the machine: fail if `main` or a function it reaches can't be
        /// compiled to native code. Fails in a build without the `native`
        /// feature
        #[arg(long, conflicts_with_all = ["js", "machine"])]
        native: bool,
        /// Build the machine's executable instead of native code
        #[arg(long, conflicts_with_all = ["js", "native"])]
        machine: bool,
        /// Make the program faster, for a slower build. Needs clang: the one
        /// on the PATH, or the one `STITCHWORT_CLANG` names. The program
        /// does the same as without it. Like --native, it never builds the
        /// machine's executable instead
        #[arg(long = build::OPTIMIZE, conflicts_with_all = ["js", "machine", "pc_map"])]
        optimize: bool,
        /// Say on standard error what was compiled, and why anything wasn't
        #[arg(long, conflicts_with_all = ["js", "machine"])]
        verbose: bool,
        /// With --native, each compiled body counts its own entries, which
        /// a runtime built with the `call-counts` feature reports when
        /// `STITCHWORT_CALL_COUNTS` is set (`task profile:native`). With
        /// the usual runtime it does nothing but slow the program
        #[arg(long, requires = "native")]
        count_bodies: bool,
        /// With --native, also write OUT.pcmap.json: for each compiled
        /// body, which bytecode instruction, and which part of it (checks,
        /// reference counts, calls, its own work), each stretch of its
        /// machine code is for, for `task profile:native --by-instruction`.
        /// The code is the same as without it
        #[arg(long, requires = "native")]
        pc_map: bool,
        /// After the build, print on standard error the time each phase
        /// took (loading and checking, lowering, code generation,
        /// linking or writing), wall and CPU. Changes nothing else
        #[arg(long)]
        timings: bool,
        /// The project folder, if not the folder you're in or the nearest
        /// one above it
        #[arg(long)]
        project: Option<PathBuf>,
        #[command(flatten)]
        cache: CacheArgs,
    },
}

impl Command {
    /// Whether it runs the program or tests as native code: asked for with
    /// `--native`, or by default.
    fn runs_natively(&self) -> bool {
        match self {
            Command::Run { native, .. } | Command::Test { native, .. } => {
                *native || self.runs_natively_if_possible()
            }
            _ => false,
        }
    }

    /// Whether it runs natively unless it can't: `run` and `test` with no
    /// runner flag and nothing that only the machine does.
    fn runs_natively_if_possible(&self) -> bool {
        matches!(
            self,
            Command::Run {
                native: false,
                machine: false,
                js: false,
                reference: false,
                profile: false,
                alloc_trace: None,
                ..
            } | Command::Test {
                native: false,
                machine: false,
                reference: false,
                std: false,
                ..
            }
        )
    }

    /// Whether running it reads the standard library. `fmt` doesn't; `lsp`
    /// reads it after `initialize`, so that it can say why to the editor.
    fn needs_std(&self) -> bool {
        !matches!(
            self,
            Command::Fmt { .. } | Command::Lsp | Command::Dev(DevCommand::OverflowStack { .. })
        )
    }
}

/// `check --counterexamples` (docs/proposals/counterexample-search.md
/// §7.3, D1159).
#[derive(clap::Args, Default)]
struct CounterexampleArgs {
    /// Also search every theorem's statement for a counterexample, its
    /// proof checked or not, and print each one found, then how many
    /// theorems were found false, had none found (evidence, not a proof),
    /// gave up, or were out of scope. A counterexample to a theorem that
    /// checked means something is wrong: an axiom, the compiler, or the
    /// search
    #[arg(long)]
    counterexamples: bool,
    /// With --counterexamples, print a line for every theorem searched,
    /// not only those found false
    #[arg(long, requires = "counterexamples")]
    verbose: bool,
    /// With --counterexamples, the time each theorem's search may take, as
    /// `500ms` or `2s` (by default the limit is evaluation steps, not time:
    /// about 500ms of them)
    #[arg(
        long,
        value_name = "TIME",
        value_parser = parse_millis,
        requires = "counterexamples"
    )]
    counterexample_budget: Option<u64>,
}

/// Milliseconds from `500ms`, `2s` or `1.5s`.
fn parse_millis(text: &str) -> Result<u64, String> {
    let bad = || format!("`{text}` isn't a time: write it as `500ms` or `2s`");
    let (number, scale) = if let Some(ms) = text.strip_suffix("ms") {
        (ms, 1.0)
    } else if let Some(s) = text.strip_suffix('s') {
        (s, 1000.0)
    } else {
        return Err(bad());
    };
    let value: f64 = number.trim().parse().map_err(|_| bad())?;
    if !value.is_finite() || value <= 0.0 {
        return Err(bad());
    }
    Ok((value * scale).round().max(1.0) as u64)
}

/// The caches: checked library files and project namespaces
/// (docs/proposals/check-cache.md) and,
/// for `test`, test results.
#[derive(clap::Args)]
struct CacheArgs {
    /// Don't read or write the caches: check everything (and for `test`,
    /// run every test)
    #[arg(long)]
    no_cache: bool,
    /// Check the project's own namespaces afresh, neither reading nor
    /// writing their cache entries, while the standard library still comes
    /// from the cache: for timing or profiling the target without paying
    /// for the library
    #[arg(long, conflicts_with = "no_cache")]
    no_project_cache: bool,
    /// Where to keep the caches (default: `.stitchwort/cache` in the
    /// project folder, or in this folder for a file, with the checked
    /// standard library in your cache folder, `~/.cache/stitchwort/library`)
    #[arg(long)]
    cache_dir: Option<PathBuf>,
}

/// The compiler runs on a thread with this much stack, so that deep programs
/// have room before they run into their resource limits.
const STACK: usize = 64 * 1024 * 1024;

/// How much of [`STACK`] `dev tree` lets the parser and the lowering use,
/// as `check` does (`Limits::for_stack`): the rest is room for what runs
/// below the point the limit is measured from.
const TREE_STACK: usize = STACK - STACK / 4;

/// Checking builds and frees terms and values by the million; with the
/// system allocator (on macOS at least) allocating and freeing was about a
/// quarter of a `check`. mimalloc makes `check` of the AoC project retire
/// about 28% fewer instructions (docs/proposals/proof-check-speed.md).
#[global_allocator]
static ALLOCATOR: stitchwort_alloc::Allocator = stitchwort_alloc::Allocator;

/// Rust ignores `SIGPIPE`, so `println!` into a closed pipe
/// (`stitchwort std-source … | head`) panics. That is the reader leaving, not
/// a fault: exit quietly, with the status a shell shows for a process ended by
/// `SIGPIPE`.
fn exit_quietly_on_broken_pipe() {
    let previous = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        let message = (info.payload().downcast_ref::<String>().map(String::as_str))
            .or_else(|| info.payload().downcast_ref::<&str>().copied())
            .unwrap_or("");
        if message.starts_with("failed printing to std") && message.contains("Broken pipe") {
            std::process::exit(141);
        }
        previous(info);
    }));
}

/// Runs a command, and if it panics (on this thread, or on a worker thread
/// of `--jobs`, whose panic the fill or the check after it meets again
/// here) reports `E-INTERNAL` naming the namespace being checked and the
/// panic's message, and fails as a check with errors does. The default panic
/// hook has already printed the panic's location.
fn internal_error_on_panic(run: impl FnOnce() -> ExitCode) -> ExitCode {
    let payload = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)) {
        Ok(code) => return code,
        Err(payload) => payload,
    };
    let message = (payload.downcast_ref::<String>().map(String::as_str))
        .or_else(|| payload.downcast_ref::<&str>().copied())
        .unwrap_or("(a panic with no message)");
    let message = match stitchwort_driver::project::namespace_being_checked() {
        Some(namespace) => match stitchwort_elab::declaration_being_checked() {
            Some(decl) => format!(
                "the checker panicked while checking `{decl}` in namespace `{namespace}`: {message}"
            ),
            None => {
                format!("the checker panicked while checking namespace `{namespace}`: {message}")
            }
        },
        None => format!("Stitchwort panicked (a bug in Stitchwort): {message}"),
    };
    report(
        &SourceMap::new(),
        &[Diagnostic::error("E-INTERNAL", message)],
    );
    ExitCode::FAILURE
}

/// `--timings`' value: a count of declarations, or `all`.
fn parse_timings(value: &str) -> Result<usize, String> {
    if value == "all" {
        return Ok(usize::MAX);
    }
    match value.parse::<usize>() {
        Ok(n) if n > 0 => Ok(n),
        _ => Err(format!(
            "expected `all` or a positive number, not `{value}`"
        )),
    }
}

/// `--jobs`' value: a positive number of workers, or `auto` for
/// [`stitchwort_driver::parallel::auto_jobs`], which is also the default.
fn parse_jobs(value: &str) -> Result<usize, String> {
    if value == "auto" {
        return Ok(stitchwort_driver::parallel::auto_jobs());
    }
    match value.parse::<usize>() {
        Ok(n) if n > 0 => Ok(n),
        _ => Err(format!(
            "expected `auto` or a positive number, not `{value}`"
        )),
    }
}

/// Whether `check --jobs N --no-cache` runs N workers, passing their results
/// to each other as entries in memory (D3731), or one job. The one switch
/// for it.
const PARALLEL_NO_CACHE: bool = true;

/// How many workers `check` uses: `--jobs`, else `STITCHWORT_JOBS`, else
/// `auto` (D3742).
fn jobs_asked(jobs: Option<usize>) -> usize {
    jobs.or_else(|| {
        std::env::var("STITCHWORT_JOBS")
            .ok()
            .and_then(|v| parse_jobs(v.trim()).ok())
    })
    .unwrap_or_else(stitchwort_driver::parallel::auto_jobs)
}

fn main() -> ExitCode {
    // Arguments after a bare `--` are a `run` program's own, not ours.
    let json_asked = std::env::args()
        .skip(1)
        .take_while(|a| a != "--")
        .any(|a| a == "--json");
    JSON_ASKED.store(json_asked, std::sync::atomic::Ordering::Relaxed);
    let code = start(json_asked);
    json_contract(json_asked, code)
}

/// The `--json` contract (SW-1952): a run given `--json` prints exactly one
/// JSON object on standard output, with `ok` true only if the status is 0. A
/// run that fails before it has anything to report (a name that isn't
/// there, a project that doesn't load) says so in one here, from its
/// `error:` lines; one that succeeds, or already printed, is left alone.
fn json_contract(json_asked: bool, code: ExitCode) -> ExitCode {
    if json_asked
        && code != ExitCode::SUCCESS
        && !STDOUT_USED.load(std::sync::atomic::Ordering::Relaxed)
    {
        let errors = ERROR_LINES.lock().map(|e| e.clone()).unwrap_or_default();
        let error = if errors.is_empty() {
            "failed; the reason is on standard error".to_string()
        } else {
            errors.join("\n")
        };
        println!("{}", cli_error(&error));
    }
    code
}

/// The error object a run prints when it fails with no result of its own: the
/// shape every `--json` error has (`ok`, `error: {code, message}`), with the
/// code `E-CLI`, since the failure came from the command line, not a diagnostic.
fn cli_error(message: &str) -> serde_json::Value {
    serde_json::json!({ "ok": false, "error": {"code": "E-CLI", "message": message} })
}

/// `error`, saying where the program's own arguments go if it is about one
/// given to `run` without the `--` before it: `run Main.sw 3 3`. An argument
/// that starts with `-` is left alone, as it may be a misspelt option.
fn with_program_arguments_tip(mut error: clap::Error, arguments: &[String]) -> clap::Error {
    use clap::CommandFactory;
    use clap::error::{ContextKind, ContextValue, ErrorKind};
    let Some(ContextValue::String(refused)) = error.get(ContextKind::InvalidArg) else {
        return error;
    };
    if error.kind() != ErrorKind::UnknownArgument || refused.starts_with('-') {
        return error;
    }
    let read = Cli::command()
        .ignore_errors(true)
        .try_get_matches_from(arguments);
    let Ok(read) = read else { return error };
    let Some(("run", run)) = read.subcommand() else {
        return error;
    };
    let Some(target) = run.get_one::<String>("target") else {
        return error;
    };
    // The refused argument and those after it, as far as they are surely
    // the program's: an option may be meant for `run`.
    let after = arguments
        .iter()
        .position(|a| a == target)
        .map_or(0, |at| at + 1);
    let own: Vec<&str> = (arguments[after..].iter())
        .map(String::as_str)
        .skip_while(|a| a != refused)
        .take_while(|a| !a.starts_with('-'))
        .collect();
    let own = if own.is_empty() {
        refused.clone()
    } else {
        own.join(" ")
    };
    let tip =
        format!("the program's own arguments go after `--`: `stitchwort run {target} -- {own}`");
    error.insert(
        ContextKind::Suggested,
        ContextValue::StyledStrs(vec![tip.into()]),
    );
    error
}

fn start(json_asked: bool) -> ExitCode {
    exit_quietly_on_broken_pipe();
    stitchwort_elab::set_build_tree(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."));
    // An argument clap refuses is reported as JSON too, with its status.
    let parsed = Cli::try_parse().map_err(|e| {
        let arguments: Vec<String> = (std::env::args_os())
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        with_program_arguments_tip(e, &arguments)
    });
    let cli = match parsed {
        Ok(cli) => cli,
        Err(e) if json_asked && e.use_stderr() => {
            let message = e.to_string();
            std::eprint!("{message}");
            let error = message
                .trim_end()
                .strip_prefix("error: ")
                .unwrap_or(&message);
            println!("{}", cli_error(error));
            return ExitCode::from(2);
        }
        Err(e) => e.exit(),
    };
    FULL_GOALS.store(cli.full_goals, std::sync::atomic::Ordering::Relaxed);
    if cli.full_goals {
        stitchwort_core::pretty::set_full_terms(true);
    }
    COLOR.store(cli.color as u8, std::sync::atomic::Ordering::Relaxed);
    stitchwort_cli::theme::THEME_FLAG.store(cli.theme as u8, std::sync::atomic::Ordering::Relaxed);
    if let Some(dir) = &cli.std_dir
        && let Err(e) = stitchwort_elab::use_std_dir(dir)
    {
        eprintln!("error: {e}");
        return ExitCode::from(2);
    }
    // The standard library is setup, not program input: find it before any
    // work starts, so a missing or unreadable copy is one error, not a panic
    // from deep inside a check. `fmt` doesn't need it, and `lsp` reads it
    // once it is speaking to the editor, to report it there (see `serve`).
    if cli.command.needs_std()
        && let Err(e) = stitchwort_elab::load_std_text()
    {
        eprintln!("error: {e}");
        return ExitCode::from(2);
    }
    // A check may be ended from outside (`timeout`, Ctrl-C): say so and
    // exit with the status for "did not finish", rather than nothing at all
    // (SW-4032). Before any other thread starts, as `catch_signals` is.
    #[cfg(unix)]
    if matches!(&cli.command, Command::Check { .. } | Command::Lint { .. }) {
        catch_check_signals();
    }
    // A program run natively may switch the terminal to keys mode: the
    // signals that would end it are caught first, before any thread starts,
    // so that the terminal is put back (docs/proposals/terminal-io.md §5).
    #[cfg(unix)]
    if matches!(cli.command, Command::Run { js: false, .. }) {
        stitchwort_host::terminal::catch_signals();
    }
    // A build ends its compilers and removes its temporary folders before a
    // signal ends it.
    #[cfg(unix)]
    if matches!(cli.command, Command::Build { .. }) {
        stitchwort_host::interrupt::catch();
    }
    // Under Node the terminal is Node's to put back: wait for it.
    #[cfg(unix)]
    if matches!(cli.command, Command::Run { js: true, .. }) {
        stitchwort_cli::node_wait::wait_for_node();
    }
    // `run` and `test` run native code on this thread, whose stack must
    // hold whatever the run sizes for its frames: up to the cap
    // (docs/proposals/native-only.md §3). Checking still uses only `STACK`
    // of it (`new_session`).
    let mut stack = if cli.command.runs_natively() {
        stitchwort_host::NATIVE_STACK
    } else {
        STACK
    };
    // A host that won't reserve the native stack (SW-605) can't run native
    // code, but can still run the machine: a run that only prefers native
    // code says so and goes on with the usual stack. `--native` keeps the
    // error below.
    if cli.command.runs_natively_if_possible()
        && let Err(e) = stitchwort_host::try_with_stack(stack, || ())
    {
        NATIVE_STACK_REFUSED.get_or_init(|| e.to_string());
        stack = STACK;
    }
    if let Command::Check {
        timings: Some(shown),
        ..
    } = &cli.command
    {
        stitchwort_elab::timings::request(*shown);
    }
    let ran = stitchwort_host::try_with_stack(stack, move || {
        stitchwort_elab::timings::start();
        stitchwort_elab::progress::report_to(print_progress_note);
        // `--json` is for a program to read, and the language server's
        // standard error is the editor's log.
        if !json_asked && !matches!(cli.command, Command::Lsp) {
            stitchwort_elab::progress::show_held_errors(note_held_error);
        }
        // `search` loads all of the library, and says so before it starts.
        // The language server's standard error is the editor's log, and
        // `--json` is for a program to read.
        if !json_asked
            && !matches!(cli.command, Command::Lsp | Command::Search { .. })
            && stitchwort_core::env_flag::env_flag_or("STITCHWORT_LIBRARY_NOTE", true)
        {
            stitchwort_driver::check_cache::on_library_misses(
                LIBRARY_CHECK_WAIT,
                note_library_check,
            );
            stitchwort_elab::library_wait::report_to(note_library_progress);
        }
        // The language server and the REPL are long-lived and handle their
        // own failures; every other command ends at the first panic.
        let code = if matches!(cli.command, Command::Lsp | Command::Repl { .. }) {
            run(cli)
        } else {
            internal_error_on_panic(|| run(cli))
        };
        stitchwort_elab::timings::report();
        stitchwort_elab::retries::print_totals();
        stitchwort_syntax::stack::probe::report_deepest();
        code
    });
    ran.unwrap_or_else(|e| {
        eprintln!("error: can't reserve a stack of {stack} bytes to run on: {e}");
        ExitCode::from(2)
    })
}

/// `dev overflow-stack`: recurses until the stack runs out, as a pass with
/// no depth guard would on a deep enough input; with `keys_mode`, after
/// turning that on as `IO.keysMode` does.
#[inline(never)]
fn overflow_stack(keys_mode: bool) -> ExitCode {
    #[cfg(unix)]
    if keys_mode {
        use stitchwort_rt::host::Terminal;
        let mut output = std::io::stdout();
        let on = stitchwort_host::terminal::UnixTerminal.keys_mode(true, &mut output);
        if on.is_err() {
            eprintln!("error: can't turn keys mode on");
            return ExitCode::from(2);
        }
    }
    #[cfg(not(unix))]
    let _ = keys_mode;
    #[inline(never)]
    fn down(n: u64) -> u64 {
        let pad = std::hint::black_box([n; 64]);
        if std::hint::black_box(n) == u64::MAX {
            0
        } else {
            1 + down(n + 1) + pad[0] - n
        }
    }
    std::hint::black_box(down(0));
    ExitCode::SUCCESS
}

/// The path under the library that `target` names, if `target` is a file
/// inside the canonical library root `root`: `NonEmptyList/Time.sw`.
/// `target` is canonicalized too, so relative paths, symlinks and `..`
/// compare as the files they name. Only the library's own `.sw` files
/// count: the core's files and the manifest are not `--std` targets.
fn library_relative_path(root: &Path, library: &[(&str, &str)], target: &str) -> Option<String> {
    if !target.ends_with(".sw") {
        return None;
    }
    let canonical = std::fs::canonicalize(target).ok()?;
    let relative = canonical.strip_prefix(root).ok()?;
    let mut path = String::new();
    for part in relative.components() {
        if !path.is_empty() {
            path.push('/');
        }
        path.push_str(part.as_os_str().to_str()?);
    }
    library
        .iter()
        .any(|(known, _)| *known == path)
        .then_some(path)
}

/// What a `--std` target that exists on disk names: its library-relative
/// name (`Nat/Arith.sw`, `Nat`) if it is inside the library root `root`,
/// otherwise an error naming the library folder. A target that is already a
/// library name (a file, or a folder of files) is left as it is, so the
/// std-relative form never changes meaning, and so is `Std`, the whole
/// library, whatever the current folder has (`std`, where the file system
/// ignores case); one that doesn't exist on disk is left for the library
/// lookup to report (`Std.Nat.Arith` is such a name).
fn std_target_name(
    root: &Path,
    library: &[(&str, &str)],
    target: &str,
) -> Result<Option<String>, String> {
    let below = format!("{target}/");
    if target == "Std"
        || library
            .iter()
            .any(|(known, _)| *known == target || known.starts_with(&below))
    {
        return Ok(None);
    }
    let Ok(canonical) = std::fs::canonicalize(target) else {
        return Ok(None);
    };
    let Ok(relative) = canonical.strip_prefix(root) else {
        return Err(format!(
            "`{target}` is not in the standard library folder {}; with --std name a library file as `Nat/Arith.sw` or a path inside that folder",
            root.display()
        ));
    };
    let mut name = String::new();
    for part in relative.components() {
        if !name.is_empty() {
            name.push('/');
        }
        match part.as_os_str().to_str() {
            Some(part) => name.push_str(part),
            None => return Ok(None),
        }
    }
    // The library folder itself.
    if name.is_empty() {
        name.push_str("Std");
    }
    Ok(Some(name))
}

/// `--std` targets of `check`, `test` and `lint` may be paths on disk inside
/// the library folder (absolute, or relative to the current directory) as
/// well as library names: rewrites them to library names (SW-7358). A path
/// outside the library folder is an error.
fn resolve_std_path_targets(cli: &mut Cli) -> Result<(), String> {
    let targets = match &mut cli.command {
        Command::Check {
            targets, std: true, ..
        }
        | Command::Test {
            targets, std: true, ..
        }
        | Command::Lint {
            targets, std: true, ..
        } => targets,
        // Paths among them; a declaration's name is no path, and is left.
        Command::Hash {
            names, std: true, ..
        } => names,
        // Its other targets, a chapter, aren't in the library.
        Command::Dev(DevCommand::Examples { targets, .. })
            if targets.iter().all(|t| !t.ends_with(".md")) =>
        {
            targets
        }
        _ => return Ok(()),
    };
    let Some(dir) = stitchwort_elab::std_text().dir.clone() else {
        return Ok(());
    };
    let Ok(root) = std::fs::canonicalize(dir) else {
        return Ok(());
    };
    let library = stitchwort_elab::std_text().library;
    for target in targets.iter_mut() {
        if let Some(name) = std_target_name(&root, library, target)? {
            *target = name;
        }
    }
    Ok(())
}

/// `check` and `test` of a file by its path inside the standard library:
/// the file is the library's, not a program that happens to live there, so
/// treat it as the `--std` target it is. A user-file check of a library
/// file would report the library's own names as unknown (SW-6021). Leaves
/// every other target, and every option `--std` does not take, alone.
fn assume_std_for_library_paths(cli: &mut Cli) {
    if !matches!(cli.command, Command::Check { .. } | Command::Test { .. }) {
        return;
    }
    let Some(dir) = stitchwort_elab::std_text().dir.clone() else {
        return;
    };
    let Ok(root) = std::fs::canonicalize(dir) else {
        return;
    };
    let library = stitchwort_elab::std_text().library;
    match &mut cli.command {
        Command::Check {
            targets,
            std,
            exact: false,
            project: None,
            index: None,
            only,
            expand_repeatedly: false,
            expand_walk: false,
            expand_facts: false,
            stdout: false,
            carry_over: false,
            recheck: false,
            fix: false,
            ..
        } if !*std && only.is_empty() && !targets.is_empty() => {
            let Some(relatives) = targets
                .iter()
                .map(|target| library_relative_path(&root, library, target))
                .collect::<Option<Vec<_>>>()
            else {
                return;
            };
            if let [relative] = relatives.as_slice() {
                eprintln!("note: {relative} is in the standard library; checking it as --std");
            } else {
                eprintln!(
                    "note: {} files are in the standard library; checking them as --std",
                    relatives.len()
                );
            }
            *targets = relatives;
            *std = true;
        }
        Command::Test {
            targets,
            std,
            project: None,
            verify_cache: false,
            ..
        } if !*std && !targets.is_empty() => {
            let Some(relatives) = targets
                .iter()
                .map(|target| library_relative_path(&root, library, target))
                .collect::<Option<Vec<_>>>()
            else {
                return;
            };
            if let [relative] = relatives.as_slice() {
                eprintln!("note: {relative} is in the standard library; testing it as --std");
            } else {
                eprintln!(
                    "note: {} files are in the standard library; testing them as --std",
                    relatives.len()
                );
            }
            *targets = relatives;
            *std = true;
        }
        _ => {}
    }
}

/// Runs `cli`'s command, each by a function of its own. Those that would be
/// inlined here are `#[inline(never)]`: inlined, every command's locals
/// shared one frame of 21 KiB, under whichever command ran (SW-3180).
fn run(mut cli: Cli) -> ExitCode {
    if let Err(e) = resolve_std_path_targets(&mut cli) {
        eprintln!("error: {e}");
        return ExitCode::from(2);
    }
    assume_std_for_library_paths(&mut cli);
    let std_dir_given = cli.std_dir.is_some();
    match &cli.command {
        Command::Check { strict: true, .. }
        | Command::Test { strict: true, .. }
        | Command::Build { strict: true, .. }
        | Command::Run { strict: true, .. } => {
            STRICT_GOALS.store(true, std::sync::atomic::Ordering::Relaxed);
        }
        _ => {}
    }
    match cli.command {
        Command::Check {
            targets,
            project,
            fix: true,
            dry_run,
            json,
            ..
        } => check_fix::run(&check_fix::Args {
            targets: &targets,
            project: project.as_deref(),
            dry_run,
            json,
        }),
        // clap lets `requires = "fix"` go where an option given conflicts
        // with --fix, so these are refused here.
        Command::Check {
            fix: false,
            dry_run,
            json,
            expand_repeatedly,
            expand_walk,
            expand_facts,
            ..
        } if dry_run || json => {
            let given = if dry_run { "--dry-run" } else { "--json" };
            let instead = if expand_repeatedly {
                ": --expand-repeatedly always writes the files it expands"
            } else if expand_walk {
                ": to see what --expand-walk would write, give it --stdout, which leaves the \
                 files as they are"
            } else if expand_facts {
                ": to see what --expand-facts would write, give it --stdout, which leaves the \
                 files as they are"
            } else {
                ""
            };
            eprintln!("error: {given} is only for --fix{instead}");
            ExitCode::from(2)
        }
        Command::Check {
            std: true,
            expand_repeatedly,
            expand_walk,
            expand_facts,
            stdout,
            ..
        } if expand_repeatedly || expand_walk || expand_facts || stdout => {
            let given = match (expand_repeatedly, expand_walk, expand_facts) {
                (true, ..) => "--expand-repeatedly",
                (_, true, _) => "--expand-walk",
                (.., true) => "--expand-facts",
                _ => "--stdout",
            };
            eprintln!(
                "error: {given} is for files and for a project's namespaces, not for --std, which \
                 writes nothing"
            );
            ExitCode::from(2)
        }
        Command::Check {
            targets,
            std: true,
            warnings,
            counterexamples,
            cache,
            ..
        } => check_std(&targets, warnings, &counterexamples, &cache),
        Command::Check {
            targets,
            std: false,
            strict: _,
            exact,
            project,
            warnings: _,
            index,
            only,
            expand_repeatedly,
            expand_walk,
            expand_facts,
            stdout,
            counterexamples,
            cache,
            carry_over,
            recheck,
            verify_cache,
            timings: _,
            jobs,
            fix: _,
            dry_run: _,
            json: _,
        } => check(
            &targets,
            project.as_deref(),
            index.as_deref(),
            &only,
            exact,
            (expand_repeatedly, expand_walk, expand_facts, stdout),
            &counterexamples,
            &cache,
            (
                carry_over || carry_over_from_environment(),
                recheck,
                verify_cache,
            ),
            jobs_asked(jobs),
        ),
        Command::Lint {
            targets,
            std: true,
            std_root,
            cache,
            fix,
            dry_run,
            json,
            terms_of,
            old_terms,
            ..
        } => lint_std::run(&lint_std::Args {
            terms_of: terms_of.as_deref(),
            old_terms: old_terms.as_deref(),
            targets: &targets,
            fix: &fix,
            dry_run,
            json,
            std_root: std_root.as_deref(),
            cache: &cache,
        }),
        Command::Lint {
            json: true, fix, ..
        } if fix.is_empty() => {
            eprintln!("error: `lint --json` is for `--fix` or `--std`");
            ExitCode::from(2)
        }
        Command::Lint {
            targets,
            project,
            cache,
            fix,
            dry_run,
            json,
            ..
        } if !fix.is_empty() => lint_cmd::fix(&lint_cmd::Args {
            targets: &targets,
            only: &fix,
            dry_run,
            json,
            project: project.as_deref(),
            cache: &cache,
        }),
        Command::Lint {
            targets,
            project,
            cache,
            jobs,
            ..
        } => {
            LINT_MODE.store(true, std::sync::atomic::Ordering::Relaxed);
            check(
                &targets,
                project.as_deref(),
                None,
                &[],
                false,
                (false, false, false, false),
                &CounterexampleArgs::default(),
                &cache,
                (false, false, false),
                jobs_asked(jobs),
            )
        }
        Command::Explain { code, list, json } => explain_cmd::explain(code.as_deref(), list, json),
        Command::AgentGuide => agent_cmd::agent_guide(),
        Command::New { name, agent } => {
            let session = new_session(false);
            agent_cmd::new_project(&name, agent, &|first| {
                session.elab.is_reserved_namespace(first)
            })
        }
        Command::Version { json } => version(json, std_dir_given),
        Command::StdSource { path } => match stitchwort_cli::nav::std_source(&path, STACK) {
            Some(text) => {
                print!("{text}");
                ExitCode::SUCCESS
            }
            None => {
                eprintln!("error: there's no standard library file `{path}`");
                ExitCode::FAILURE
            }
        },
        Command::Test {
            targets,
            only,
            json,
            machine,
            native,
            verbose,
            std: true,
            ..
        } => test_std(
            &targets,
            match (machine, native) {
                (true, _) => StdTestRunner::Machine,
                (_, true) => StdTestRunner::Native { verbose },
                // `--verbose` is about native code, which isn't the default
                // here as it is for a project.
                _ if verbose => {
                    eprintln!("error: with `--std`, `--verbose` needs `--native`");
                    return ExitCode::from(2);
                }
                _ => StdTestRunner::Reference,
            },
            &TestOutput {
                only: only.as_deref(),
                json,
                more_follow: false,
            },
        ),
        Command::Test {
            targets,
            cache,
            project,
            reference,
            machine,
            native,
            verbose,
            verify_cache,
            only,
            json,
            std: false,
            strict: _,
        } => test(
            &targets,
            &cache,
            project.as_deref(),
            reference,
            // By default native code, where this build and host have it
            // (a run on the machine gives the same results).
            (native
                || (cfg!(feature = "native")
                    && !(reference || machine)
                    && NATIVE_STACK_REFUSED.get().is_none()))
            .then_some(verbose),
            verify_cache,
            &TestOutput {
                only: only.as_deref(),
                json,
                more_follow: false,
            },
        ),
        Command::Run {
            target,
            js,
            reference,
            machine,
            native,
            verbose,
            profile,
            profile_top,
            project,
            alloc_trace,
            cache,
            args,
            strict: _,
        } => {
            stitchwort_rt::host::set_args(args);
            run_target(
                &target,
                js,
                RunnerFlags {
                    reference,
                    machine,
                    native,
                    verbose,
                },
                profile.then_some(profile_top),
                alloc_trace.as_deref(),
                project.as_deref(),
                &cache,
            )
        }
        Command::Axioms {
            target,
            names,
            project,
            cache,
        } => axioms(&target, &names, project.as_deref(), &cache),
        Command::Goal {
            targets,
            at,
            summary,
            json,
            project,
            cache,
        } => match (at, summary) {
            (Some(_), true) => {
                eprintln!("error: --summary counts each namespace's goals: it takes no --at");
                ExitCode::from(2)
            }
            (Some(at), false) => goal_at(&at, project.as_deref(), json, &cache),
            (None, true) => goal_summary(project.as_deref(), json, &cache),
            (None, false) => goal_list(&targets, project.as_deref(), json, &cache),
        },
        Command::Uses {
            names,
            unused,
            dead,
            root,
            json,
            project,
            cache,
        } => uses(
            &names,
            unused,
            dead,
            &root,
            json,
            project.as_deref(),
            &cache,
        ),
        Command::Search {
            query,
            file,
            project,
            duplicates,
            rewrite,
            json,
            limit,
            all,
            theorems,
            definitions,
            constructors,
            within,
            log,
            at,
            goal,
            simplest_first,
            lemmas,
            candidates,
            time,
            cache,
        } => {
            let log = log.or_else(|| std::env::var_os("STITCHWORT_SEARCH_LOG").map(PathBuf::from));
            stitchwort_driver::check_cache::on_library_misses(
                std::time::Duration::ZERO,
                note_library_check_before_search,
            );
            stitchwort_elab::library_wait::report_to(note_library_progress);
            if let Some(namespace) = duplicates {
                if at.is_some() || (query.is_some() && file.is_some()) {
                    eprintln!("error: --duplicates takes no query and no --at, only a file");
                    return ExitCode::from(2);
                }
                // The first positional argument is the query's: here it is
                // the file.
                let file = file.or(query.map(PathBuf::from));
                return search(
                    "",
                    file.as_deref(),
                    project.as_deref(),
                    &stitchwort_driver::search::Options::default(),
                    json,
                    None,
                    &cache,
                    Some(&namespace),
                );
            }
            let default = if at.is_some() { "10s" } else { "20s" };
            let time = time.as_deref().unwrap_or(default);
            let Some(time) = parse_duration(time) else {
                eprintln!("error: --time takes a time such as `10s` or `500ms`, not `{time}`");
                return ExitCode::from(2);
            };
            if let Some(at) = at {
                if query.is_some() || file.is_some() {
                    eprintln!(
                        "error: --at takes no query or file: it searches for what closes the goal there"
                    );
                    return ExitCode::from(2);
                }
                let options = stitchwort_driver::search_at::AtOptions {
                    limit,
                    max_candidates: candidates,
                    time,
                    work: None,
                    all,
                    exclude: Vec::new(),
                    within,
                    stop_after_closing: None,
                    simplest_first,
                    lead_with_closer: !lemmas,
                };
                return search_at(
                    &at,
                    goal,
                    project.as_deref(),
                    &options,
                    json,
                    log.as_deref(),
                    &cache,
                );
            }
            let Some(query) = query else {
                eprintln!("error: give a query, or --at FILE:LINE for what closes the goal there");
                return ExitCode::from(2);
            };
            let narrowed = theorems || definitions || constructors;
            let options = stitchwort_driver::search::Options {
                rewrite,
                kinds: stitchwort_driver::search::Kinds {
                    theorems: theorems || !narrowed,
                    definitions: definitions || !narrowed,
                    constructors: constructors || !narrowed,
                },
                all,
                limit,
                within,
                time: Some(time),
                typed: true,
            };
            search(
                &query,
                file.as_deref(),
                project.as_deref(),
                &options,
                json,
                log.as_deref(),
                &cache,
                None,
            )
        }
        Command::Doc {
            name,
            file,
            more,
            coverage,
            list,
            project,
            json,
            theorems,
            cache,
        } => {
            let names: Vec<String> = (name.iter().cloned())
                .chain(file.iter().map(|f| f.display().to_string()))
                .chain(more)
                .collect();
            doc_cmd::doc(&doc_cmd::Args {
                name: name.as_deref().unwrap_or_default(),
                file: if coverage { None } else { file.as_deref() },
                coverage: coverage.then_some(&names[..]),
                project: project.as_deref(),
                json,
                list,
                theorems,
                cache: &cache,
            })
        }
        Command::Rename {
            target,
            new_name,
            anyway,
            dry_run,
            json,
            project,
            cache,
        } => rename_cmd::rename(&rename_cmd::Args {
            target: &target,
            new_name: &new_name,
            anyway,
            dry_run,
            json,
            project: project.as_deref(),
            cache: &cache,
        }),
        Command::TrialEdits {
            edits,
            same_statement,
            proofs_only,
            apply,
            anyway,
            json,
            std_before,
            project,
            cache,
        } => trial_cmd::trial_edits(&trial_cmd::TrialArgs {
            edits: edits.as_deref(),
            same_statement,
            proofs_only,
            apply,
            anyway,
            json,
            std_before: std_before.as_deref(),
            std_mode: std_dir_given,
            project: project.as_deref(),
            cache: &cache,
        }),
        Command::Sweep(SweepCommand::TheoremBinders {
            paths,
            std,
            files,
            std_root,
            dry_run,
            plan,
            json,
            keep,
            project,
            cache,
        }) => sweep_cmd::theorem_binders(&sweep_cmd::Args {
            paths: &paths,
            std,
            files,
            std_root: std_root.as_deref(),
            dry_run,
            plan,
            json,
            keep: &keep,
            project: project.as_deref(),
            cache: &cache,
        }),
        Command::Oracle(which) => {
            let (half, a) = match which {
                OracleCommand::Readings(a) => (oracle_sites::Half::Readings, a),
                OracleCommand::Builds(a) => (oracle_sites::Half::Builds, a),
            };
            oracle_cmd::run(&oracle_cmd::Args {
                half,
                paths: &a.paths,
                std: a.std,
                files: a.files,
                std_root: a.std_root.as_deref(),
                limit: a.limit,
                json: a.json,
                project: a.project.as_deref(),
                cache: &a.cache,
            })
        }
        Command::Hash {
            names,
            std,
            json,
            uses,
            warnings,
            project,
            cache,
        } => trial_cmd::hash(&trial_cmd::HashArgs {
            names: &names,
            std,
            json,
            uses,
            warnings,
            project: project.as_deref(),
            cache: &cache,
        }),
        Command::Audit {
            targets,
            json,
            strict,
            allowed_axioms,
            no_search,
            counterexample_budget,
            verbose,
            trust,
            coverage,
            project,
            cache,
        } => audit(
            &targets,
            &AuditArgs {
                json,
                strict,
                allowed_axioms,
                no_search,
                counterexample_budget,
                verbose,
                trust,
                coverage,
            },
            project.as_deref(),
            &cache,
        ),
        Command::Dev(DevCommand::OpcodeCensus {
            target,
            functions,
            project,
            cache,
        }) => opcode_census(&target, functions, project.as_deref(), &cache),
        Command::Fmt {
            files,
            check,
            project,
        } => fmt_command(&files, check, project.as_deref()),
        Command::Eval { file, expr, cache } => eval(&file, &expr, &cache),
        Command::Repl { file } => repl(file.as_deref()),
        Command::Lsp => {
            stitchwort_driver::library_cache::use_user_folder();
            let options = stitchwort_cli::lsp::Options::new(STACK);
            // The editor's setting, when it sends one, overrides this.
            if let Some(workers) = std::env::var("STITCHWORT_STARTUP_WORKERS")
                .ok()
                .and_then(|v| stitchwort_cli::lsp::startup_workers(&serde_json::Value::String(v)))
            {
                (options.settings).apply(&serde_json::json!({ "startupWorkers": workers }));
            }
            match stitchwort_cli::lsp::run_stdio(options) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => {
                    eprintln!("error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        Command::Build {
            target,
            strict: _,
            js: true,
            out,
            source_map,
            timings,
            project,
            cache,
            ..
        } => build(
            &target,
            out.as_deref().unwrap_or(Path::new(".")),
            source_map,
            project.as_deref(),
            &cache,
            phases::Phases::new(timings),
        ),
        Command::Build {
            target,
            strict: _,
            js: false,
            out,
            native,
            machine,
            optimize,
            verbose,
            count_bodies,
            pc_map,
            timings,
            project,
            cache,
            ..
        } => build::build_executable(
            &target,
            out.as_deref(),
            project.as_deref(),
            if optimize {
                build::NativeMode::Optimized {
                    verbose,
                    jobs: jobs_asked(None),
                }
            } else if native {
                build::NativeMode::Required { verbose }
            } else if machine {
                build::NativeMode::No
            } else {
                build::NativeMode::IfPossible { verbose }
            },
            build::Profiling {
                count_bodies,
                pc_map,
            },
            &cache,
            phases::Phases::new(timings),
        ),
        Command::Dev(DevCommand::Tree {
            paths,
            expression: true,
            ..
        }) => expression_tree_command(&paths),
        Command::Dev(DevCommand::Tree {
            paths,
            print,
            time,
            parse_only,
            spans,
            ..
        }) => tree_command(&paths, print, time, parse_only, spans),
        Command::Dev(DevCommand::Breaks {
            paths,
            std,
            files,
            std_root,
            limit,
            worst,
            json,
            jsonl,
            project,
            cache,
        }) => breaks_cmd::run(&breaks_cmd::Args {
            paths: &paths,
            std,
            files,
            std_root: std_root.as_deref(),
            limit,
            worst,
            json,
            jsonl: jsonl.as_deref(),
            project: project.as_deref(),
            cache: &cache,
        }),
        Command::Dev(DevCommand::FmtTree { paths, print }) => fmt_tree_command(&paths, print),
        Command::Dev(DevCommand::JsTailrec) => js_tailrec_command(),
        Command::Dev(DevCommand::RenameLibrary {
            names,
            dry_run,
            root,
            after,
        }) => rename_library_cmd::run(&rename_library_cmd::Args {
            names: &names,
            dry_run,
            root: root.as_deref(),
            after: after.as_deref(),
        }),
        Command::Dev(DevCommand::Env) => {
            print!(
                "{}",
                stitchwort_cli::env_switches::report(|name| std::env::var(name).ok())
            );
            ExitCode::SUCCESS
        }
        Command::Dev(DevCommand::Tokens { paths }) => tokens_command(&paths),
        Command::Dev(DevCommand::Passes { paths }) => passes_command(&paths),
        Command::Dev(DevCommand::Doc { paths }) => doc_command(&paths),
        Command::Dev(DevCommand::Examples { targets, cache_dir }) => {
            examples_command(&targets, cache_dir)
        }
        Command::Dev(DevCommand::Hashes {
            targets,
            compare,
            write,
            cache_dir,
        }) => {
            let with = if write {
                hashes_cmd::With::Write
            } else if compare {
                hashes_cmd::With::Compare
            } else {
                hashes_cmd::With::Print
            };
            hashes_cmd::hashes(&targets, with, cache_dir)
        }
        Command::Dev(DevCommand::Keys { project, cache }) => {
            keys_command(project.as_deref(), &cache)
        }
        Command::Dev(DevCommand::CacheCompare { a, b }) => cache_compare_command(&a, &b),
        Command::Dev(DevCommand::OverflowStack { keys_mode }) => overflow_stack(keys_mode),
        Command::Dev(DevCommand::Term {
            names,
            r#type,
            full,
            raw,
            core,
            helpers,
            run,
            std,
            project,
            cache,
        }) => term_command(
            &names,
            r#type,
            full,
            raw,
            core,
            helpers,
            run,
            std,
            project.as_deref(),
            &cache,
        ),
        Command::Dev(DevCommand::Verdicts { file, name }) => verdicts_cmd::command(&file, &name),
        Command::Dev(DevCommand::StdCache { out }) => std_cache_command(&out),
        Command::Dev(DevCommand::WarmServerTests { tmp }) => warm_server_tests(&tmp),
        Command::Dev(DevCommand::WarmTests { tmp, jobs, only }) => {
            warm_tests(&tmp, jobs, only.is_some())
        }
        Command::Dev(DevCommand::NativeSpike { rounds, memory }) => {
            native_spike(rounds, memory.as_deref())
        }
    }
}

/// The cache directory of a `dev` command: `given`, or this folder's with the
/// library in the user's cache folder, as [`cache_dir`] has it.
fn dev_cache_dir(given: Option<PathBuf>) -> PathBuf {
    given.unwrap_or_else(|| {
        stitchwort_driver::library_cache::use_user_folder();
        PathBuf::from(".stitchwort/cache")
    })
}

/// `dev examples` ([`stitchwort_cli::doc_examples`]).
fn examples_command(targets: &[String], cache_dir: Option<PathBuf>) -> ExitCode {
    let cache = dev_cache_dir(cache_dir);
    // Absolute, since the examples are checked in folders of their own.
    let cache = std::path::absolute(&cache).unwrap_or(cache);
    let library = stitchwort_elab::std_text().library;
    let mut code = ExitCode::SUCCESS;
    for target in targets {
        match stitchwort_cli::doc_examples::check(target, library, &cache) {
            Ok(said) => println!("{said}"),
            Err(problem) => {
                eprintln!("error: {problem}");
                code = ExitCode::FAILURE;
            }
        }
    }
    code
}

/// `stitchwort version`: the version line, where the standard library was
/// found, and a fingerprint of its `.sw` files, so a copy of the binary in
/// another checkout can't quietly read a different library.
#[inline(never)]
fn version(json: bool, std_dir_given: bool) -> ExitCode {
    let text = stitchwort_elab::std_text();
    let Some(dir) = text.dir.as_deref() else {
        eprintln!("error: this build reads the standard library from a bundle, not a directory");
        return ExitCode::FAILURE;
    };
    let how = if std_dir_given {
        "--std-dir"
    } else {
        stitchwort_elab::std_origin().map_or("checkout", stitchwort_elab::StdOrigin::how)
    };
    let fingerprint = match std_fingerprint(dir) {
        Ok(fingerprint) => fingerprint,
        Err(e) => {
            eprintln!(
                "error: can't fingerprint the standard library at {}: {e}",
                dir.display()
            );
            return ExitCode::FAILURE;
        }
    };
    if json {
        println!(
            "{}",
            serde_json::json!({
                "ok": true,
                "version": 1,
                "stitchwort": env!("CARGO_PKG_VERSION"),
                "commit": env!("STITCHWORT_GIT_COMMIT"),
                "built": built(),
                "std": {
                    "path": dir.display().to_string(),
                    "found_by": how,
                    "fingerprint": fingerprint,
                },
            })
        );
    } else {
        println!("stitchwort {}", *VERSION);
        println!("std: {} ({how})", dir.display());
        println!("std fingerprint: {fingerprint}");
    }
    ExitCode::SUCCESS
}

/// The fingerprint `version` prints: BLAKE3 over every `.sw` file under
/// `dir`, sorted by path, with each file's path under `dir` (with `/`
/// separators) and contents, each preceded by its length as 8 little-endian
/// bytes, cut to the first 16 hex digits.
fn std_fingerprint(dir: &Path) -> std::io::Result<String> {
    let mut paths = Vec::new();
    let mut pending = vec![dir.to_path_buf()];
    while let Some(visit) = pending.pop() {
        for entry in std::fs::read_dir(&visit)? {
            let path = entry?.path();
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|e| e == "sw") {
                paths.push(
                    path.strip_prefix(dir)
                        .expect("under the root")
                        .to_path_buf(),
                );
            }
        }
    }
    paths.sort();
    let mut hasher = blake3::Hasher::new();
    for path in paths {
        let mut shown = String::new();
        for part in path.components() {
            if !shown.is_empty() {
                shown.push('/');
            }
            shown.push_str(&part.as_os_str().to_string_lossy());
        }
        let shown = shown.as_bytes();
        hasher.update(&(shown.len() as u64).to_le_bytes());
        hasher.update(shown);
        let contents = std::fs::read(dir.join(&path))?;
        hasher.update(&(contents.len() as u64).to_le_bytes());
        hasher.update(&contents);
    }
    Ok(hasher.finalize().to_hex()[..16].to_string())
}

#[cfg(feature = "native")]
#[inline(never)]
fn native_spike(rounds: u64, memory: Option<&str>) -> ExitCode {
    let memory = match memory.map(str::parse).transpose() {
        Ok(memory) => memory.unwrap_or_default(),
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::FAILURE;
        }
    };
    match stitchwort_native::checks::report(memory, rounds) {
        Ok(report) => {
            print!("{report}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(not(feature = "native"))]
#[inline(never)]
fn native_spike(_rounds: u64, _memory: Option<&str>) -> ExitCode {
    eprintln!("error: {NO_NATIVE_FEATURE}");
    ExitCode::FAILURE
}

/// A target is a file if it ends in `.sw` or has a `/`; otherwise it's a
/// name in the project.
fn is_file_target(target: &str) -> bool {
    target.ends_with(".sw") || target.contains('/')
}

fn exit(ok: bool) -> ExitCode {
    if ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// The exit status of a `check` that stopped before it finished: out of a
/// resource, or ended by a signal (SW-4032).
const STOPPED_EARLY: u8 = 3;

/// The first diagnostic saying a resource limit stopped the check before it
/// finished: evaluation steps, time or depth. Other errors are ordinary
/// failures of a check that finished: an internal budget that gave up
/// (`cases`, `rewrite repeatedly`, an instance search), and a value too large
/// to write out, which uses no limit up, so what comes after it is checked.
/// It is the one that stopped one way of checking a declaration where an
/// error that another way found is reported ([`Diagnostic::ran_out`]).
fn stopped_early(diagnostics: &[Diagnostic]) -> Option<&Diagnostic> {
    (diagnostics.iter())
        .filter(|d| d.severity == Severity::Error)
        .filter_map(Diagnostic::ran_out)
        .find(|d| d.kind != Kind::Resource(Limit::Size))
}

/// Says in one line that `check` stopped before finishing, and why; `at` is
/// the declaration being checked, if known.
fn report_stopped_early(why: &str, at: Option<&str>) {
    match at {
        Some(at) => eprintln!("check stopped early: {why}, while checking {at}"),
        None => eprintln!("check stopped early: {why}"),
    }
}

/// [`report_stopped_early`] for a resource error: its message is why, and
/// its notes name the declaration (SW-843).
fn report_stopped_early_diagnostic(diagnostic: &Diagnostic) {
    let at = diagnostic
        .notes
        .iter()
        .find_map(|note| note.strip_prefix("it happened while checking "));
    report_stopped_early(&diagnostic.message, at);
}

/// For `check` only: catch the signal an outer `timeout` sends (and Ctrl-C,
/// `SIGHUP`, `SIGQUIT`), say on standard error that the check stopped
/// early, and exit 3 instead of ending with no report (SW-4032). First
/// what it found so far, which the check would have printed at its end
/// ([`report_found_so_far`]). A signal the check was started ignoring
/// (`nohup`) stays ignored.
#[cfg(unix)]
fn catch_check_signals() {
    let set = stitchwort_host::interrupt::heeded_signals();
    if set.iter().next().is_none() || set.thread_block().is_err() {
        return;
    }
    let started = std::thread::Builder::new()
        .name("check-signals".into())
        .spawn(move || {
            let Ok(signal) = set.wait() else { return };
            report_found_so_far();
            report_stopped_early(
                &format!("stopped by {}", signal.as_str()),
                stitchwort_elab::progress::current().as_deref(),
            );
            std::process::exit(i32::from(STOPPED_EARLY));
        });
    if started.is_err() {
        // Without the thread nothing would see the signals: unblock them.
        let _ = set.thread_unblock();
    }
}

/// How the check that is running reports what it finds, for
/// [`report_found_so_far`]: what [`load_project_counting`] applies at the
/// end. Set by a check of a project.
struct Reporting {
    lint: stitchwort_cli::lint::LintConfig,
    open_goals: stitchwort_cli::project::OpenGoals,
    target: Target,
}

static REPORTING: std::sync::Mutex<Option<Reporting>> = std::sync::Mutex::new(None);

/// For a check that is being stopped: prints what it has found and not
/// reported, each once. That is the project's syntax errors, then the
/// warnings, lints and open goals of the namespaces it finished (SW-8059) and
/// every error, leaving out what follows from a syntax error as the report of
/// a check that ends does (SW-8831); then how one way of
/// checking the declaration it is in the middle of failed, if one did
/// (SW-8137), as a warning, since another may succeed (SW-8789); then which
/// namespaces it finished.
fn report_found_so_far() {
    use stitchwort_elab::progress;
    let reporting = REPORTING.lock().unwrap_or_else(|e| e.into_inner());
    let mut shown = Vec::new();
    // How many were shown: those that weren't before.
    let mut show = |sources: &stitchwort_syntax::RecordedSources, found: &[Diagnostic]| {
        if found.is_empty() {
            return 0;
        }
        let sources = sources.to_source_map();
        let mut found = found.to_vec();
        if let Some(reporting) = &*reporting {
            reporting.lint.apply(&sources, &mut found);
            if lint_mode() {
                leave_out_dependency_lints(&sources, &reporting.target, &mut found);
            }
            soften_goals(&mut found, reporting.open_goals);
        }
        found.retain(|d| {
            let text = render(&sources, d, false);
            let new = !shown.contains(&text);
            if new {
                shown.push(text);
            }
            new
        });
        report(&sources, &found);
        found.len()
    };
    let found = progress::found_so_far();
    let mut count = 0;
    for (_, sources, errors) in &found.syntax {
        count += show(sources, errors);
    }
    for (_, sources, rest) in &found.finished {
        show(sources, rest);
    }
    for (sources, errors) in &found.errors {
        count += show(sources, errors);
    }
    let broken: Vec<&String> = found.syntax.iter().map(|(name, ..)| name).collect();
    let hidden: Vec<(&str, usize)> = (found.hidden.iter())
        .filter(|(_, count)| **count > 0)
        .map(|(name, count)| (name.as_str(), *count))
        .collect();
    if let Some((_, sources, _)) = found.syntax.first()
        && let Some(summary) = stitchwort_driver::project::hidden_summary(&broken, &hidden)
    {
        show(sources, &[summary]);
    }
    if count > 0 {
        let s = if count == 1 { "" } else { "s" };
        eprintln!("{count} error{s} found before the check was stopped");
    }
    if let Some((at, sources, error)) = progress::current_error()
        && !(found.errors.iter())
            .any(|(_, errors)| (errors.iter()).any(|e| progress::same_error(e, &error)))
    {
        let mut one_way = error;
        one_way.severity = Severity::Warning;
        one_way.message = format!("one way of checking {at} failed: {}", one_way.message);
        one_way.notes.push(format!(
            "the check was stopped while it was trying other ways: this is an error in {at} only \
             if they fail too"
        ));
        show(&sources, &[one_way]);
    }
    const NAMED: usize = 3;
    let names: Vec<String> = (found.finished.iter().take(NAMED))
        .map(|(name, ..)| format!("`{name}`"))
        .collect();
    let n = found.finished.len();
    if n > 0 {
        let s = if n == 1 { "" } else { "s" };
        let more = match n - names.len() {
            0 => String::new(),
            more => format!(" and {more} more"),
        };
        let names = names.join(", ");
        eprintln!("{n} namespace{s} checked before it was stopped: {names}{more}");
    }
}

/// How long a check runs before it says which errors it has found.
const EARLY_ERRORS_AFTER: std::time::Duration = std::time::Duration::from_secs(5);

/// For `check` only: once it has run for [`EARLY_ERRORS_AFTER`], prints a
/// line on standard error for each error found so far, and then for each new
/// one as it is found, until the report (SW-8233). An error in the first
/// declaration of a long check is otherwise shown only at its end. The
/// report is as it was, with these errors in full; a check that ends sooner
/// prints no such line.
fn print_errors_early() {
    // Without the thread the errors are in the report alone.
    let _ = std::thread::Builder::new()
        .name("early-errors".into())
        .spawn(|| {
            std::thread::sleep(EARLY_ERRORS_AFTER);
            // A parallel check finds an error twice.
            let mut printed = std::collections::BTreeSet::new();
            loop {
                stitchwort_elab::progress::each_lasting_error(|sources, error| {
                    let line = early_error_line(sources, error);
                    if !printed.contains(&line) {
                        eprintln!("{line}");
                        printed.insert(line);
                    }
                });
                std::thread::sleep(std::time::Duration::from_millis(200));
            }
        });
}

/// The line [`print_errors_early`] prints for `error`: where it is, its code
/// and the start of its message.
fn early_error_line(sources: &stitchwort_syntax::RecordedSources, error: &Diagnostic) -> String {
    const LONGEST: usize = 100;
    let mut message: String = error.message.lines().next().unwrap_or_default().into();
    if let Some((cut, _)) = message.char_indices().nth(LONGEST) {
        message.truncate(cut);
        message.push('…');
    }
    let at = place_of(sources, error);
    format!(
        "note: found an error{at} ({}: {message}); still checking, the full report comes at the end",
        error.code
    )
}

/// " at FILE:LINE:COL" for where `error` is, or nothing if that isn't known.
fn place_of(sources: &stitchwort_syntax::RecordedSources, error: &Diagnostic) -> String {
    (error.primary_span())
        .and_then(|span| sources.place(span))
        .map_or(String::new(), |at| format!(" at {at}"))
}

/// Prints on standard error, once for each declaration that takes long
/// because a way of checking it failed and others are being tried, that it is
/// still being checked. The error isn't printed: many a program that meets
/// one is accepted, and its author couldn't tell it from a wrong one
/// (SW-8582). The report at the end has it if it stands, and a check that is
/// stopped shows it ([`report_found_so_far`]).
fn note_held_error(held: stitchwort_elab::progress::Held<'_>) {
    use stitchwort_elab::progress::Held;
    // A parallel check may check a declaration twice.
    static NOTED: std::sync::Mutex<BTreeSet<String>> = std::sync::Mutex::new(BTreeSet::new());
    let Held::Found {
        declaration,
        sources,
        error,
        elapsed,
    } = held
    else {
        return;
    };
    let first = (NOTED.lock().unwrap_or_else(|e| e.into_inner())).insert(declaration.to_string());
    if first {
        eprintln!(
            "note: still checking `{declaration}`, for {} s so far: one way of checking it failed{}, \
             and others are being tried (stop the check to see its error)",
            elapsed.as_secs().max(1),
            place_of(sources, error)
        );
    }
}

// ---- Goals -------------------------------------------------------------

/// `--strict`: open goals are errors whatever the project says (D3817).
static STRICT_GOALS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// What an open goal is for this run: `configured` is the project's
/// `check: open-goals:`, if it has one.
fn open_goals_mode(
    configured: Option<stitchwort_cli::project::OpenGoals>,
) -> stitchwort_cli::project::OpenGoals {
    if STRICT_GOALS.load(std::sync::atomic::Ordering::Relaxed) {
        stitchwort_cli::project::OpenGoals::Fail
    } else {
        configured.unwrap_or_default()
    }
}

/// Under `Warn`, turns the open goals among `reported` into warnings, which
/// don't fail a check; under `Fail` they stay goals, which do.
fn soften_goals(reported: &mut [Diagnostic], mode: stitchwort_cli::project::OpenGoals) {
    if mode == stitchwort_cli::project::OpenGoals::Warn {
        for d in reported.iter_mut().filter(|d| d.severity == Severity::Goal) {
            d.severity = Severity::Warning;
        }
    }
}

/// How many open goals (`?`) are among `reported`.
fn goals_open(reported: &[Diagnostic]) -> usize {
    reported
        .iter()
        .filter(|d| d.severity == Severity::Goal)
        .count()
}

/// `project`'s `stitchwort.yaml`, or `None` after reporting why it can't be
/// read.
fn read_project_config(project: &Project) -> Option<stitchwort_cli::project::Config> {
    let text = std::fs::read_to_string(project.dir.join("stitchwort.yaml")).unwrap_or_default();
    let mut sources = SourceMap::new();
    let id = sources.add("stitchwort.yaml", text.clone());
    match stitchwort_cli::project::parse_config(id, "stitchwort.yaml", &text) {
        Ok(config) => Some(config),
        Err(d) => {
            report(&sources, &[d]);
            None
        }
    }
}

/// "N goals open, reported as warnings": the start of the line `check` and
/// the REPL print when open goals don't fail the check.
fn open_goals_allowed(goals: usize) -> String {
    let s = if goals == 1 { "" } else { "s" };
    format!(
        "{goals} goal{s} open, reported as warnings (`--strict` or `check: open-goals: error` \
         makes them errors)"
    )
}

/// The error lines of the summary (docs/proposals/tests-with-errors.md
/// §4.3): which declarations have an error, and which can't be checked
/// until one is fixed. Nothing for a project without errors.
fn report_errors(session: &Session) {
    let errors = session.errors();
    if !errors.has.is_empty() {
        let names: Vec<String> = (errors.has.iter().take(3))
            .map(|e| format!("`{}`", e.declaration))
            .collect();
        let shown = match (names.as_slice(), errors.has.len()) {
            ([one], _) => one.clone(),
            ([a, b], 2) => format!("{a} and {b}"),
            ([a, b, c], 3) => format!("{a}, {b} and {c}"),
            (names, n) => format!("{} and {} more", names.join(", "), n - names.len()),
        };
        let s = if errors.has.len() == 1 { "" } else { "s" };
        let hidden = match errors.hidden {
            0 => String::new(),
            n => format!(" ({n} more hidden after a syntax error)"),
        };
        eprintln!("{} error{s}: in {shown}{hidden}", errors.has.len());
    }
    let waiting = &errors.waiting;
    if !waiting.is_empty() {
        let s = if waiting.len() == 1 { "" } else { "s" };
        eprintln!(
            "{} declaration{s} can't be checked until an error is fixed:",
            waiting.len()
        );
        let width = waiting.iter().map(|w| w.name.len()).max().unwrap_or(0);
        const SHOWN: usize = 20;
        for w in waiting.iter().take(SHOWN) {
            eprintln!("  {:width$}  {}", w.name, w.in_words());
        }
        if waiting.len() > SHOWN {
            eprintln!("  and {} more", waiting.len() - SHOWN);
        }
    }
}

/// The goal count line, then what relies on the goals and what can't be
/// checked until they are filled (docs/proposals/using-unfinished-proofs.md
/// §5.1), after the goals themselves. `warn` is `check: open-goals: warn`,
/// which reports the goals as warnings that don't fail the check. Before
/// them, the error lines, and what relies on a declaration with an error
/// that stands in for its statement (docs/proposals/tests-with-errors.md
/// §4.3, D3527).
fn report_goals(session: &Session, reported: &[Diagnostic]) {
    use stitchwort_driver::reliance::{
        Dependent, GoalPlace, describe_goals, is_goal, summary_lines,
    };
    report_errors(session);
    let goals = reported.iter().filter(|d| is_goal(d)).count();
    let stand_ins = (session.elab.assumptions().iter()).any(|a| session.elab.is_error_stand_in(*a));
    if goals == 0 && !stand_ins {
        return;
    }
    let reliance = session.reliance(reported);
    // Each dependent with only the gaps of one kind, if it has any.
    let of_kind = |list: &[Dependent], error: bool| -> Vec<Dependent> {
        (list.iter())
            .filter_map(|d| {
                let gaps: Vec<GoalPlace> = (d.goals.iter())
                    .filter(|g| g.is_error() == error)
                    .cloned()
                    .collect();
                (!gaps.is_empty()).then(|| Dependent {
                    name: d.name.clone(),
                    goals: gaps,
                    why: d.why.clone(),
                })
            })
            .collect()
    };
    // What waits for an error is listed with the errors, above.
    let relying = of_kind(&reliance.relying, true).len();
    if relying > 0 {
        let (s, rely) = if relying == 1 {
            ("", "relies")
        } else {
            ("s", "rely")
        };
        eprintln!(
            "{relying} declaration{s} {rely} on a declaration with an error, checked assuming \
             its statement"
        );
    }
    if goals > 0 {
        let allowed = reported
            .iter()
            .any(|d| d.severity == Severity::Warning && d.code == "GOAL");
        let s = if goals == 1 { "" } else { "s" };
        if allowed {
            eprintln!(
                "{}; `stitchwort audit` fails what relies on {}",
                open_goals_allowed(goals),
                if goals == 1 { "it" } else { "them" }
            );
        } else {
            eprintln!("{goals} goal{s} open");
        }
        let relying = of_kind(&reliance.relying, false).len();
        let blocked: Vec<(String, String)> = (of_kind(&reliance.blocked, false).into_iter())
            .map(|b| {
                let why = b.why.in_words(&describe_goals(&b.goals, true));
                (b.name, why)
            })
            .collect();
        for line in summary_lines(relying, &blocked, " (`stitchwort goal` lists them)") {
            eprintln!("{line}");
        }
    }
}

/// For a `check --only` that found errors: a line for each theorem `asked`
/// for, since the errors may all be elsewhere (SW-8604). None if each has an
/// error of its own, which the report shows, or if nothing was checked (a name
/// that is no theorem, say), which it says too.
#[inline(never)]
fn report_only_verdicts(session: &Session, asked: &[String], reported: &[Diagnostic]) {
    use stitchwort_driver::only_verdicts::Verdict;
    if asked.is_empty() || reported.iter().all(|d| d.severity != Severity::Error) {
        return;
    }
    let verdicts = session.only_verdicts(asked);
    if [Verdict::Failed, Verdict::NotChecked]
        .iter()
        .any(|only| verdicts.iter().all(|(_, v)| v == only))
    {
        return;
    }
    for (theorem, verdict) in verdicts {
        eprintln!("{}", verdict.line(&theorem));
    }
}

// ---- Projects ----------------------------------------------------------

struct Project {
    dir: PathBuf,
    /// The project folder's name, for messages.
    name: String,
    files: DiskFiles,
}

/// The project folder's name: its last component, as the filesystem has it.
fn project_name(dir: &Path) -> String {
    dir.canonicalize()
        .ok()
        .as_deref()
        .and_then(Path::file_name)
        .or_else(|| dir.file_name())
        .map_or("project".to_string(), |n| n.to_string_lossy().to_string())
}

/// The project for a command that also takes a single file by its path: the
/// `--project` folder, or the nearest one at or above the current folder.
/// If there is none, a note says how to give it a file: `what` is what the
/// command does to one (`check`), and `example` how (`check hello.sw`).
fn locate_project(flag: Option<&Path>, what: &str, example: &str) -> Option<Project> {
    locate_project_or(flag, &by_its_path(what, example))
}

/// [`locate_project`]'s note.
fn by_its_path(what: &str, example: &str) -> String {
    format!("to {what} a single file, pass its path, as in `stitchwort {example}`")
}

/// The note for a command that takes no single file, and has no other that
/// does the same for one.
const PROJECT_ONLY: &str = "this command works on a project, not on a single file: run it in \
                            the project's folder, or name the folder with `--project`";

/// [`locate_project`] with the note to give if there is no project at or
/// above the current folder: what works for a file outside one.
fn locate_project_or(flag: Option<&Path>, note: &str) -> Option<Project> {
    let dir = match flag {
        Some(dir) => {
            if !dir.join("stitchwort.yaml").is_file() {
                eprintln!("error: there's no stitchwort.yaml in {}", dir.display());
                return None;
            }
            dir.to_path_buf()
        }
        None => {
            let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
            let Some(dir) = find_project(&cwd) else {
                eprintln!(
                    "error: there's no stitchwort.yaml in {} or any folder above it",
                    cwd.display()
                );
                eprintln!("  note: {note}");
                return None;
            };
            dir
        }
    };
    Some(Project {
        name: project_name(&dir),
        files: DiskFiles { root: dir.clone() },
        dir,
    })
}

/// In `stitchwort lint` of named namespaces, takes the lints of the
/// namespaces they use (and not named) out of `reported`, and counts them in
/// [`DEPENDENCY_LINTS`]: they are not what was asked for, and a count of the
/// named ones must not include them.
fn leave_out_dependency_lints(
    sources: &SourceMap,
    target: &Target,
    reported: &mut Vec<Diagnostic>,
) {
    let (Target::Namespaces(named) | Target::Subtrees(named)) = target else {
        return;
    };
    let named_file = |d: &Diagnostic| {
        let Some(span) = d.primary_span() else {
            return true;
        };
        let text = &sources.get(span.file).text;
        match parse_namespace_line(span.file, text, STACK) {
            Ok(Some(line)) => named.iter().any(|n| is_under(&line.path.text, n)),
            _ => true,
        }
    };
    let before = reported.len();
    reported.retain(|d| !stitchwort_cli::lint::is_lint(d) || named_file(d));
    DEPENDENCY_LINTS.fetch_add(
        before - reported.len(),
        std::sync::atomic::Ordering::Relaxed,
    );
}

/// Loads the namespaces `target` needs; reports what's wrong, or the
/// warnings, and keeps what it reported in `reported`.
fn load_project_into(
    session: &mut Session,
    project: &Project,
    target: &Target,
    reported: &mut Vec<Diagnostic>,
) -> bool {
    load_project_counting(
        session,
        project,
        &project.files,
        target,
        Load::Everything,
        None,
        None,
        reported,
    )
    .is_some()
}

/// [`load_project_into`], giving the number of namespaces checked. `file` is
/// the one file that was asked for, if one was ([`report_file_first`]).
#[allow(clippy::too_many_arguments)]
fn load_project_counting(
    session: &mut Session,
    project: &Project,
    files: &dyn Files,
    target: &Target,
    load: Load,
    config: Option<&stitchwort_cli::project::Config>,
    file: Option<&str>,
    reported: &mut Vec<Diagnostic>,
) -> Option<(usize, Option<TheoremCount>)> {
    let open_goals = open_goals_mode(config.and_then(|c| c.open_goals));
    match session.load_project_for(files, &project.name, target, load) {
        Ok(loaded) => {
            reported.extend(std::mem::take(&mut session.warnings));
            if lint_mode() {
                leave_out_dependency_lints(&session.sources, target, reported);
            }
            soften_goals(reported, open_goals);
            stitchwort_elab::progress::found_reported();
            report_file_first(session, reported, file);
            Some((loaded.checked.len(), loaded.theorems))
        }
        Err(diagnostics) => {
            stitchwort_elab::progress::found_reported();
            report_file_first(session, &diagnostics, file);
            reported.extend(diagnostics);
            None
        }
    }
}

/// [`report`], or where one `file` of the project was asked for, what is wrong
/// in it first, and then, under a line that says so, what is wrong in others.
fn report_file_first(session: &Session, diagnostics: &[Diagnostic], file: Option<&str>) {
    let sources = &session.sources;
    let Some(file) = file else {
        return report(sources, diagnostics);
    };
    let (own, others): (Vec<Diagnostic>, Vec<Diagnostic>) = (diagnostics.iter().cloned())
        .partition(|d| {
            d.primary_span()
                .is_none_or(|span| sources.get(span.file).name.as_str() == file)
        });
    report(sources, &own);
    let errors = |list: &[Diagnostic]| {
        (list.iter())
            .filter(|d| d.severity == Severity::Error)
            .count()
    };
    let what = match errors(&others) {
        0 => None,
        1 => Some("an error in another file".to_string()),
        n => Some(format!("{n} errors in other files")),
    };
    if let Some(what) = what {
        if errors(&own) == 0 && !something_checked(session) {
            eprintln!("`{file}` can't be tested yet: {what} of its project");
        } else {
            eprintln!("{what} of the project, not in `{file}`:");
        }
    }
    report(sources, &others);
}

// ---- Files -------------------------------------------------------------

/// If `path` is in a project, what `E-FILE-MODE` needs to say why the file
/// can't use it: the project's namespaces, found by reading only its
/// configuration and the namespace line of each file (anything that can't
/// be read is ignored). `verb` is "run", "checked", "linted", "tested" or
/// "built".
fn file_mode_context(path: &Path, text: &str, verb: &'static str) -> Option<FileModeContext> {
    let absolute = std::path::absolute(path).ok()?;
    let Some(dir) = find_project(absolute.parent()?) else {
        return beside_context(path, text, verb, None);
    };
    let name = project_name(&dir);
    let mut sources = SourceMap::new();
    let found = project_sources(&DiskFiles { root: dir }, &name, &mut sources).ok()?;
    let mut namespaces = BTreeSet::new();
    for (file, text) in &found {
        let id = sources.add(file.clone(), text.clone());
        if let Ok(Some(line)) = parse_namespace_line(id, text, STACK) {
            namespaces.insert(line.path.text);
        }
    }
    if namespaces.is_empty() {
        return beside_context(path, text, verb, Some(&name));
    }
    let id = sources.add("<file>", text);
    let own = parse_namespace_line(id, text, STACK).ok().flatten();
    let note = match (&own, verb) {
        (Some(n), "run") => format!(
            "to use the project, run a function by name: `stitchwort run {}.main`",
            n.path.text
        ),
        (Some(n), "checked") => format!(
            "to use the project, check the namespace: `stitchwort check {}`",
            n.path.text
        ),
        (Some(n), "linted") => format!(
            "to use the project, lint the namespace: `stitchwort lint {}`",
            n.path.text
        ),
        (Some(n), "tested") => format!(
            "to use the project, test the namespace: `stitchwort test {}`",
            n.path.text
        ),
        (Some(n), _) => format!(
            "to use the project, build the namespace: `stitchwort build --js {}`",
            n.path.text
        ),
        (None, _) => {
            // Not one the project has: the file would be a part of that.
            let guess = own_namespace(path, &name).filter(|guess| !namespaces.contains(guess));
            let name = guess.as_deref().unwrap_or("Name");
            format!(
                "to use the project, start the file with `namespace {name}` and use the name, as \
                 in `stitchwort run {name}.main`"
            )
        }
    };
    Some(FileModeContext {
        file: path.display().to_string(),
        own: own.as_ref().map(|n| n.path.text.clone()),
        verb,
        namespaces: (namespaces.into_iter())
            .map(|ns| (ns, format!("a namespace of the project {name}/")))
            .collect(),
        note,
    })
}

/// The namespace to suggest for the file at `path`, which has none, in the
/// project `project`.
fn own_namespace(path: &Path, project: &str) -> Option<String> {
    let file = path.file_name()?.to_str()?;
    stitchwort_driver::project::namespace_for(file, project, &|first| first == "Main")
}

/// [`file_mode_context`] for a file in no project, or in one (`project`)
/// whose files don't say their namespaces: the files beside it that it
/// imports, `Shop/Prices.sw` for `import Shop.Prices`, and how to check them
/// together. `None` if it imports none.
fn beside_context(
    path: &Path,
    text: &str,
    verb: &'static str,
    project: Option<&str>,
) -> Option<FileModeContext> {
    let mut sources = SourceMap::new();
    let id = sources.add("<file>", text);
    let own = (parse_namespace_line(id, text, STACK).ok().flatten()).map(|line| line.path.text);
    // `namespace Shop.Basket` is `Shop/Basket.sw` in the folder its imports
    // are found from, if the file is where its namespace says.
    let mut root = path.parent()?;
    if let Some(own) = &own {
        let folders = own.split('.').rev().skip(1).collect::<Vec<_>>();
        if (root.iter().rev().zip(&folders))
            .filter(|(a, b)| *a == **b)
            .count()
            == folders.len()
        {
            root = root.ancestors().nth(folders.len())?;
        }
    }
    let mut namespaces = BTreeMap::new();
    for line in text.lines() {
        let Some(import) = line.strip_prefix("import ") else {
            continue;
        };
        let import = import.split_whitespace().next().unwrap_or_default();
        if import.is_empty() || import.contains(['/', '\\']) {
            continue;
        }
        let file = root.join(format!("{}.sw", import.replace('.', "/")));
        if file != path && file.is_file() {
            namespaces.insert(import.to_string(), format!("in `{}`", file.display()));
        }
    }
    if namespaces.is_empty() {
        return None;
    }
    let command = match verb {
        "run" => "run",
        "linted" => "lint",
        "tested" => "test",
        "built" => "build --js",
        _ => "check",
    };
    let guess = own_namespace(path, project.unwrap_or_default());
    let name = own.as_deref().or(guess.as_deref()).unwrap_or("Name");
    let named = match verb {
        "run" => format!("{name}.main"),
        _ => name.to_string(),
    };
    let lines = "start each file with its namespace";
    let note = match project {
        Some(_) => format!(
            "to use the project, {lines} (`namespace {name}`), and name it: `stitchwort {command} \
             {named}`"
        ),
        None => {
            let folder = match root.display().to_string() {
                here if here.is_empty() => "this folder".to_string(),
                there => format!("`{there}`"),
            };
            let config = if root.file_name().is_some_and(|name| name == "src") {
                format!("an empty `stitchwort.yaml` in the folder that {folder} is in")
            } else {
                format!("a `stitchwort.yaml` that says `sources: [.]` in {folder}")
            };
            format!(
                "files that use each other are a project: put {config}, {lines} (`namespace \
                 {name}`), and name it there: `stitchwort {command} {named}`"
            )
        }
    };
    Some(FileModeContext {
        file: path.display().to_string(),
        own,
        verb,
        namespaces,
        note,
    })
}

fn load(session: &mut Session, path: &Path) -> bool {
    load_file(session, path, None)
}

/// Loads a file on its own. With a `verb`, a file inside a project that
/// uses the project is told why it can't.
fn load_file(session: &mut Session, path: &Path, verb: Option<&'static str>) -> bool {
    load_file_into(session, path, verb, &mut Vec::new())
}

/// Says why a folder given where a file is expected can't be read, and how
/// to name what to read instead. `verb` is the file's mode (`"checked"`,
/// `"linted"`, `"tested"`, `"run"`, `"built"`), which names the command in
/// the fix.
fn report_folder_target(path: &Path, verb: Option<&'static str>) {
    let dir = path.display();
    let command = match verb {
        Some("tested") => "test",
        Some("linted") => "lint",
        Some("run") => "run",
        Some("built") => "build",
        _ => "check",
    };
    if path.join("stitchwort.yaml").is_file() {
        eprintln!(
            "error: `{dir}` is a project folder: to {command} the whole project, run \
             `stitchwort {command} --project {dir}`"
        );
    } else {
        eprintln!(
            "error: `{dir}` is a folder: name the `.sw` files to {command}, or a project's namespaces"
        );
    }
}

/// The text of the file a command names, or `None`, having said why it can't
/// be read. `verb` is as for [`report_folder_target`].
fn read_file_target(path: &Path, verb: Option<&'static str>) -> Option<String> {
    if path.is_dir() {
        report_folder_target(path, verb);
        return None;
    }
    match std::fs::read_to_string(path) {
        Ok(text) => Some(text),
        Err(err) => {
            eprintln!("error: can't read {}: {err}", path.display());
            None
        }
    }
}

/// [`load_file`], also keeping what it reported in `reported`.
fn load_file_into(
    session: &mut Session,
    path: &Path,
    verb: Option<&'static str>,
    reported: &mut Vec<Diagnostic>,
) -> bool {
    let Some(text) = read_file_target(path, verb) else {
        return false;
    };
    let context = verb.and_then(|verb| file_mode_context(path, &text, verb));
    let folder = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    if let Some(name) = path.file_name().and_then(|n| n.to_str()) {
        session.include_in_folder(
            std::rc::Rc::new(DiskFiles {
                root: folder.to_path_buf(),
            }),
            name,
        );
    }
    match session.load_file(&path.display().to_string(), &text, context) {
        Ok(_) => {
            reported.extend(std::mem::take(&mut session.warnings));
            soften_goals(reported, open_goals_mode(None));
            stitchwort_elab::progress::found_reported();
            report(&session.sources, reported);
            true
        }
        Err(diagnostics) => {
            stitchwort_elab::progress::found_reported();
            report(&session.sources, &diagnostics);
            reported.extend(diagnostics);
            false
        }
    }
}

/// Checks the library files that `files`, just checked in `session`, import
/// from without using what they declare: nothing else would tell of their
/// errors, and the files would pass for ones that build on a sound library.
/// With all of the library in the check cache (`cache`, for the folder
/// `base`) there is nothing to check. `Err` once the errors are reported, with
/// whether they are that a check was stopped early.
fn check_unused_imports(
    session: &Session,
    files: &[FileId],
    navigation: bool,
    cache: &CacheArgs,
    base: &Path,
) -> Result<(), bool> {
    let mut result = Ok(());
    // Not in the files' own session, which their index is written from. One
    // for them all, so that what several need is checked once.
    let mut checking = None;
    for (library_file, file) in session.unchecked_imports(files) {
        let path = &session.sources.get(file).name;
        let session = checking.get_or_insert_with(|| {
            let mut session = new_session(navigation);
            use_cache(&mut session, cache, base);
            session
        });
        let name = [library_file];
        let Err(errors) = session.elab.check_library_targets(&name) else {
            continue;
        };
        report(&session.sources, &errors);
        eprintln!(
            "error: {path} imports from std/{}, which has errors (nothing in {path} uses what \
             it imports from there)",
            name[0]
        );
        let ran_out = stopped_early(&errors);
        if let Some(diagnostic) = ran_out {
            report_stopped_early_diagnostic(diagnostic);
        }
        result = Err(ran_out.is_some() || result == Err(true));
    }
    result
}

/// Writes the navigation index of `session` to `index` (`-` is standard
/// output).
fn write_index(
    session: &Session,
    ok: bool,
    index: &str,
    root: &str,
    diagnostics: &[Diagnostic],
) -> bool {
    let json = stitchwort_cli::nav::index_json(session, !ok, None, root, diagnostics);
    if index == "-" {
        println!("{json}");
        return true;
    }
    match std::fs::write(index, json) {
        Ok(()) => true,
        Err(err) => {
            eprintln!("error: can't write {index}: {err}");
            false
        }
    }
}

/// Says once, on standard error, which edited library definitions have lost
/// their natives ([`Session::natives_off_warning`]).
pub(crate) fn warn_natives_off(session: &Session) {
    static SAID: std::sync::Once = std::sync::Once::new();
    if let Some(warning) = session.natives_off_warning() {
        SAID.call_once(|| eprintln!("{warning}"));
    }
}

/// [`warn_natives_off`] for the library files `checked` and for those that
/// use them and have natives, `elsewhere`. In a session of its own: the one
/// that checked `checked` with its tests can't read from the check cache
/// what uses it, which would take seconds after every check.
#[inline(never)]
fn warn_natives_off_in(checked: &[String], elsewhere: &[String], cache: &CacheArgs) {
    let mut session = new_session(false);
    use_cache(&mut session, cache, Path::new("."));
    let files: Vec<String> = checked.iter().chain(elsewhere).cloned().collect();
    let broken = session.load_for_natives(&files);
    warn_natives_off(&session);
    if let Some(broken) = broken {
        eprintln!("{broken}");
    }
    discard(session);
}

/// `check --std`: the library files and folders `targets` name, with what
/// they need, checked in full: the named files with their tests, which are
/// checked and not run, and their theorems searched if `counterexamples`
/// asks for that.
#[inline(never)]
fn check_std(
    targets: &[String],
    warnings: bool,
    counterexamples: &CounterexampleArgs,
    cache: &CacheArgs,
) -> ExitCode {
    use_index_cache(cache, Path::new("."));
    // The lints of the library files are what a file's author sees, as a
    // program's lints are in a plain `check`; the library's own files are
    // pinned to none, so a real file stays quiet.
    let mut session = started(Session::try_linting_library_for_stack(STACK));
    if !warnings {
        use_cache(&mut session, cache, Path::new("."));
    }
    // The core is checked as every session starts, so a core target needs
    // nothing loaded: it is only counted, and its warnings (`--warnings`)
    // are in the report, which always has the core's.
    let core: Vec<&str> = targets
        .iter()
        .filter(|t| t.as_str() != "Std")
        .flat_map(|t| stitchwort_elab::core_files_named(t))
        .collect();
    let library_targets: Vec<String> = targets
        .iter()
        .filter(|t| t.as_str() == "Std" || stitchwort_elab::core_files_named(t).is_empty())
        .cloned()
        .collect();
    // With their tests, so that a file this passes has tests that check:
    // `test --std` then only has to run them (SW-7977).
    match (session.elab).check_library_targets_with_tests(&library_targets) {
        Ok(files) => {
            if warnings {
                report_library_warnings(&session, &files);
            } else {
                report_library_findings(&session, &files);
            }
            if !files.is_empty() {
                let plural = if files.len() == 1 { "" } else { "s" };
                eprintln!("checked {} standard library file{plural}", files.len());
            }
            if !core.is_empty() {
                let plural = if core.len() == 1 { "" } else { "s" };
                eprintln!(
                    "checked {} core file{plural} (the core is checked as every session starts)",
                    core.len()
                );
            }
            let mut ok = true;
            if counterexamples.counterexamples {
                let named: Vec<String> = (files.iter().cloned())
                    .chain(core.iter().map(|file| file.to_string()))
                    .collect();
                ok = search_counterexamples(counterexamples, |budget| {
                    session.search_library_theorems(budget, &named)
                });
            }
            let elsewhere = session.natives_elsewhere(&files, !core.is_empty());
            if elsewhere.is_empty() {
                warn_natives_off(&session);
                discard(session);
            } else {
                discard(session);
                warn_natives_off_in(&files, &elsewhere, cache);
            }
            exit(ok)
        }
        Err(diagnostics) => {
            report(&session.sources, &diagnostics);
            let stopped = if let Some(diagnostic) = stopped_early(&diagnostics) {
                report_stopped_early_diagnostic(diagnostic);
                true
            } else {
                false
            };
            discard(session);
            if stopped {
                ExitCode::from(STOPPED_EARLY)
            } else {
                ExitCode::FAILURE
            }
        }
    }
}

/// The library's warnings in the files `named` (library paths, `Nat/Arith.sw`),
/// the core always included, in file order. The files they need were
/// elaborated too; theirs are for their own check.
fn named_library_warnings(session: &Session, named: &[String]) -> Vec<Diagnostic> {
    let styled = |name: &str| {
        name == "<prelude>"
            || name
                .strip_prefix("std/")
                .is_some_and(|path| named.iter().any(|n| n == path))
    };
    let mut all = session.library_warning_report(&styled);
    all.retain(|d| {
        d.primary_span()
            .is_none_or(|s| styled(&session.sources.get(s.file).name))
    });
    all.sort_by_key(|d| {
        d.primary_span().map_or((String::new(), 0), |s| {
            (session.sources.get(s.file).name.clone(), s.start)
        })
    });
    all
}

/// `check --std` without `--warnings`: the warnings of the files named and
/// the lint-hint count, rendered as `check FILE` renders them (hint lints
/// themselves are only counted).
fn report_library_findings(session: &Session, named: &[String]) {
    let all = named_library_warnings(session, named);
    report(&session.sources, &all);
    let (_, lint_line) = lint_summary(&all, true);
    if let Some(line) = lint_line {
        eprintln!("{line}");
    }
}

/// `check --std --warnings`: each warning the library gave, then a count
/// by code and file. `named` are the library paths (`Nat/Arith.sw`) the
/// check named; the core is always included.
fn report_library_warnings(session: &Session, named: &[String]) {
    let all = named_library_warnings(session, named);
    report(&session.sources, &all);
    let mut counts: std::collections::BTreeMap<(String, String), usize> = Default::default();
    for d in &all {
        let file = d.primary_span().map_or_else(
            || "?".to_string(),
            |s| session.sources.get(s.file).name.clone(),
        );
        *counts.entry((d.code.to_string(), file)).or_default() += 1;
    }
    println!("code\tfile\tcount");
    for ((code, file), n) in &counts {
        println!("{code}\t{file}\t{n}");
    }
    eprintln!("{} library warning(s)", all.len());
}

/// For `check --only` of files: what is left out of each, or `None`, having
/// said why. A file of a project isn't on its own: its theorems are its
/// namespace's.
#[inline(never)]
fn plan_only_in_files(
    paths: &[String],
    only: &[String],
) -> Option<Vec<stitchwort_driver::only_files::FilePlan>> {
    let std = stitchwort_elab::std_text();
    let std_root = (std.dir.as_ref()).and_then(|dir| std::fs::canonicalize(dir).ok());
    let mut files = Vec::new();
    for path in paths {
        if let Some(root) = &std_root
            && let Some(name) = library_relative_path(root, std.library, path)
        {
            eprintln!(
                "error: --only doesn't work on a standard library file, which is checked whole: \
                 `stitchwort check --std {name}`"
            );
            return None;
        }
        let text = read_file_target(Path::new(path), Some("checked"))?;
        if let Ok(Some((dir, _, own))) = project_of_file(Path::new(path), None) {
            eprintln!("error: --only names theorems of a project's namespaces, not of a file");
            if let (Some(own), Some(name)) = (own, only.first()) {
                let full = if name.starts_with(&format!("{own}.")) {
                    name.clone()
                } else {
                    format!("{own}.{name}")
                };
                eprintln!(
                    "{path} is a file of the project in {}: name the theorem in full and leave \
                     the file out, as in `stitchwort check --only {full}`",
                    dir.display()
                );
            }
            return None;
        }
        files.push((path.clone(), text));
    }
    let mut sources = SourceMap::new();
    match stitchwort_driver::only_files::plan_files(&mut sources, &files, only, STACK) {
        Ok(plans) => Some(plans),
        Err(errors) => {
            report(&sources, &errors);
            None
        }
    }
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn check(
    targets: &[String],
    project: Option<&Path>,
    index: Option<&str>,
    only: &[String],
    exact: bool,
    (expand, expand_walk, expand_facts, to_stdout): (bool, bool, bool, bool),
    counterexamples: &CounterexampleArgs,
    cache: &CacheArgs,
    (carry_over, recheck, verify_cache): (bool, bool, bool),
    jobs: usize,
) -> ExitCode {
    if to_stdout && !expand_walk && !expand_facts {
        eprintln!("error: --stdout is only for --expand-walk and --expand-facts");
        return ExitCode::FAILURE;
    }
    let files = targets.iter().filter(|t| is_file_target(t)).count();
    if files > 0 && files < targets.len() {
        eprintln!("error: give either files or names in the project, not both");
        return ExitCode::FAILURE;
    }
    let mut plans = Vec::new();
    if files > 0 && !only.is_empty() {
        match plan_only_in_files(targets, only) {
            Some(planned) => plans = planned,
            None => return ExitCode::FAILURE,
        }
    }
    if files > 1 && index.is_some() {
        eprintln!("error: --index takes one file, or namespaces of the project");
        return ExitCode::FAILURE;
    }
    if !lint_mode() {
        print_errors_early();
    }
    if files > 0 {
        let mut ok = true;
        let mut stopped = false;
        use_index_and_core_cache(cache, Path::new("."), recheck);
        if verify_cache {
            eprintln!(
                "note: --verify-cache did nothing: it compares the cache of a project's \
                 namespaces, and a file is checked on its own; name namespaces of the project \
                 instead, or nothing for all of them"
            );
        }
        for (i, path) in targets.iter().enumerate() {
            // Each file gets its own session.
            let mut session = new_session(index.is_some());
            let library = session.sources.len();
            let plan = plans.get_mut(i).map(std::mem::take);
            let (count, asked) = plan.map_or((None, Vec::new()), |planned| {
                let stitchwort_driver::only_files::FilePlan { plan, asked } = planned;
                session.elab.options.skip_theorems = plan.skip;
                (Some((plan.checked, plan.total)), asked)
            });
            if expand {
                session.elab.record_expansions();
            } else if !expand_walk && !expand_facts {
                use_cache(&mut session, cache, Path::new("."));
                session.elab.set_carry_over(carry_over);
                session.elab.set_recheck(recheck);
            }
            let mut reported = Vec::new();
            let loaded = load_file_into(
                &mut session,
                Path::new(path),
                Some(if lint_mode() { "linted" } else { "checked" }),
                &mut reported,
            );
            let goals = goals_open(&reported);
            report_goals(&session, &reported);
            report_only_verdicts(&session, &asked, &reported);
            if let Some(diagnostic) = stopped_early(&reported) {
                report_stopped_early_diagnostic(diagnostic);
                stopped = true;
            }
            let (lint_failed, lint_line) = lint_summary(&reported, loaded);
            ok &= loaded && goals == 0 && !lint_failed;
            let imports = if loaded && !lint_mode() && !(expand || expand_walk || expand_facts) {
                let shown = Path::new(path).display().to_string();
                let file = (session.sources.iter())
                    .filter(|(_, source)| source.name == shown)
                    .last();
                let file: Vec<FileId> = file.map(|(file, _)| file).into_iter().collect();
                check_unused_imports(&session, &file, index.is_some(), cache, Path::new("."))
            } else {
                Ok(())
            };
            if let Err(ran_out) = imports {
                ok = false;
                stopped |= ran_out;
            } else if loaded && goals == 0 {
                match count {
                    Some((checked, total)) if checked < total => eprintln!(
                        "checked {checked} of {total} theorems of {path}: the other {} were NOT \
                         checked",
                        total - checked
                    ),
                    Some((checked, total)) if total > 0 => eprintln!(
                        "checked {checked} of {total} theorems of {path}: all of them were needed"
                    ),
                    _ => eprintln!("checked {path}"),
                }
            }
            if let Some(line) = lint_line {
                eprintln!("{line}");
            }
            report_carried_over(&session, recheck);
            if let Some(index) = index {
                ok = write_index(&session, loaded, index, "", &reported) && ok;
            }
            if counterexamples.counterexamples {
                ok = search_counterexamples(counterexamples, |budget| {
                    session.search_theorems(budget, &|_| true)
                }) && ok;
            }
            if expand || expand_walk || expand_facts {
                let asked: Vec<FileId> = (session.sources.iter().skip(library))
                    .filter(|(_, source)| Path::new(&source.name) == Path::new(path))
                    .map(|(file, _)| file)
                    .collect();
                let base = Path::new(".");
                if expand && loaded {
                    ok = write_expansions(&session, &asked, base) && ok;
                }
                if expand_walk {
                    ok = write_walk_expansions(&session, &asked, base, to_stdout) && ok;
                }
                if expand_facts {
                    ok = write_facts_expansions(&session, &asked, base, to_stdout) && ok;
                }
            }
            drop(session);
        }
        return if stopped {
            ExitCode::from(STOPPED_EARLY)
        } else {
            exit(ok)
        };
    }
    let Some(project) = locate_project(project, "check", "check hello.sw") else {
        return ExitCode::FAILURE;
    };
    let target = if !only.is_empty() {
        Target::Theorems {
            namespaces: targets.to_vec(),
            only: only.to_vec(),
        }
    } else if targets.is_empty() {
        Target::Everything
    } else if exact {
        Target::Namespaces(targets.to_vec())
    } else {
        Target::Subtrees(targets.to_vec())
    };
    let Some(config) = read_project_config(&project) else {
        return ExitCode::FAILURE;
    };
    *REPORTING.lock().unwrap_or_else(|e| e.into_inner()) = Some(Reporting {
        lint: config.lint.clone(),
        open_goals: open_goals_mode(config.open_goals),
        target: target.clone(),
    });
    use_index_and_core_cache(cache, &project.dir, recheck);
    let mut session = new_session(index.is_some());
    let library = session.sources.len();
    if expand {
        session.elab.record_expansions();
    } else if !expand_walk && !expand_facts {
        use_cache(&mut session, cache, &project.dir);
        session.elab.set_carry_over(carry_over);
        session.elab.set_recheck(recheck);
        session.elab.set_verify_cache(verify_cache);
    }
    // Each folder and file is read once, by whichever of the passes below
    // comes first, and all of them see the same text.
    let files = stitchwort_driver::project::ReadOnce::new(&project.files);
    // Quietly one job, so a default of more can't break these.
    let one = [
        (recheck, "--recheck re-checks every entry it loads"),
        (verify_cache, "--verify-cache checks everything itself"),
        (
            carry_over,
            "entries carried over make those after them inexact",
        ),
        (!only.is_empty(), "--only checks part of a namespace"),
        (
            cache.no_project_cache,
            "--no-project-cache writes no namespace entries",
        ),
        (
            expand || expand_walk || expand_facts,
            "the --expand options check without the cache",
        ),
        (cache.no_cache && !PARALLEL_NO_CACHE, "--no-cache"),
    ];
    let one_job = one.iter().find(|(why, _)| *why).map(|(_, why)| *why);
    // What this check reads. Once a check of the same inputs has run to its
    // end, every entry it could write exists and a fill would find nothing
    // to do (SW-4820). Only with several jobs: one job has no fill to skip.
    let store = session.elab.check_cache().filter(|_| !cache.no_cache);
    let several = jobs > 1 && one_job.is_none();
    let inputs = store.as_ref().filter(|_| several).and_then(|_| {
        let modes = session.elab.check_cache_modes();
        stitchwort_driver::parallel::Inputs::read(&files, &project.name, &target, &modes)
    });
    if jobs > 1 {
        let unchanged = inputs
            .as_ref()
            .zip(store.as_ref())
            .is_some_and(|(inputs, store)| inputs.checked_before(&**store));
        match one_job {
            Some(why) => stitchwort_elab::timings::jobs(1, Some(format!("one job: {why}"))),
            None if unchanged => stitchwort_elab::timings::jobs(
                1,
                Some("one job: nothing changed since the last check".to_string()),
            ),
            None => {
                let navigation = index.is_some();
                fill_in_parallel(
                    &mut session,
                    &project,
                    &files,
                    &target,
                    jobs,
                    navigation,
                    cache,
                );
            }
        }
    }
    let mut reported = Vec::new();
    // Only the diagnostics are wanted, unless the loaded namespaces are
    // indexed or searched.
    let load = if index.is_none() && !counterexamples.counterexamples {
        Load::Diagnostics
    } else {
        Load::Everything
    };
    // For measuring a load without proofs (parallel-checking.md §10.6,
    // `measure_load.sh`) before a plain check does it itself: what it
    // reports over a namespace with an error may differ in a note's text.
    if load == Load::Diagnostics
        && !stitchwort_core::env_flag::env_flag_or("STITCHWORT_LOAD_PROOFS", true)
    {
        session.elab.set_load_without_proofs(true);
    }
    let checked = load_project_counting(
        &mut session,
        &project,
        &files,
        &target,
        load,
        Some(&config),
        None,
        &mut reported,
    );
    let goals = goals_open(&reported);
    report_goals(&session, &reported);
    report_only_verdicts(&session, only, &reported);
    let mut stopped = if let Some(diagnostic) = stopped_early(&reported) {
        report_stopped_early_diagnostic(diagnostic);
        true
    } else {
        false
    };
    if let (Some(inputs), Some(store), true, false) = (&inputs, &store, checked.is_some(), stopped)
    {
        inputs.record(&**store);
    }
    let (lint_failed, lint_line) = lint_summary(&reported, checked.is_some());
    let mut ok = checked.is_some() && goals == 0;
    if ok && !lint_mode() && !(expand || expand_walk || expand_facts) {
        let asked = files_asked_for(&session.sources, library, &target);
        let navigation = index.is_some();
        if let Err(ran_out) =
            check_unused_imports(&session, &asked, navigation, cache, &project.dir)
        {
            ok = false;
            stopped |= ran_out;
        }
    }
    if let (true, Some((count, theorems))) = (ok, checked) {
        let plural = if count == 1 { "" } else { "s" };
        match theorems {
            Some(t) if t.checked < t.total => eprintln!(
                "checked {} of {} theorems of the namespaces named: the other {} were NOT \
                 checked ({count} namespace{plural} of {} loaded)",
                t.checked,
                t.total,
                t.total - t.checked,
                project.name
            ),
            Some(t) => eprintln!(
                "checked {} of {} theorems of the namespaces named: all of them were needed \
                 ({count} namespace{plural} of {} loaded)",
                t.checked, t.total, project.name
            ),
            None => eprintln!("checked {count} namespace{plural} of {}", project.name),
        }
    }
    if let Some(line) = lint_line {
        eprintln!("{line}");
    }
    ok &= !lint_failed;
    report_carried_over(&session, recheck);
    if let Some(index) = index {
        let root = format!("{}/", project.name);
        ok = write_index(&session, ok, index, &root, &reported) && ok;
    }
    if counterexamples.counterexamples {
        // The theorems of the namespaces named, and those under them.
        let keep = |path: &str| {
            targets.is_empty()
                || targets.iter().any(|t| {
                    path.strip_prefix(t.as_str())
                        .is_some_and(|rest| rest.starts_with('.'))
                })
        };
        ok = search_counterexamples(counterexamples, |budget| {
            session.search_theorems(budget, &keep)
        }) && ok;
    }
    if expand || expand_walk || expand_facts {
        let asked = files_asked_for(&session.sources, library, &target);
        if expand && ok {
            ok = write_expansions(&session, &asked, &project.dir) && ok;
        }
        if expand_walk {
            ok = write_walk_expansions(&session, &asked, &project.dir, to_stdout) && ok;
        }
        if expand_facts {
            ok = write_facts_expansions(&session, &asked, &project.dir, to_stdout) && ok;
        }
    }
    discard(session);
    if stopped {
        ExitCode::from(STOPPED_EARLY)
    } else {
        exit(ok)
    }
}

/// `check --counterexamples` (D1159, docs/proposals/counterexample-search.md
/// §7.3, §9.3): has `search` search the statements of the theorems asked
/// for, and prints each counterexample (with `--verbose`, a line for every
/// theorem) and a summary. `false` if a counterexample was found.
fn search_counterexamples(
    args: &CounterexampleArgs,
    search: impl FnOnce(
        stitchwort_elab::counterexample::Budget,
    ) -> Vec<stitchwort_cli::counterexample::TheoremSearch>,
) -> bool {
    use stitchwort_cli::counterexample::Verdict;
    use stitchwort_elab::counterexample::ON_REQUEST;
    let budget = ON_REQUEST.for_time(args.counterexample_budget);
    let searches = search(budget);
    let verdicts: Vec<_> = searches.iter().map(|s| s.verdict()).collect();
    // Without --verbose: the counterexamples, and the theorems that checked
    // though no input made their hypotheses true, which may be vacuous (T2
    // of docs/research/agentic-proving.md).
    let shown = |search: &stitchwort_cli::counterexample::TheoremSearch, verdict: Verdict| {
        args.verbose
            || verdict == Verdict::False
            || (verdict == Verdict::NeverHeld && search.checked && !search.refutes)
    };
    let width = searches
        .iter()
        .zip(&verdicts)
        .filter(|(s, (v, _))| shown(s, *v))
        .map(|(s, _)| s.name.len())
        .max()
        .unwrap_or(0);
    let mut counts = [0usize; 6];
    // Of those with none found, how many on weak evidence (SW-903).
    let mut weak = 0;
    for (search, (verdict, line)) in searches.iter().zip(verdicts) {
        counts[verdict as usize] += 1;
        if verdict == Verdict::NoneFound && search.is_weak() {
            weak += 1;
        }
        if !shown(search, verdict) {
            continue;
        }
        let mark = match verdict {
            Verdict::False => "✗",
            Verdict::NoneFound => "~",
            Verdict::NeverHeld if search.checked && !search.refutes => "!",
            _ => "-",
        };
        println!("  {mark} {:width$}  {line}", search.name);
        // On a theorem that checked, a counterexample means something is
        // wrong (§7.3): say what.
        if search.checked
            && let Some(note) = &search.note
        {
            println!(
                "      this theorem checked, so an axiom it uses, the compiler or the search is \
                 wrong; please report it:"
            );
            for line in note.lines() {
                println!("      {line}");
            }
        }
    }
    let total = searches.len();
    let [false_, none, never, gave_up, inconclusive, not_applicable] = counts;
    // Those whose hypotheses never held gave up too: said apart (T2).
    let gave_up = gave_up + never;
    let never = if never > 0 {
        format!(" ({never} with the hypotheses true in no case)")
    } else {
        String::new()
    };
    let weak = if weak > 0 {
        format!(" ({weak} on weak evidence)")
    } else {
        String::new()
    };
    eprintln!(
        "searched {total} theorem{} for counterexamples: {false_} false, {none} with none \
         found{weak}, {gave_up} gave up{never}, {inconclusive} inconclusive, {not_applicable} not \
         applicable",
        if total == 1 { "" } else { "s" }
    );
    false_ == 0
}

/// The project files whose namespaces `target` names, which are those that the
/// `--expand` options may write: not the library's, which are the first `library` of
/// `sources`, nor those of namespaces checked only because one named uses
/// them.
fn files_asked_for(sources: &SourceMap, library: usize, target: &Target) -> Vec<FileId> {
    let files: Vec<(FileId, Option<String>)> = (sources.iter().skip(library))
        .map(|(file, source)| {
            let line = parse_namespace_line(file, &source.text, STACK);
            (file, line.ok().flatten().map(|line| line.path.text.clone()))
        })
        .collect();
    let namespaces = || {
        files
            .iter()
            .filter_map(|(_, namespace)| namespace.as_deref())
    };
    // The namespaces of the theorems `--only` names, if none is named.
    let owners: Vec<&str> = match target {
        Target::Theorems {
            namespaces: named,
            only,
        } if named.is_empty() => (only.iter())
            .filter_map(|theorem| {
                (namespaces().filter(|n| is_under(theorem, n))).max_by_key(|n| n.len())
            })
            .collect(),
        _ => Vec::new(),
    };
    let asked = |namespace: &str| match target {
        Target::Everything => true,
        Target::Namespaces(named) => named.iter().any(|n| n == namespace),
        Target::Subtrees(named) => named.iter().any(|n| is_under(namespace, n)),
        Target::Theorems {
            namespaces: named, ..
        } => owners.contains(&namespace) || named.iter().any(|n| is_under(namespace, n)),
    };
    (files.iter())
        .filter(|(_, namespace)| namespace.as_deref().is_none_or(asked))
        .map(|(file, _)| *file)
        .collect()
}

/// Writes `text`, the expansion of the file called `name`, back to it, read
/// from `base` if it isn't found as it is; says `expanded` and the file, or
/// that it can't be written. Whether it was.
fn write_expanded(name: &str, base: &Path, text: &str, expanded: &str) -> bool {
    // A project's files are named from the folder above it.
    let name = Path::new(name);
    let path = [
        Some(name.to_path_buf()),
        Some(base.join(name)),
        base.parent().map(|p| p.join(name)),
    ]
    .into_iter()
    .flatten()
    .find(|p| p.exists())
    .unwrap_or_else(|| name.to_path_buf());
    if let Err(e) = std::fs::write(&path, text) {
        eprintln!("error: can't write {}: {e}", path.display());
        return false;
    }
    eprintln!("expanded {expanded} in {}", path.display());
    true
}

/// `check --expand-repeatedly`: writes back each file with a `rewrite
/// repeatedly` checked, each call replaced by its `rewrite` steps
/// ([`stitchwort_elab::expansion_text`]). Only the files `asked` are written:
/// without the check cache the files they use are checked too. Whether every
/// call in them was expanded.
fn write_expansions(session: &Session, asked: &[FileId], base: &Path) -> bool {
    let expansions = session.elab.take_expansions();
    let mut ok = true;
    for (file, source) in asked.iter().map(|&file| (file, session.sources.get(file))) {
        if !expansions.iter().any(|e| e.call.file == file) {
            continue;
        }
        let (text, done, refused) = stitchwort_elab::expand_file(&source.text, file, &expansions);
        for (offset, why) in refused {
            let line = source.text[..offset].matches('\n').count() + 1;
            eprintln!("{}:{line}: not expanded: {why}", source.name);
            ok = false;
        }
        let plural = if done == 1 { "" } else { "s" };
        if !write_expanded(&source.name, base, &text, &format!("{done} call{plural}")) {
            return false;
        }
    }
    ok
}

/// `check --expand-walk`: writes back each file with a walk checked, each
/// replaced by the chain it stands for
/// ([`stitchwort_elab::expand_walk_file`]), and prints each walk's trace.
/// With `to_stdout`, prints the expanded text on standard output instead of
/// writing it, and puts the trace on standard error. Only for the files
/// `asked`, as [`write_expansions`].
fn write_walk_expansions(
    session: &Session,
    asked: &[FileId],
    base: &Path,
    to_stdout: bool,
) -> bool {
    let expansions = session.elab.take_walk_expansions();
    for (file, source) in asked.iter().map(|&file| (file, session.sources.get(file))) {
        let mine: Vec<_> = expansions.iter().filter(|e| e.span.file == file).collect();
        if mine.is_empty() {
            continue;
        }
        for e in &mine {
            let line = source.text[..e.span.range().start].matches('\n').count() + 1;
            let header = format!("{}:{line}: walk", source.name);
            if to_stdout {
                eprintln!("{header}");
            } else {
                println!("{header}");
            }
            for step in &e.trace {
                let step = stitchwort_elab::walk_trace_line(&source.text, step);
                if to_stdout {
                    eprintln!("  {step}");
                } else {
                    println!("  {step}");
                }
            }
        }
        let (text, done) = stitchwort_elab::expand_walk_file(&source.text, file, &expansions);
        let plural = if done == 1 { "" } else { "s" };
        if to_stdout {
            print!("{text}");
            eprintln!("expanded {done} walk{plural} in {}", source.name);
            continue;
        }
        if !write_expanded(&source.name, base, &text, &format!("{done} walk{plural}")) {
            return false;
        }
    }
    true
}

/// `check --expand-facts`: writes back each file with a `byFacts` checked,
/// each replaced by the term it found ([`stitchwort_elab::expand_walk_file`],
/// which writes the pieces). With `to_stdout`, prints the expanded text on
/// standard output instead, leaving the file unchanged. Only for the files
/// `asked`, as [`write_expansions`].
fn write_facts_expansions(
    session: &Session,
    asked: &[FileId],
    base: &Path,
    to_stdout: bool,
) -> bool {
    let (expansions, kept) = session.elab.take_facts_expansions();
    for (file, source) in asked.iter().map(|&file| (file, session.sources.get(file))) {
        for (span, why) in kept.iter().filter(|(s, _)| s.file == file) {
            let line = source.text[..span.start as usize].matches('\n').count() + 1;
            eprintln!("{}:{line}: not expanded: {why}", source.name);
        }
        let listed = to_stdout && kept.iter().any(|(s, _)| s.file == file);
        if !listed && !expansions.iter().any(|e| e.span.file == file) {
            continue;
        }
        let (text, done) = stitchwort_elab::expand_walk_file(&source.text, file, &expansions);
        let plural = if done == 1 { "" } else { "s" };
        if to_stdout {
            print!("{text}");
            eprintln!("expanded {done} byFacts call{plural} in {}", source.name);
            continue;
        }
        if !write_expanded(
            &source.name,
            base,
            &text,
            &format!("{done} byFacts call{plural}"),
        ) {
            return false;
        }
    }
    true
}

/// Prints a "still checking" note, once: with `check --jobs`, a slow
/// declaration may be checked by an interface job and a proof job, or by a
/// worker and the check after the fill, and its notes, which count
/// evaluation steps, are then the same text.
fn print_progress_note(note: &str) {
    static PRINTED: std::sync::Mutex<std::collections::BTreeSet<String>> =
        std::sync::Mutex::new(std::collections::BTreeSet::new());
    let first = (PRINTED.lock().unwrap_or_else(|e| e.into_inner())).insert(note.to_string());
    if first {
        eprintln!("note: {note}");
    }
}

/// Says, before a `search` that finds the library not yet checked in its
/// cache directory, what the wait is for. `search` loads every library
/// file, where `check` loads only those a program uses, so the first search
/// checks most of the library from source: a minute or more,
/// against a second or two once the entries are there. They are found again
/// only by the build that wrote them.
fn note_library_check_before_search(cache_dir: &Path) {
    eprintln!(
        "note: checking the standard library before searching it: this can take a minute or more, \
         once for this library and this build of stitchwort (the result is kept in {})",
        cache_dir.display()
    );
}

/// How long a command checks library files from source before
/// [`note_library_check`] says so.
const LIBRARY_CHECK_WAIT: std::time::Duration = std::time::Duration::from_secs(3);

/// Says, for any command but `search`, what a wait is for: the library files
/// the program uses have no entry in the cache, and
/// checking them from source has taken [`LIBRARY_CHECK_WAIT`] so far.
fn note_library_check(cache_dir: &Path) {
    eprintln!(
        "note: checking the parts of the standard library this uses: this can take a minute or \
         two, once for this library and this build of stitchwort (the result is kept in {})",
        cache_dir.display()
    );
}

/// Says how far the library's check has come, while it goes on
/// (`stitchwort_elab::library_wait`): the files it needs aren't all known at
/// the start, so the second number may grow.
fn note_library_progress(ready: usize, needed: usize) {
    eprintln!("note: {ready} of the {needed} standard library files this needs are ready");
}

/// After `check --carry-over`: how many units came from entries carried over
/// from another build, which this build's elaborator didn't check
/// (docs/proposals/check-cache-across-updates.md §8: the label is the whole
/// defence against taking such a check for a full one). Then, after a
/// carry-over across a kernel change or `check --recheck`, how many entries
/// this kernel checked again, and refused (with `recheck`, always a line).
fn report_carried_over(session: &Session, recheck: bool) {
    let stats = session.elab.check_cache_stats();
    // The whole namespaces this check answered from their entries, for
    // `--timings`' summary line: ones it replayed, and ones it left out
    // unneeded.
    stitchwort_elab::timings::cache_namespaces(stats.namespace_hits, stats.namespace_skipped);
    // The read recorder's shadow counts, for Overmind's verify runs and
    // `STITCHWORT_CACHE_DEBUG` (docs/proposals/cache-end-state.md §5.4).
    if session.elab.verifies_cache()
        || stitchwort_core::env_flag::env_flag("STITCHWORT_CACHE_DEBUG")
    {
        eprintln!("{}", stats.shadow_line());
    }
    if let Some(units) = stats.carried_over_units() {
        eprintln!(
            "carried over from another build: {units}; this kernel accepted them, but this \
             build didn't elaborate them (a check without --carry-over does)"
        );
    }
    match stats.rechecked_units() {
        Some(units) => eprintln!("checked again by this kernel, without elaborating: {units}"),
        // So that `--recheck` with nothing to check (no cache, an empty
        // one) doesn't look like an audit that passed.
        None if recheck => eprintln!("checked again by this kernel: nothing"),
        None => {}
    }
}

/// `check --jobs N` (docs/proposals/parallel-checking.md §9): fills the
/// check cache `session` uses with `jobs` workers, before `session` checks
/// `target` as usual. With `--no-cache`, if the workers ran, `session` is
/// given the run's store in memory, which they filled.
fn fill_in_parallel(
    session: &mut Session,
    project: &Project,
    files: &(dyn Files + Sync),
    target: &Target,
    jobs: usize,
    navigation: bool,
    cache: &CacheArgs,
) {
    use stitchwort_driver::check_cache::{CheckCache, MemoryStore};
    use stitchwort_elab::cache::Store;
    let memory = cache.no_cache.then(MemoryStore::default);
    let dir = cache_dir(cache, &project.dir);
    let make_store = || -> std::rc::Rc<dyn Store> {
        match (&memory, &dir) {
            (Some(memory), _) => std::rc::Rc::new(memory.clone()),
            (None, Some(dir)) => std::rc::Rc::new(CheckCache::at(dir)),
            (None, None) => unreachable!("a cache directory unless --no-cache"),
        }
    };
    let seed = std::env::var("STITCHWORT_JOBS_SEED")
        .ok()
        .and_then(|v| v.trim().parse::<u64>().ok());
    let make_session = move |_: usize| new_session(navigation);
    let fill = stitchwort_driver::parallel::fill(
        files,
        &project.name,
        target,
        &stitchwort_driver::parallel::Jobs {
            count: jobs,
            stack: STACK,
            make_session: &make_session,
            make_store: &make_store,
            seed,
            // Stage 3 (parallel-checking-stage-3.md), off for comparison.
            statements_first: stitchwort_core::env_flag::env_flag_or(
                "STITCHWORT_STATEMENTS_FIRST",
                true,
            ),
            cancel: None,
            free_sessions: false,
            watch: None,
        },
    );
    let note = if fill.ran {
        format!(
            "{} workers: {} namespaces had entries, {} filled, {} left to the check after; \
             {} dependencies elaborated again, {} entries refused, {} late misses, \
             {} waits for a library file given up; \
             {} interface passes, {} interface entries ({} proofs left out, loaded {} times), \
             {} proof jobs against unproved theorems, {} digest mismatches, \
             {} rewinds dropping {} namespaces, {} worker panics",
            fill.workers,
            fill.found,
            fill.filled,
            fill.left,
            fill.twice,
            fill.stats.refused,
            fill.stats.late_misses,
            fill.claims_gave_up,
            fill.stats.interface_passes,
            fill.stats.interface_made,
            fill.stats.deferred,
            fill.stats.interface_hits,
            fill.against_promises,
            fill.mismatches,
            fill.rewinds,
            fill.rewound,
            fill.panics
        )
    } else {
        "one job: fewer than two namespaces to check".to_string()
    };
    stitchwort_elab::timings::jobs(fill.workers.max(1), Some(note));
    if fill.ran {
        // The namespaces that already had entries; the check after the
        // fill answers for those too, and doesn't count them again.
        stitchwort_elab::timings::fill_from_cache(fill.found);
    }
    session.elab.add_shadow_counts(&fill.stats);
    // Only after a fill is there anything in it for the check to find;
    // otherwise it would encode entries for nothing.
    if let (true, Some(memory)) = (fill.ran, &memory) {
        session
            .elab
            .set_check_cache(std::rc::Rc::new(memory.clone()));
    }
}

/// A session for a live project's checks (`rename`, the trial commands),
/// without its check cache: navigation for the project's files only (the
/// library's files load from the entries `check` writes), and `include`
/// reading the project's folder.
fn new_live_session(dir: &Path) -> Session {
    let mut session = new_session(true);
    session.elab.navigate_project_only();
    session.include_from(std::rc::Rc::new(DiskFiles {
        root: dir.to_path_buf(),
    }));
    session
}

/// The fill ahead of a live project's checks (`rename`, the trial
/// commands): as `check --jobs` fills before its check, with as many
/// workers (`STITCHWORT_JOBS`, else `auto`), in sessions made as
/// [`new_live_session`] makes the project's. None with one job, or
/// without the project's check cache, where the workers would have
/// nowhere to leave what they check.
fn live_fill_ahead(cache: &CacheArgs, dir: &Path) -> Option<stitchwort_driver::live::FillAhead> {
    let jobs = jobs_asked(None);
    if jobs < 2 || cache.no_project_cache {
        return None;
    }
    let store_dir = cache_dir(cache, dir)?;
    let root = dir.to_path_buf();
    Some(stitchwort_driver::parallel::fill_ahead(
        stitchwort_driver::parallel::AheadJobs {
            count: jobs,
            stack: STACK,
            make_session: Box::new(move |_| new_live_session(&root)),
            make_store: Box::new(move || {
                std::rc::Rc::new(stitchwort_driver::check_cache::CheckCache::at(&store_dir))
            }),
            // The process ends soon after: freeing them would take longer.
            free_sessions: false,
        },
    ))
}

/// Whether `STITCHWORT_CARRY_OVER=1` turns carrying over on: only when
/// standard error is a terminal, where the label is seen. A variable
/// exported in a shell or a task would otherwise reach the verifier, the
/// tiers and the rolling check, which must stay exact, with nothing in
/// their commands to show it; scripts and agents pass `--carry-over`.
fn carry_over_from_environment() -> bool {
    use std::io::IsTerminal;
    std::env::var("STITCHWORT_CARRY_OVER").is_ok_and(|v| v == "1")
        && std::io::stderr().is_terminal()
}

/// `dev std-cache`: writes the library's check cache for this binary to `out`: the CLI's
/// entries and the language server's.
fn std_cache_command(out: &Path) -> ExitCode {
    match stitchwort_driver::check_cache::installed_library_bundle(STACK) {
        Ok((bundle, summary)) => match std::fs::write(out, bundle.encode()) {
            Ok(()) => {
                println!("{}: {summary}", out.display());
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("{}: {e}", out.display());
                ExitCode::FAILURE
            }
        },
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}

/// `dev warm-server-tests`.
fn warm_server_tests(tmp: &Path) -> ExitCode {
    fill_test_caches(tmp, 1, &[SERVER_TEST_CACHE])
}

/// `dev warm-tests`: the longest first, so that none is left to run alone.
fn warm_tests(tmp: &Path, jobs: usize, only_driver: bool) -> ExitCode {
    let caches = [
        SERVER_TEST_CACHE,
        TestCache::Shared("search-cache", LibraryReader::Search),
        TestCache::Driver(16, false),
        TestCache::Driver(16, true),
        TestCache::Driver(2, false),
    ];
    let caches: Vec<_> = (caches.into_iter())
        .filter(|cache| !only_driver || matches!(cache, TestCache::Driver(..)))
        .collect();
    fill_test_caches(tmp, jobs, &caches)
}

/// A cache of the library that tests share, one for each way that they read
/// it: an entry is keyed by the session's stack and by whether navigation and
/// expression types are recorded (docs/testing.md, "The test std cache").
#[derive(Clone, Copy)]
enum TestCache {
    /// A folder of cargo's folder for tests, as the reader needs it, at the
    /// command line's stack.
    Shared(&'static str, LibraryReader),
    /// The test std cache for sessions of so many MiB of stack, with what
    /// navigation needs or without: 16 for the examples' tests, 2 for a
    /// driver test on its own thread.
    Driver(usize, bool),
}

/// The language server's, whose entries `stitchwort goal` reads too.
const SERVER_TEST_CACHE: TestCache = TestCache::Shared("lsp-check-cache", LibraryReader::Editor);

impl TestCache {
    fn name(self) -> String {
        match self {
            TestCache::Shared(folder, _) => folder.to_string(),
            TestCache::Driver(mib, false) => format!("test-std-cache for {mib} MiB"),
            TestCache::Driver(mib, true) => {
                format!("test-std-cache for {mib} MiB, with navigation")
            }
        }
    }

    /// Whether this call filled it.
    fn fill(self, tmp: &Path) -> Result<bool, String> {
        use stitchwort_driver::driver::{fill_library_cache, fill_test_std_cache};
        match self {
            TestCache::Shared(folder, reader) => {
                fill_library_cache(&tmp.join(folder), STACK, reader)
            }
            TestCache::Driver(mib, navigation) => fill_test_std_cache(mib << 20, navigation),
        }
    }
}

/// Fills `caches`, `jobs` at a time and in this order, saying how long each
/// took.
fn fill_test_caches(tmp: &Path, jobs: usize, caches: &[TestCache]) -> ExitCode {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    let (next, broken) = (AtomicUsize::new(0), AtomicBool::new(false));
    std::thread::scope(|threads| {
        for _ in 0..jobs.max(1) {
            threads.spawn(|| {
                while let Some(cache) = caches.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let started = std::time::Instant::now();
                    let name = cache.name();
                    match cache.fill(tmp) {
                        Ok(true) => println!("{name}: filled in {} s", started.elapsed().as_secs()),
                        Ok(false) => {}
                        Err(e) => {
                            eprintln!("{name}: {e}");
                            broken.store(true, Ordering::Relaxed);
                        }
                    }
                }
            });
        }
    });
    if broken.into_inner() {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

/// Ends with a command's last session without freeing it: the process is
/// about to exit, which frees everything at once, and taking a checked
/// project's terms and values apart one by one took about 2% of a `check`
/// (docs/proposals/proof-check-speed.md). A command that goes on to another
/// file drops the session instead, or the memory of all its files adds up.
/// Nothing in a session needs dropping to be written out (the caches are
/// written as they go).
fn discard(session: Session) {
    std::mem::forget(session);
}

/// The cache directory to use, if any: `--cache-dir` as given, for
/// everything, or `.stitchwort/cache` in `base` with the library in the
/// user's cache folder (`stitchwort_driver::library_cache`), making
/// `.stitchwort/` (with a `.gitignore` that ignores it all) if there isn't one
/// yet.
fn cache_dir(cache: &CacheArgs, base: &Path) -> Option<PathBuf> {
    if cache.no_cache {
        return None;
    }
    if let Some(dir) = &cache.cache_dir {
        return Some(dir.clone());
    }
    stitchwort_driver::library_cache::use_user_folder();
    let stitchwort = base.join(".stitchwort");
    if !stitchwort.exists() && std::fs::create_dir_all(&stitchwort).is_ok() {
        let _ = std::fs::write(stitchwort.join(".gitignore"), "*\n");
    }
    Some(stitchwort.join("cache"))
}

/// Reads the library's name index and the core (SW-4814) from the cache
/// directory, and writes them there, unless `--no-cache`. Before the first
/// session starts: that makes the index, and loads the core. With
/// `recheck` (`check --recheck`), the core's entry goes through this
/// kernel's checking calls, as every entry the check loads does.
fn use_index_cache(cache: &CacheArgs, base: &Path) {
    use_index_and_core_cache(cache, base, false);
}

fn use_index_and_core_cache(cache: &CacheArgs, base: &Path, recheck: bool) {
    if let Some(dir) = cache_dir(cache, base) {
        stitchwort_driver::check_cache::use_std_index_cache(&dir);
        stitchwort_driver::check_cache::use_core_cache(&dir, recheck);
    }
}

/// Loads library files and project namespaces through the check cache,
/// unless `--no-cache`.
fn use_cache(session: &mut Session, cache: &CacheArgs, base: &Path) {
    if let Some(dir) = cache_dir(cache, base) {
        if cache.no_project_cache {
            session.use_library_check_cache(&dir);
        } else {
            session.use_check_cache(&dir);
        }
    }
}

/// [`use_cache`] for a session that will load the whole library: from the
/// first file with no entry on, other threads check the rest with it, until
/// what this returns is dropped. `session` is one of [`new_session`]`(false)`.
fn use_cache_for_library(
    session: &mut Session,
    cache: &CacheArgs,
    base: &Path,
) -> Option<stitchwort_driver::library_fill::LibraryFill> {
    use stitchwort_driver::check_cache::{CheckCache, LibraryOnly};
    use stitchwort_elab::cache::Store;
    let dir = cache_dir(cache, base)?;
    let library_only = cache.no_project_cache;
    Some(stitchwort_driver::library_fill::LibraryFill::new(
        session,
        stitchwort_driver::library_fill::Help {
            workers: jobs_asked(None),
            stack: STACK,
            make_session: std::sync::Arc::new(|| new_session(false)),
            make_store: std::sync::Arc::new(move || -> std::rc::Rc<dyn Store> {
                let store = CheckCache::at(&dir);
                if library_only {
                    std::rc::Rc::new(LibraryOnly(store))
                } else {
                    std::rc::Rc::new(store)
                }
            }),
        },
    ))
}

/// The test results' cache.
fn test_cache(cache: &CacheArgs, base: &Path) -> Cache {
    cache_dir(cache, base).map_or_else(Cache::disabled, Cache::at)
}

/// Reports what `--verify-cache` found (on standard error with `json`);
/// whether there was no disagreement.
fn verified(cache: &Cache, json: bool) -> bool {
    let Some(v) = cache.verification() else {
        return true;
    };
    for d in &v.disagreements {
        let show = |o: Outcome| match o {
            Outcome::Passed => "passed",
            Outcome::Failed => "failed",
            Outcome::OutOfResources(_) => "unfinished",
        };
        eprintln!(
            "error: cache disagrees with a fresh run: {}.{} (hash {}): cached {}, fresh {}",
            d.namespace,
            d.name,
            d.hash.hex(),
            show(d.cached),
            show(d.fresh)
        );
    }
    // With `--json` standard output holds the one JSON object, nothing else.
    let summary = format!(
        "verified the cache: {} compared, {} had no cached result, {} disagree",
        v.compared,
        v.missing,
        v.disagreements.len()
    );
    if json {
        eprintln!("{summary}");
    } else {
        println!("{summary}");
    }
    // A cache that knows nothing about this build (a fresh binary's first
    // run) verifies nothing, and saying so is not a pass.
    if v.compared == 0 && v.missing > 0 {
        let tests = if v.missing == 1 { "test" } else { "tests" };
        eprintln!(
            "error: the cache was empty for this binary: {} {tests} had no cached result, so \
             there was nothing to compare; run `stitchwort test` first (or `task \
             test:verify-cache`, which fills the cache)",
            v.missing
        );
        return false;
    }
    v.disagreements.is_empty()
}

/// What `test` runs and how it prints: `--only` and `--json`.
struct TestOutput<'a> {
    only: Option<&'a str>,
    json: bool,
    /// More files are tested after this one, so its session is freed.
    more_follow: bool,
}

impl TestOutput<'_> {
    /// Prints the results, as text or as JSON, and a warning for each part of
    /// what was to be tested that has no tests: a run that tested nothing of
    /// what it was asked for fails. `parts` are what was asked for, as the
    /// warning names it (`in 'List.sw'`), each with whether a result is of it.
    fn print(
        &self,
        session: &Session,
        results: &[TestResult],
        grouped: bool,
        parts: &[(String, bool)],
        errors: usize,
    ) -> ExitCode {
        let untested: Vec<String> = match self.only {
            Some(name) if results.is_empty() => vec![format!("no test is called '{name}'")],
            Some(_) => Vec::new(),
            None => (parts.iter().filter(|(_, tested)| !tested))
                .map(|(part, _)| format!("no tests {part}"))
                .collect(),
        };
        let code = if self.json {
            print_tests_json(session, results, !untested.is_empty(), errors)
        } else {
            print_tests(results, grouped)
        };
        for what in &untested {
            eprintln!("warning: {what}");
        }
        if untested.is_empty() {
            code
        } else {
            ExitCode::FAILURE
        }
    }
}

#[inline(never)]
fn test(
    targets: &[String],
    cache: &CacheArgs,
    project: Option<&Path>,
    reference: bool,
    native: Option<bool>,
    verify_cache: bool,
    output: &TestOutput,
) -> ExitCode {
    let target = targets.first().map(String::as_str);
    let more = targets.get(1..).unwrap_or_default();
    #[cfg(not(feature = "native"))]
    if native.is_some() {
        eprintln!("error: {NO_NATIVE_FEATURE}");
        return ExitCode::FAILURE;
    }
    let test_cache = |cache: &CacheArgs, base: &Path| {
        let cache = test_cache(cache, base);
        if verify_cache {
            cache.verifying()
        } else {
            cache
        }
    };
    // Whatever checks runs, also when a declaration has errors: a test that
    // uses one fails, saying so (D3523).
    let run_tests =
        |session: &Session, cache: &Cache, file: Option<&str>, native_code: Option<PathBuf>| {
            #[cfg(not(feature = "native"))]
            let _ = &native_code;
            if !output.json {
                warn_natives_off(session);
            }
            let in_file = |span: stitchwort_syntax::Span| {
                file.is_none_or(|name| session.sources.get(span.file).name.as_str() == name)
            };
            let keep = |test: &stitchwort_elab::TestDecl| {
                output.only.is_none_or(|n| n == test.name) && in_file(test.span)
            };
            let results = if reference {
                session.run_tests_where(cache, keep)
            } else {
                #[cfg(feature = "native")]
                let results = match native {
                    Some(verbose) => {
                        let native = NativeTestCompiler {
                            verbose,
                            cache: native_code,
                        };
                        session.run_tests_native_where(cache, keep, &native)
                    }
                    None => session.run_tests_fast_where(cache, keep),
                };
                #[cfg(not(feature = "native"))]
                let results = session.run_tests_fast_where(cache, keep);
                results
            };
            session.with_broken_tests_where(results, |test| {
                output.only.is_none_or(|n| n == test.name) && in_file(test.span)
            })
        };
    // A file target that is a source file of a project is tested in the
    // project (SW-3390); a file on its own stays file mode. Several files
    // are tested one after another, each in a session of its own, as
    // `check` does; the command fails if any of them fails.
    let files = targets.iter().filter(|t| is_file_target(t)).count();
    if files > 0 && files < targets.len() {
        eprintln!("error: give either files or names in the project, not both");
        return ExitCode::FAILURE;
    }
    if files > 1 {
        if output.json
            && let Ok(mut merged) = MERGED_TESTS.lock()
        {
            *merged = Some((true, 0, Vec::new()));
        }
        let mut ok = true;
        for (i, target) in targets.iter().enumerate() {
            let code = test(
                std::slice::from_ref(target),
                cache,
                project,
                reference,
                native,
                verify_cache,
                &TestOutput {
                    more_follow: i + 1 < targets.len(),
                    ..*output
                },
            );
            ok &= code == ExitCode::SUCCESS;
        }
        let merged = MERGED_TESTS.lock().ok().and_then(|mut m| m.take());
        if let Some((all_ok, errors, tests)) = merged {
            ok &= all_ok;
            let mut object = serde_json::json!({"ok": ok, "errors": errors, "tests": tests});
            // A file that couldn't be read produced no tests, only an error line.
            let lines = ERROR_LINES.lock().map(|e| e.clone()).unwrap_or_default();
            if !ok && !lines.is_empty() {
                object["error"] = cli_error(&lines.join("\n"))["error"].take();
            }
            println!("{object}");
        }
        return if ok {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        };
    }
    let mut project_file = None;
    if let Some(file) = target.filter(|t| is_file_target(t)) {
        match project_of_file(Path::new(file), project) {
            Ok(Some((dir, relative, namespace))) => {
                project_file = Some((
                    Project {
                        name: project_name(&dir),
                        files: DiskFiles { root: dir.clone() },
                        dir,
                    },
                    relative,
                    namespace,
                ));
            }
            Ok(None) => {
                if let Some(why) = unreadable_project(Path::new(file)) {
                    eprintln!("warning: `{file}` is tested on its own, without its project: {why}");
                }
            }
            Err(message) => {
                eprintln!("error: {message}");
                return ExitCode::FAILURE;
            }
        }
    }
    match target {
        Some(file) if project_file.is_none() && is_file_target(file) => {
            use_index_cache(cache, Path::new("."));
            let mut session = new_session(false);
            use_cache(&mut session, cache, Path::new("."));
            let mut reported = Vec::new();
            let loaded =
                load_file_into(&mut session, Path::new(file), Some("tested"), &mut reported);
            if !loaded && !something_checked(&session) {
                return ExitCode::FAILURE;
            }
            let native_code = native_code_path(cache, Path::new("."));
            let cache = test_cache(cache, Path::new("."));
            let results = run_tests(&session, &cache, None, native_code);
            let errors = session.errors().has.len().max(usize::from(!loaded));
            let parts = [(format!("in '{file}'"), !results.is_empty())];
            let code = output.print(&session, &results, false, &parts, errors);
            let code = if verified(&cache, output.json) {
                code
            } else {
                ExitCode::FAILURE
            };
            // The tests of unfinished declarations aren't checked, so they
            // didn't run.
            let goals = goals_open(&reported);
            report_goals(&session, &reported);
            if output.more_follow {
                drop(session);
            } else {
                discard(session);
            }
            if goals > 0 || !loaded {
                ExitCode::FAILURE
            } else {
                code
            }
        }
        _ => {
            let (project, target, names, file) = match project_file {
                Some((project, relative, namespace)) => {
                    let target = match namespace {
                        Some(namespace) => Target::Namespaces(vec![namespace]),
                        None => Target::Everything,
                    };
                    let display = format!("{}/{}", project.name, relative);
                    (project, target, Vec::new(), Some(display))
                }
                None => {
                    let Some(project) = locate_project(project, "test", "test hello.sw") else {
                        return ExitCode::FAILURE;
                    };
                    let names: Vec<String> = target
                        .into_iter()
                        .map(str::to_string)
                        .chain(more.iter().cloned())
                        .collect();
                    let target = if names.is_empty() {
                        Target::Everything
                    } else {
                        Target::Subtrees(names.clone())
                    };
                    (project, target, names, None)
                }
            };
            let Some(config) = read_project_config(&project) else {
                return ExitCode::FAILURE;
            };
            use_index_cache(cache, &project.dir);
            let mut session = new_session(false);
            use_cache(&mut session, cache, &project.dir);
            let mut reported = Vec::new();
            let loaded = load_project_counting(
                &mut session,
                &project,
                &project.files,
                &target,
                Load::Everything,
                Some(&config),
                file.as_deref(),
                &mut reported,
            )
            .is_some();
            if !loaded && !something_checked(&session) {
                return ExitCode::FAILURE;
            }
            let native_code = native_code_path(cache, &project.dir);
            let cache = test_cache(cache, &project.dir);
            let results = run_tests(&session, &cache, file.as_deref(), native_code);
            let errors = session.errors().has.len().max(usize::from(!loaded));
            let parts: Vec<(String, bool)> = if names.is_empty() {
                let all = match targets.first() {
                    Some(file) => format!("in '{file}'"),
                    None => format!("in the project '{}'", project.name),
                };
                vec![(all, !results.is_empty())]
            } else {
                let tested = |name: &str| results.iter().any(|r| is_under(&r.namespace, name));
                (names.iter())
                    .map(|name| (format!("matched '{name}'"), tested(name)))
                    .collect()
            };
            let code = output.print(&session, &results, true, &parts, errors);
            let code = if verified(&cache, output.json) {
                code
            } else {
                ExitCode::FAILURE
            };
            let goals = goals_open(&reported);
            report_goals(&session, &reported);
            if output.more_follow {
                drop(session);
            } else {
                discard(session);
            }
            if goals > 0 || !loaded {
                ExitCode::FAILURE
            } else {
                code
            }
        }
    }
}

/// What runs `test --std`'s tests: the reference evaluator unless a flag
/// names another, since the library's tests are also what the other runners
/// are compared against.
#[derive(Clone, Copy)]
enum StdTestRunner {
    Reference,
    /// `--machine`: a test the machine can't lower or finish runs on the
    /// reference evaluator, as a program's does.
    Machine,
    /// `--native`: a test native code can't run goes to the machine.
    Native {
        /// `--verbose`: say what ran natively.
        #[cfg_attr(not(feature = "native"), allow(dead_code))]
        verbose: bool,
    },
}

/// `test --std`: the tests declared in the library files `target` names,
/// not those of the files they need. The library is checked in full
/// without the check cache (it skips a file's tests), which the tests of
/// library files need. No result is cached, on any runner.
#[inline(never)]
fn test_std(targets: &[String], runner: StdTestRunner, output: &TestOutput) -> ExitCode {
    #[cfg(not(feature = "native"))]
    if matches!(runner, StdTestRunner::Native { .. }) {
        eprintln!("error: {NO_NATIVE_FEATURE}");
        return ExitCode::FAILURE;
    }
    let mut session = new_session(false);
    session.elab.options.library_tests = true;
    let files = match session.elab.check_library_targets(targets) {
        Ok(files) => files,
        Err(diagnostics) => {
            report(&session.sources, &diagnostics);
            discard(session);
            return ExitCode::FAILURE;
        }
    };
    if !output.json {
        warn_natives_off(&session);
    }
    let named: BTreeSet<String> = files.iter().map(|f| format!("std/{f}")).collect();
    let keep = |test: &stitchwort_elab::TestDecl| {
        output.only.is_none_or(|n| n == test.name)
            && named.contains(session.sources.get(test.span.file).name.as_str())
    };
    let cache = Cache::disabled();
    let results = match runner {
        StdTestRunner::Reference => session.run_library_tests_where(&cache, keep),
        StdTestRunner::Machine => session.run_library_tests_fast_where(&cache, keep),
        #[cfg(feature = "native")]
        StdTestRunner::Native { verbose } => {
            let native = NativeTestCompiler {
                verbose,
                cache: None,
            };
            session.run_library_tests_native_where(&cache, keep, &native)
        }
        #[cfg(not(feature = "native"))]
        StdTestRunner::Native { .. } => unreachable!("refused above"),
    };
    let parts: Vec<(String, bool)> = (targets.iter())
        .map(|target| {
            let files = session.elab.library_paths_named(target);
            let tested = results.iter().any(|r| {
                (session.test_location(&r.namespace, &r.name))
                    .is_some_and(|at| files.iter().any(|f| at.file == format!("std/{f}")))
            });
            (format!("in '{target}'"), tested)
        })
        .collect();
    let code = output.print(&session, &results, true, &parts, 0);
    discard(session);
    code
}

/// Whether a load that failed still checked some tests, which then run
/// (D3523): the errors are reported, and the run still fails.
fn something_checked(session: &Session) -> bool {
    !session.elab.tests().is_empty() || !session.elab.broken_tests().is_empty()
}

/// `test --native`'s compiler (`stitchwort_driver::test_run::NativeTests`):
/// the tests' program compiled as `run --native` compiles `main`'s, with
/// each test a way in.
#[cfg(feature = "native")]
struct NativeTestCompiler {
    verbose: bool,
    /// Where the tests' native code is kept between runs (`native_code_path`).
    cache: Option<PathBuf>,
}

#[cfg(feature = "native")]
impl stitchwort_driver::test_run::NativeTests for NativeTestCompiler {
    fn compile(
        &self,
        program: &stitchwort_rt::Program,
        roots: &[u32],
        limits: stitchwort_rt::Limits,
    ) -> Result<stitchwort_driver::test_run::NativeTestCode, Vec<String>> {
        let image = stitchwort_rt::code::compile(program);
        let mut cache = open_native_cache(self.cache.as_deref());
        let islands = stitchwort_native::n1::compile_cached(
            program,
            image,
            roots,
            stitchwort_native::n1::Options::default(),
            cache.as_mut(),
        );
        save_native_cache(cache.as_ref());
        let islands = islands?;
        let limits = limits.for_native(islands.max_frame);
        let stack = stitchwort_native::n1::stack_for(
            limits.frames as u64,
            islands.max_frame,
            &islands.widest,
        )?;
        // The thread's stack is the cap (`main`), so whatever this sizes fits.
        debug_assert!(stack <= stitchwort_host::NATIVE_STACK);
        let from_cache = if islands.functions == stitchwort_native::n1::Functions::default() {
            String::new()
        } else {
            format!(
                "; {} functions compiled, {} from the cache",
                islands.functions.compiled, islands.functions.cached
            )
        };
        let summary = format!(
            "native: compiled {} test(s), {} bodies (frames of at most {} bytes, in {:.1} ms{from_cache})",
            roots.len(),
            islands.bodies,
            islands.max_frame,
            islands.compile_time.as_secs_f64() * 1000.0
        );
        Ok(stitchwort_driver::test_run::NativeTestCode {
            code: Box::new(islands),
            stack,
            limits,
            summary,
        })
    }

    fn note(&self, line: &str) {
        if self.verbose {
            eprintln!("{line}");
        }
    }
}

/// Prints the results as `test --json` describes: one JSON object, with
/// where each test is declared and, for a failure, the message an editor
/// shows and the sides it compares.
fn print_tests_json(
    session: &Session,
    results: &[TestResult],
    untested: bool,
    errors: usize,
) -> ExitCode {
    let tests: Vec<serde_json::Value> = results
        .iter()
        .map(|r| {
            let (outcome, message) = match r.outcome {
                Outcome::Passed => ("passed", None),
                Outcome::Failed => {
                    let message = match (
                        r.unfinished.as_ref().or(r.stopped.as_ref()),
                        r.detail.as_ref(),
                    ) {
                        (Some(why), _) => (*why).clone(),
                        (None, Some(d)) => match d.comparison.as_ref() {
                            Some(c) => format!("`{}` is False", c.op),
                            None => "evaluated to False".to_string(),
                        },
                        (None, None) => "evaluated to False".to_string(),
                    };
                    ("failed", Some(message))
                }
                Outcome::OutOfResources(e) => ("unfinished", Some(format!("no result: {e}"))),
            };
            let at = session.test_location(&r.namespace, &r.name);
            let mut test = serde_json::json!({
                "namespace": r.namespace,
                "name": r.name,
                "outcome": outcome,
                "cached": r.cached,
                "file": at.as_ref().map(|a| a.file.clone()),
                "line": at.as_ref().map(|a| a.line),
                "column": at.as_ref().map(|a| a.column),
                "message": message,
                "assuming": r.assuming,
            });
            if let Some(detail) = &r.detail {
                let part = detail.part.as_ref().map(|p| {
                    serde_json::json!({
                        "text": p.text, "file": p.file, "line": p.line, "column": p.column,
                    })
                });
                let comparison = detail.comparison.as_ref().map(|c| {
                    serde_json::json!({
                        "op": c.op,
                        "left": c.left_lines.as_ref().unwrap_or(&c.left),
                        "right": c.right_lines.as_ref().unwrap_or(&c.right),
                        "difference": c.difference,
                    })
                });
                test["failure"] = serde_json::json!({
                    "part": part, "comparison": comparison, "notes": detail.notes,
                });
            }
            test
        })
        .collect();
    let ok = results.iter().all(|r| r.outcome == Outcome::Passed) && !untested && errors == 0;
    if let Ok(mut merged) = MERGED_TESTS.lock()
        && let Some((all_ok, all_errors, all_tests)) = merged.as_mut()
    {
        *all_ok &= ok;
        *all_errors += errors;
        all_tests.extend(tests);
        return exit(ok);
    }
    println!(
        "{}",
        serde_json::json!({"ok": ok, "errors": errors, "tests": tests})
    );
    exit(ok)
}

/// The results of the files of a `test --json` over several, so that the run
/// still prints one object: `ok`, `errors` and the tests so far.
static MERGED_TESTS: std::sync::Mutex<Option<(bool, usize, Vec<serde_json::Value>)>> =
    std::sync::Mutex::new(None);

/// `  (assuming `a`, `b`)`, the gaps a passing test relies on (SW-2939,
/// D3525): open goals by name, a declaration with an error as "`x`, which
/// has an error (place)"; the first three, then "and N more". Empty for
/// none.
fn assuming_note(gaps: &[stitchwort_driver::reliance::GoalPlace]) -> String {
    if gaps.is_empty() {
        return String::new();
    }
    let mut parts: Vec<String> = (gaps.iter().take(3))
        .map(|g| match g.is_error() {
            true => g.describe(false),
            false => format!("`{}`", g.short()),
        })
        .collect();
    if gaps.len() > 3 {
        parts.push(format!("and {} more", gaps.len() - 3));
    }
    format!("  (assuming {})", parts.join(", "))
}

/// Prints the results, with each namespace's name above its tests if
/// `grouped`.
fn print_tests(results: &[TestResult], grouped: bool) -> ExitCode {
    let width = results.iter().map(|r| r.name.len()).max().unwrap_or(0);
    let mut namespace: Option<&str> = None;
    for result in results {
        if grouped && namespace != Some(result.namespace.as_str()) {
            namespace = Some(result.namespace.as_str());
            println!("{}", result.namespace);
        }
        let (mark, how, why) = match result.outcome {
            Outcome::Passed => (
                "✓",
                if result.cached { "cached" } else { "ran" },
                assuming_note(&result.assuming),
            ),
            Outcome::Failed => (
                "✗",
                // A test with `unfinished` never ran: its code reaches an
                // open goal, or uses a declaration with an error.
                if result.unfinished.is_some() {
                    "not run"
                } else if result.cached {
                    "cached"
                } else {
                    "ran"
                },
                match (
                    result.unfinished.as_ref().or(result.stopped.as_ref()),
                    result.detail.as_ref(),
                ) {
                    (Some(why), _) => format!("  ({why})"),
                    (None, Some(d)) => {
                        let shown = match d.comparison.as_ref() {
                            Some(c) => format!("  (`{}` is False)", c.op),
                            None => "  (evaluated to False)".to_string(),
                        };
                        shown + &assuming_note(&result.assuming)
                    }
                    (None, None) => {
                        "  (evaluated to False)".to_string() + &assuming_note(&result.assuming)
                    }
                },
            ),
            Outcome::OutOfResources(e) => (
                "!",
                if result.cached { "cached" } else { "ran" },
                format!("  (no result: {e})") + &assuming_note(&result.assuming),
            ),
        };
        println!("  {mark} {:width$}  {how}{why}", result.name);
        if let Some(detail) = &result.detail {
            if let Some(c) = &detail.comparison {
                // A text of several lines is shown as its lines, under the label.
                let side = |label: &str, shown: &str, lines: &Option<String>| match lines {
                    Some(lines) => println!("      {label} {}", lines.replace('\n', "\n        ")),
                    None => println!("      {label} {shown}"),
                };
                side("left: ", &c.left, &c.left_lines);
                side("right:", &c.right, &c.right_lines);
                if let Some(difference) = &c.difference {
                    println!("      {}", difference.replace('\n', "\n      "));
                }
            }
            if let Some(p) = &detail.part {
                println!("      in: {}  ({}:{}:{})", p.text, p.file, p.line, p.column);
            }
            for note in &detail.notes {
                println!("      note: {note}");
            }
        }
    }
    let count = |f: fn(&Outcome) -> bool| results.iter().filter(|r| f(&r.outcome)).count();
    let passed = count(|o| *o == Outcome::Passed);
    let failed = count(|o| *o == Outcome::Failed);
    let unfinished = count(|o| matches!(o, Outcome::OutOfResources(_)));
    let cached = results.iter().filter(|r| r.cached).count();
    let unfinished_note = if unfinished > 0 {
        format!(", {unfinished} ran out of resources")
    } else {
        String::new()
    };
    println!(
        "{} test(s): {passed} passed, {failed} failed{unfinished_note} \
         ({cached} from the cache)",
        results.len(),
    );
    if let Some(note) = slow_tests_note(results) {
        println!("{note}");
    }
    exit(passed == results.len())
}

/// The evaluation steps, about a second's, from which a test that relies on a
/// gap is said to have run slowly.
const SLOW_STEPS: u64 = 10_000_000;

/// Why tests that took long did, if they ran on the reference evaluator for a
/// gap they rely on (`Session::run_relying`): nothing else about them says so,
/// and they take many times as long as they will once it is mended.
fn slow_tests_note(results: &[TestResult]) -> Option<String> {
    let slow: Vec<&TestResult> = (results.iter())
        .filter(|r| r.relying_steps >= SLOW_STEPS && !r.assuming.is_empty())
        .collect();
    let first = slow.first()?;
    let (which, rely, run) = match slow.len() {
        1 => (format!("\"{}\"", first.name), "it relies", "it runs"),
        n => (
            format!("\"{}\" and {} more", first.name, n - 1),
            "they rely",
            "they run",
        ),
    };
    let mut gaps = Vec::new();
    for gap in slow.iter().flat_map(|r| &r.assuming) {
        if !gaps.contains(gap) {
            gaps.push(gap.clone());
        }
    }
    Some(format!(
        "note: {which} ran on the slow evaluator, which notices when a run computes with a proof \
         that may be false: {rely} on {}. Once that is mended, {run} as fast code",
        stitchwort_driver::reliance::describe_goals(&gaps, true),
    ))
}

/// Loads `target` (a file, or the full name of a function in the project)
/// and finds its `main`: where `run` and the dev commands start.
fn load_main(
    target: &str,
    project: Option<&Path>,
    cache: &CacheArgs,
) -> Result<(Session, Main, usize), ExitCode> {
    let goals;
    let (session, main) = if is_file_target(target) {
        use_index_cache(cache, Path::new("."));
        let mut session = new_session(false);
        use_cache(&mut session, cache, Path::new("."));
        let mut reported = Vec::new();
        if !load_file_into(&mut session, Path::new(target), Some("run"), &mut reported) {
            return Err(ExitCode::FAILURE);
        }
        // What's finished can run; `main` can't if it isn't (`Session::main`).
        goals = goals_open(&reported);
        report_goals(&session, &reported);
        let main = session.main();
        (session, main)
    } else {
        let Some(project) = locate_project(project, "run", "run hello.sw") else {
            return Err(ExitCode::FAILURE);
        };
        use_index_cache(cache, &project.dir);
        let mut session = new_session(false);
        use_cache(&mut session, cache, &project.dir);
        session.include_from(std::rc::Rc::new(DiskFiles {
            root: project.dir.clone(),
        }));
        let sources = match project_sources(&project.files, &project.name, &mut session.sources) {
            Ok(sources) => sources,
            Err(diagnostics) => {
                report(&session.sources, &diagnostics);
                return Err(ExitCode::FAILURE);
            }
        };
        let analysis = session.analyse_cached(&project.name, sources);
        if !analysis.diagnostics.is_empty() {
            report(&session.sources, &analysis.diagnostics);
            return Err(ExitCode::FAILURE);
        }
        let Some(config) = read_project_config(&project) else {
            return Err(ExitCode::FAILURE);
        };
        let configured = config.open_goals;
        let Some(namespace) = namespace_of(&analysis, target).map(str::to_string) else {
            let d = run_unknown_namespace(&project.name, target, &analysis);
            report(&session.sources, &[d]);
            return Err(ExitCode::FAILURE);
        };
        match session.load_analysis(
            &project.name,
            analysis,
            &Target::Namespaces(vec![namespace]),
        ) {
            Ok(_) => {
                let mut reported = std::mem::take(&mut session.warnings);
                soften_goals(&mut reported, open_goals_mode(configured));
                report(&session.sources, &reported);
                goals = goals_open(&reported);
                report_goals(&session, &reported);
            }
            Err(diagnostics) => {
                report(&session.sources, &diagnostics);
                return Err(ExitCode::FAILURE);
            }
        }
        let main = session.main_named(target, &project.name);
        (session, main)
    };
    let main = match main {
        Ok(main) => main,
        Err(diagnostic) => {
            report(&session.sources, &[diagnostic]);
            return Err(ExitCode::FAILURE);
        }
    };
    Ok((session, main, goals))
}

/// The options of `run` that pick a runner.
#[derive(Clone, Copy)]
struct RunnerFlags {
    reference: bool,
    machine: bool,
    native: bool,
    verbose: bool,
}

/// `run`: a file's `main`, or a function of the project by its full name.
#[allow(clippy::too_many_arguments)] // one per `run` option
#[inline(never)]
fn run_target(
    target: &str,
    js: bool,
    flags: RunnerFlags,
    profile: Option<usize>,
    alloc_trace: Option<&Path>,
    project: Option<&Path>,
    cache: &CacheArgs,
) -> ExitCode {
    #[cfg(not(feature = "alloc-trace"))]
    if alloc_trace.is_some() {
        eprintln!(
            "error: this build has no allocation trace (build with `--features alloc-trace`)"
        );
        return ExitCode::FAILURE;
    }
    let RunnerFlags {
        reference,
        machine,
        native,
        verbose,
    } = flags;
    #[cfg(not(feature = "native"))]
    if native {
        eprintln!("error: {NO_NATIVE_FEATURE}");
        return ExitCode::FAILURE;
    }
    // The machine-only option says so rather than leave native code
    // unexplained.
    if !native && !machine && !reference && !js && alloc_trace.is_some() {
        eprintln!("note: --alloc-trace runs on the machine; add --native to trace native code");
    }
    // `--profile` profiles native code unless `--machine` is given.
    let native_profile = profile.filter(|_| !machine);
    let runner = if native {
        Runner::Native {
            verbose,
            trace: alloc_trace.is_some(),
        }
    } else if reference {
        Runner::Reference
    } else if let Some(top) = profile {
        Runner::Profile { top }
    } else if machine || alloc_trace.is_some() {
        Runner::Machine
    } else {
        Runner::NativeIfPossible {
            verbose,
            trace: false,
        }
    };
    let (mut session, main, goals) = match load_main(target, project, cache) {
        Ok(loaded) => loaded,
        Err(code) => return code,
    };
    // Open goals are still goals (not warnings) only under `--strict` or
    // `open-goals: error`, which refuse to run what has them.
    if goals > 0 {
        eprintln!(
            "error: nothing was run: {goals} goal{} open, and `--strict` or `check: \
             open-goals: error` wants everything run checked; fill in every `?`",
            if goals == 1 { "" } else { "s" }
        );
        return ExitCode::FAILURE;
    }
    let native_cache = native_code_cache(target, project, cache);
    if let Some(line) = session.running_with_goals(&main) {
        eprintln!("warning: {line}");
    }
    warn_natives_off(&session);
    if let Some(top) = native_profile {
        let program = match session.lower_fast(&main) {
            Ok(program) => program,
            Err(err) => {
                report(&session.sources, &[err.diagnostic(&main)]);
                return ExitCode::from(2);
            }
        };
        let limits = stitchwort_rt::Limits::from_core(session.elab.options.limits);
        match profile_native::run(&program, &limits, native_cache.as_deref(), top) {
            profile_native::Outcome::Ran(code) => return code,
            profile_native::Outcome::Cannot(why) if native => {
                report_native_refusal(&why);
                return ExitCode::FAILURE;
            }
            // `runner` is already the machine's profile.
            profile_native::Outcome::Cannot(why) => {
                warn_machine_fallback("profiling on the machine, not native code", &why, verbose);
            }
        }
    }
    if js {
        run_main_js(&mut session, main)
    } else {
        #[cfg(feature = "alloc-trace")]
        if let Some(path) = alloc_trace {
            // Native code's layout probe makes values: kept out of the trace.
            if native {
                let _ = stitchwort_rt::native_abi::probe_layout();
            }
            stitchwort_rt::alloc_trace::start();
            let code = run_main(&mut session, &main, runner, native_cache.as_deref());
            let trace = stitchwort_rt::alloc_trace::finish();
            if let Err(err) = std::fs::write(path, trace.render()) {
                eprintln!("error: can't write {}: {err}", path.display());
                return ExitCode::FAILURE;
            }
            return code;
        }
        let _ = alloc_trace;
        run_main(&mut session, &main, runner, native_cache.as_deref())
    }
}

/// `dev opcode-census`: lowers and compiles `target`'s `main` as `run` does
/// and reports which instructions its reachable code uses and whether that
/// code fits the N1 subset of native compilation.
fn opcode_census(
    target: &str,
    functions: bool,
    project: Option<&Path>,
    cache: &CacheArgs,
) -> ExitCode {
    let (session, main, _) = match load_main(target, project, cache) {
        Ok(loaded) => loaded,
        Err(code) => return code,
    };
    let program = match session.lower_fast(&main) {
        Ok(program) => program,
        Err(err) => {
            eprintln!("error: can't lower `{target}`: {err:?}");
            return ExitCode::FAILURE;
        }
    };
    let image = stitchwort_rt::code::compile(&program);
    let census = stitchwort_rt::census::census_image(&program, &image);
    print!("{}", render_census(target, &census, functions));
    let fitting = stitchwort_rt::census::fitting_islands(&image, &census);
    println!(
        "bodies whose own island fits: {} of {} reachable",
        fitting.len(),
        census.bodies.len()
    );
    let is_std = |name: &str| name.starts_with("Std.");
    println!(
        "  of which the standard library's: {} of {} reachable",
        fitting.iter().filter(|(name, _)| is_std(name)).count(),
        census.bodies.iter().filter(|b| is_std(&b.name)).count()
    );
    for (name, size) in fitting.iter().take(5) {
        println!("  {name}: island of {size}");
    }
    println!("adding to N1, greedily (family: bodies whose island fits, then; entry fits):");
    for (family, n, entry_fits) in stitchwort_rt::census::greedy_additions(&image, &census) {
        println!(
            "  +{family}: {n}{}",
            if entry_fits { " entry-fits" } else { "" }
        );
    }
    let callees = stitchwort_rt::census::callee_censuses(&program, &image);
    let fitting = callees.iter().filter(|c| c.fits_n1()).count();
    let verdict = if fitting == callees.len() {
        "FITS"
    } else {
        "BLOCKED"
    };
    println!(
        "callee islands: {verdict} {target} fit={fitting} of={}",
        callees.len()
    );
    for callee in &callees {
        let name = &callee.bodies[0].name;
        let status = if callee.fits_n1() { "fits" } else { "BLOCKED" };
        let blockers: Vec<String> = callee
            .blockers()
            .into_iter()
            .map(|(key, (n, bodies))| format!("{key}={n}/{bodies}"))
            .collect();
        println!(
            "  [{status}] {name}: reachable={} {}",
            callee.bodies.len(),
            blockers.join(" ")
        );
    }
    ExitCode::SUCCESS
}

/// The census as text. The first line is machine-readable:
/// `island: FITS|BLOCKED`, then the counts.
fn render_census(target: &str, census: &stitchwort_rt::census::Census, functions: bool) -> String {
    use std::fmt::Write as _;
    let mut out = String::new();
    let blockers = census.blockers();
    let verdict = if census.fits_n1() { "FITS" } else { "BLOCKED" };
    let blocked_bodies = census
        .bodies
        .iter()
        .filter(|b| !b.blockers.is_empty())
        .count();
    let _ = writeln!(
        out,
        "island: {verdict} {target} reachable_bodies={} blocked_bodies={blocked_bodies} image_bodies={}",
        census.bodies.len(),
        census.image_bodies
    );
    if let Some(only) = census.sole_blocker() {
        let _ = writeln!(
            out,
            "sole blocker (adding it alone makes the island fit): {only}"
        );
    }
    let mut ranked: Vec<_> = blockers.iter().collect();
    ranked.sort_by_key(|(key, (n, bodies))| {
        (
            std::cmp::Reverse(*bodies),
            std::cmp::Reverse(*n),
            (*key).clone(),
        )
    });
    if !ranked.is_empty() {
        let _ = writeln!(out, "blockers (instruction: occurrences, bodies):");
        for (key, (n, bodies)) in ranked {
            let _ = writeln!(out, "  {key}: {n}, {bodies}");
        }
    }
    let mut families: Vec<_> = census.family_blockers().into_iter().collect();
    families.sort_by_key(|(key, (n, bodies))| {
        (
            std::cmp::Reverse(*bodies),
            std::cmp::Reverse(*n),
            key.clone(),
        )
    });
    if !families.is_empty() {
        let _ = writeln!(out, "blocker families (family: occurrences, bodies):");
        for (key, (n, bodies)) in families {
            let _ = writeln!(out, "  {key}: {n}, {bodies}");
        }
    }
    let _ = writeln!(out, "instructions reached (kind: occurrences, bodies):");
    let mut totals: Vec<_> = census.instr_totals().into_iter().collect();
    totals.sort_by_key(|(name, (n, _))| (std::cmp::Reverse(*n), *name));
    for (name, (n, bodies)) in totals {
        let _ = writeln!(out, "  {name}: {n}, {bodies}");
    }
    if functions {
        let _ = writeln!(out, "bodies:");
        for body in &census.bodies {
            let status = if body.blockers.is_empty() {
                "ok"
            } else {
                "BLOCKED"
            };
            let used: Vec<String> = body
                .instrs
                .iter()
                .map(|(k, n)| format!("{k}={n}"))
                .collect();
            let _ = writeln!(out, "  [{status}] {}: {}", body.name, used.join(" "));
            for (key, n) in &body.blockers {
                let _ = writeln!(out, "      blocked by {key} x{n}");
            }
        }
    }
    out
}

/// `axioms`: loads the file or project, finds the definitions and prints
/// the axioms each depends on (`stitchwort_driver::axioms`). One name is
/// reported plainly; several, each under its own heading.
#[inline(never)]
fn axioms(target: &str, names: &[String], project: Option<&Path>, cache: &CacheArgs) -> ExitCode {
    let mut session = new_session(false);
    let keys: Vec<&str> = if is_file_target(target) {
        if names.is_empty() {
            eprintln!(
                "error: name the definitions to report on: `stitchwort axioms {target} NAME...`"
            );
            return ExitCode::FAILURE;
        }
        use_cache(&mut session, cache, Path::new("."));
        if !load_file(&mut session, Path::new(target), None) {
            return ExitCode::FAILURE;
        }
        names.iter().map(String::as_str).collect()
    } else if let keys = std::iter::once(target)
        .chain(names.iter().map(String::as_str))
        .collect::<Vec<_>>()
        && project.is_none()
        && std::env::current_dir().is_ok_and(|cwd| find_project(&cwd).is_none())
        && keys.iter().all(|key| {
            session.elab.library_declares(key)
                || session.elab.library_declares(&format!("Std.{key}"))
        })
    {
        // The library's names need no project.
        use_cache(&mut session, cache, Path::new("."));
        keys
    } else {
        let Some(project) = locate_project(project, "report on", "axioms hello.sw NAME") else {
            return ExitCode::FAILURE;
        };
        use_cache(&mut session, cache, &project.dir);
        let keys: Vec<&str> = std::iter::once(target)
            .chain(names.iter().map(String::as_str))
            .collect();
        // Only the namespaces of the names, and what they import, are
        // checked: another namespace's errors don't bear on the answer.
        session.include_from(std::rc::Rc::new(DiskFiles {
            root: project.dir.clone(),
        }));
        let sources = match project_sources(&project.files, &project.name, &mut session.sources) {
            Ok(sources) => sources,
            Err(diagnostics) => {
                report(&session.sources, &diagnostics);
                return ExitCode::FAILURE;
            }
        };
        let analysis = session.analyse_cached(&project.name, sources);
        if !analysis.diagnostics.is_empty() {
            report(&session.sources, &analysis.diagnostics);
            return ExitCode::FAILURE;
        }
        let mut namespaces: Vec<String> = Vec::new();
        for key in &keys {
            if let Some(ns) = namespace_of(&analysis, key)
                && !namespaces.iter().any(|n| n == ns)
            {
                namespaces.push(ns.to_string());
            }
        }
        match session.load_analysis(&project.name, analysis, &Target::Namespaces(namespaces)) {
            Ok(_) => {
                let reported = std::mem::take(&mut session.warnings);
                report(&session.sources, &reported);
            }
            Err(diagnostics) => {
                report(&session.sources, &diagnostics);
                return ExitCode::FAILURE;
            }
        }
        keys
    };
    session.elab.leave_namespace();
    let mut ids = Vec::new();
    for key in &keys {
        if let Some(owner) = session.elab.proof_private_to(key) {
            eprintln!(
                "error: `{key}` is defined inside the proof of `{owner}` and can be used only \
                 there (E-PROOF-PRIVATE)"
            );
            return ExitCode::FAILURE;
        }
        // The program's own name first, then the library's.
        let id = match session.elab.lookup_def(key) {
            Some(id) => Some(id),
            None => match session.elab.load_library_name(key) {
                Ok(full) => full.and_then(|full| session.elab.lookup_def(&full)),
                Err(diagnostics) => {
                    report(&session.sources, &diagnostics);
                    return ExitCode::FAILURE;
                }
            },
        };
        let Some(id) = id else {
            eprintln!("error: there's no definition `{key}`");
            if let Some(full) = definition_ending_in(&session, key) {
                eprintln!("  note: did you mean `{full}`?");
            }
            return ExitCode::FAILURE;
        };
        // Checked assuming open goals hold is reported below; what wasn't
        // checked has no terms to walk.
        if session.elab.is_unfinished(id)
            && (!session.elab.relies_on_goal(id)
                || session.elab.ev().def(id).state() != stitchwort_core::globals::State::Final)
        {
            let waits = session.elab.blocked_on(id).into_iter().collect();
            let goals = session.goal_places(&waits);
            if goals.is_empty() {
                eprintln!(
                    "error: `{key}` isn't finished: it, or something it uses, has an open goal \
                     (`?`), so it isn't checked"
                );
            } else {
                eprintln!(
                    "error: `{key}` can't be checked until {}",
                    stitchwort_driver::reliance::until(&goals)
                );
            }
            return ExitCode::FAILURE;
        }
        ids.push(id);
    }
    let several = keys.len() > 1;
    for (key, id) in keys.iter().zip(ids) {
        let found = stitchwort_driver::axioms::axioms(&session.elab.ev(), id);
        let indent = if several { "  " } else { "" };
        if several {
            println!("{key}:");
        }
        let goals = session.elab.goals_relied_on(id);
        if found.is_empty() && goals.is_empty() {
            println!("{indent}no axioms are used");
        }
        for axiom in found {
            println!("{indent}{axiom}");
        }
        for goal in goals {
            let place = session.goal_place(goal);
            let what = if place.is_error() {
                "has an error, assumed"
            } else {
                "open goal in"
            };
            let what = match place.is_error() {
                true => format!("`{}` {what}", place.declaration),
                false => format!("{what} `{}`", place.declaration),
            };
            println!(
                "{indent}{what} ({}): {}",
                place.place(),
                session.goal_type_text(goal)
            );
        }
    }
    discard(session);
    ExitCode::SUCCESS
}

/// The program's definition whose full name ends in `.short`, if there is
/// just one.
fn definition_ending_in(session: &Session, short: &str) -> Option<String> {
    match definitions_ending_in(session, short).as_slice() {
        [full] => Some(full.clone()),
        _ => None,
    }
}

/// The full names of the program's definitions that end in `.short`.
fn definitions_ending_in(session: &Session, short: &str) -> Vec<String> {
    let ending = format!(".{short}");
    let ev = session.elab.ev();
    (ev.env.def_ids())
        .map(|id| ev.def(id).path().to_string())
        .filter(|path| path.ends_with(&ending) && !path.starts_with("Std.") && !path.contains('%'))
        .collect()
}

fn parse_duration(text: &str) -> Option<std::time::Duration> {
    parse_millis(text)
        .ok()
        .map(std::time::Duration::from_millis)
}

/// `search --at FILE:LINE[:COL]` (SW-915 stage 2): checks the file, finds
/// the goal, and prints what closes it.
fn search_at(
    at: &str,
    index: Option<usize>,
    project: Option<&Path>,
    options: &stitchwort_driver::search_at::AtOptions,
    json: bool,
    log: Option<&Path>,
    cache: &CacheArgs,
) -> ExitCode {
    use stitchwort_driver::search::Scope;
    use stitchwort_driver::search_at::{GoalAt, goals_in, pick};
    let started = std::time::Instant::now();
    let fail = |code: &str, message: String| {
        if json {
            println!(
                "{}",
                serde_json::json!({"ok": false, "version": 1, "error": {"code": code, "message": message}})
            );
        }
        eprintln!("error: {message}");
        ExitCode::from(2)
    };
    // FILE, FILE:LINE or FILE:LINE:COL.
    let mut path = at;
    let mut numbers = Vec::new();
    for _ in 0..2 {
        match path.rsplit_once(':') {
            Some((head, tail)) if tail.parse::<usize>().is_ok() => {
                numbers.push(tail.parse::<usize>().expect("just parsed"));
                path = head;
            }
            _ => break,
        }
    }
    numbers.reverse();
    let which = match numbers[..] {
        [line, col] => Some(GoalAt::Line(line, Some(col))),
        [line] => Some(GoalAt::Line(line, None)),
        _ => None,
    };
    let which = match (which, index) {
        (Some(_), Some(_)) => {
            return fail("E-SEARCH-AT", "give a line or --goal N, not both".into());
        }
        (Some(w), None) => w,
        (None, Some(n)) => GoalAt::Index(n),
        (None, None) => GoalAt::Index(1),
    };
    let path = Path::new(path);
    // A file of a project (found from the file's folder, or --project) is
    // searched in the project: its namespace, imports and declarations.
    match project_of_file(path, project) {
        Ok(Some((dir, relative, _))) => {
            let mut session = new_session(false);
            let cache_dir = cache_dir(cache, &dir);
            let files = DiskFiles { root: dir.clone() };
            let goal = stitchwort_driver::search_at::ProjectGoal {
                project: &project_name(&dir),
                files: &files,
                path: &relative,
                cache: cache_dir.as_deref(),
                at: which,
            };
            let result = session.search_at_project(&goal, options);
            return finish_search_at(session, result, json, log, at, started);
        }
        Ok(None) => {}
        Err(message) => return fail("E-SEARCH-AT", message),
    }
    let text = match std::fs::read_to_string(path) {
        Ok(text) => text,
        Err(err) => {
            return fail(
                "E-SEARCH-AT",
                format!("can't read {}: {err}", path.display()),
            );
        }
    };
    let mut session = new_session(false);
    let fill = use_cache_for_library(&mut session, cache, Path::new("."));
    let context = file_mode_context(path, &text, "searched");
    let folder = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    if let Some(name) = path.file_name().and_then(|n| n.to_str()) {
        session.include_in_folder(
            std::rc::Rc::new(DiskFiles {
                root: folder.to_path_buf(),
            }),
            name,
        );
    }
    let name = path.display().to_string();
    let diagnostics = match session.load_file(&name, &text, context) {
        Ok(_) => std::mem::take(&mut session.warnings),
        Err(diagnostics) => {
            let errors: Vec<_> = (diagnostics.iter())
                .filter(|d| d.severity == stitchwort_syntax::Severity::Error)
                .cloned()
                .collect();
            if !errors.is_empty() && !json {
                report(&session.sources, &errors);
                eprintln!("warning: the file doesn't check: its goals are searched as they stand");
            }
            let mut all = diagnostics;
            all.extend(std::mem::take(&mut session.warnings));
            all
        }
    };
    let Some(file) = (session.sources.iter())
        .filter(|(_, f)| f.name == name)
        .map(|(id, _)| id)
        .last()
    else {
        return fail("E-SEARCH-AT", format!("{name} didn't load"));
    };
    let goals = goals_in(&session.sources, file, &diagnostics);
    let found = match pick(&goals, which) {
        Ok(found) => found.clone(),
        Err(message) => return fail("E-SEARCH-AT", format!("{name}: {message}")),
    };
    if let Err(diagnostics) = session.elab.load_all_libraries() {
        report(&session.sources, &diagnostics);
        return ExitCode::from(2);
    }
    drop(fill);
    // The proofs are checked in a session with only the file loaded, as it
    // is when one is pasted in (the search's has the whole library).
    let mut checking = new_session(false);
    use_cache(&mut checking, cache, Path::new("."));
    if let Some(file_name) = path.file_name().and_then(|n| n.to_str()) {
        checking.include_in_folder(
            std::rc::Rc::new(DiskFiles {
                root: folder.to_path_buf(),
            }),
            file_name,
        );
    }
    let _ = checking.load_file(&name, &text, file_mode_context(path, &text, "searched"));
    std::mem::take(&mut checking.warnings);
    let result = session.search_at(&found, &name, options, &Scope::File, Some(&mut checking));
    discard(checking);
    finish_search_at(session, result, json, log, at, started)
}

/// Splits `FILE`, `FILE:LINE` or `FILE:LINE:COL` into the file and the
/// numbers after it, in order.
fn split_at_argument(at: &str) -> (&str, Vec<usize>) {
    let mut path = at;
    let mut numbers = Vec::new();
    for _ in 0..2 {
        match path.rsplit_once(':') {
            Some((head, tail)) if tail.parse::<usize>().is_ok() => {
                numbers.push(tail.parse::<usize>().expect("just parsed"));
                path = head;
            }
            _ => break,
        }
    }
    numbers.reverse();
    (path, numbers)
}

/// `goal --at FILE:LINE[:COL]`: the goal and the names in scope at a point,
/// found by checking the file with a probe there
/// ([`stitchwort_driver::Session::context_at_text`], and
/// `context_at_project` for a file of a project).
fn goal_at(at: &str, project: Option<&Path>, json: bool, cache: &CacheArgs) -> ExitCode {
    let fail = |code: &str, message: String, status: u8| {
        if json {
            println!(
                "{}",
                serde_json::json!({"ok": false, "version": 1, "error": {"code": code, "message": message}})
            );
        }
        eprintln!("error: {message}");
        ExitCode::from(status)
    };
    let (path, numbers) = split_at_argument(at);
    let (line, column) = match numbers[..] {
        [line] => (line, None),
        [line, column] => (line, Some(column)),
        _ => {
            return fail(
                "E-GOAL-AT",
                "--at takes FILE:LINE or FILE:LINE:COL".into(),
                2,
            );
        }
    };
    if line == 0 || column == Some(0) {
        return fail("E-GOAL-AT", "lines and columns count from 1".into(), 2);
    }
    let path = Path::new(path);
    let text = match std::fs::read_to_string(path) {
        Ok(text) => text,
        Err(err) => {
            return fail(
                "E-GOAL-AT",
                format!("can't read {}: {err}", path.display()),
                2,
            );
        }
    };
    let Some(line_text) = text.split('\n').nth(line - 1) else {
        return fail(
            "E-GOAL-AT",
            format!("{} has no line {line}", path.display()),
            2,
        );
    };
    let line_text = line_text.strip_suffix('\r').unwrap_or(line_text);
    // The column as the answer reports it (1-based, in characters), and the
    // protocol's (0-based, in UTF-16 units) for the probe.
    let column = match column {
        Some(column) => column,
        None => match line_text.chars().position(|c| !c.is_whitespace()) {
            Some(i) => i + 1,
            None => return no_goal(path, line, 1, json),
        },
    };
    let character: u32 = (line_text.chars().take(column - 1))
        .map(|c| c.len_utf16() as u32)
        .sum();
    // A file of the standard library is checked as the library, not as a
    // file of its own.
    if let Some(dir) = stitchwort_elab::std_text()
        .dir
        .as_ref()
        .and_then(|d| d.canonicalize().ok())
        && let Ok(absolute) = path.canonicalize()
        && let Ok(rel) = absolute.strip_prefix(&dir)
        && let Some(rel) = rel.to_str()
        && rel.ends_with(".sw")
    {
        // Not the core's cache: a replayed core has no probe to answer.
        use_index_cache(cache, Path::new("."));
        let found = stitchwort_driver::at::context_at_std(STACK, rel, (line - 1) as u32, character);
        let Some(context) = found else {
            return no_goal(path, line, column, json);
        };
        let name = path.display().to_string();
        if json {
            println!(
                "{}",
                serde_json::to_string(&goal_json(&name, line, column, &context))
                    .expect("an answer serialises")
            );
        } else {
            println!("{name}:{line}:{column}");
            print!("{}", context.render_text());
        }
        return ExitCode::SUCCESS;
    }
    // A file that doesn't parse has no answer to give; say why.
    let mut sources = SourceMap::new();
    let id = sources.add(path.display().to_string(), text.clone());
    if let Err(diagnostics) = stitchwort_syntax::parse_module(id, &text) {
        report(&sources, &diagnostics);
        if json {
            println!(
                "{}",
                serde_json::json!({"ok": false, "version": 1, "error": {
                    "code": "E-GOAL-AT-PARSE",
                    "message": format!("{} doesn't parse", path.display()),
                }})
            );
        }
        return ExitCode::from(1);
    }
    let name = path.display().to_string();
    let mut session = new_session(false);
    let found = match project_of_file(path, project) {
        Ok(Some((dir, relative, _))) => {
            let cache_dir = cache_dir(cache, &dir);
            let files = DiskFiles { root: dir.clone() };
            session.context_at_project(
                &project_name(&dir),
                &files,
                &relative,
                cache_dir.as_deref(),
                (line - 1) as u32,
                character,
            )
        }
        Ok(None) => {
            use_cache(&mut session, cache, Path::new("."));
            let folder = path
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or(Path::new("."));
            if let Some(file) = path.file_name().and_then(|n| n.to_str()) {
                session.include_in_folder(
                    std::rc::Rc::new(DiskFiles {
                        root: folder.to_path_buf(),
                    }),
                    file,
                );
            }
            session.context_at_text(&name, &text, (line - 1) as u32, character)
        }
        Err(message) => return fail("E-GOAL-AT", message, 2),
    };
    let Some(context) = found else {
        return no_goal(path, line, column, json);
    };
    if json {
        println!(
            "{}",
            serde_json::to_string(&goal_json(&name, line, column, &context))
                .expect("an answer serialises")
        );
    } else {
        println!("{name}:{line}:{column}");
        print!("{}", context.render_text());
    }
    ExitCode::SUCCESS
}

/// `goal` without `--at`: every open goal of the project, and the
/// declarations that rely on it or wait for it
/// (docs/proposals/using-unfinished-proofs.md §5.2). With `--json`:
/// version 1; `goals`, each with `declaration`, `file`, `line`, `column`,
/// `goal` (what must be shown), `reliedOnBy`, `blocking` and
/// `equationLemmas` (unfinished lemmas made for a definition with a `?`).
fn goal_list(
    targets: &[String],
    project: Option<&Path>,
    json: bool,
    cache: &CacheArgs,
) -> ExitCode {
    let target = if targets.is_empty() {
        Target::Everything
    } else {
        Target::Subtrees(targets.to_vec())
    };
    let Some((session, mut reliance, _)) =
        load_project_goals(project, &target, Load::Diagnostics, cache)
    else {
        return ExitCode::FAILURE;
    };
    if !targets.is_empty() {
        reliance.goals.retain(|g| {
            targets
                .iter()
                .any(|t| is_under(&g.place.declaration, t.as_str()))
        });
    }
    if json {
        let goals: Vec<_> = reliance
            .goals
            .iter()
            .map(|g| {
                serde_json::json!({
                    "declaration": g.place.declaration,
                    "file": g.place.file,
                    "line": g.place.line,
                    "column": g.place.column,
                    "goal": g.target,
                    "goalComputed": g.computed,
                    "reliedOnBy": g.relied_on_by,
                    "blocking": g.blocking,
                    "equationLemmas": g.equations,
                })
            })
            .collect();
        println!(
            "{}",
            serde_json::json!({"ok": true, "version": 2, "open": goals.len(), "goals": goals})
        );
        discard(session);
        return ExitCode::SUCCESS;
    }
    let n = reliance.goals.len();
    if n == 0 {
        println!("no goals open");
    } else {
        println!("{n} goal{} open", if n == 1 { "" } else { "s" });
    }
    for g in &reliance.goals {
        println!(
            "\n`{}`  {}\n  ⊢ {}",
            g.place.declaration,
            g.place.place(),
            g.target.replace('\n', "\n    ")
        );
        if let Some(computed) =
            (g.computed.as_deref()).and_then(stitchwort_syntax::computes_to_shown)
        {
            println!("    computes to {computed}");
        }
        let list = |names: &[String]| {
            const SHOWN: usize = 8;
            let mut text = names
                .iter()
                .take(SHOWN)
                .cloned()
                .collect::<Vec<_>>()
                .join(", ");
            if names.len() > SHOWN {
                text.push_str(&format!(
                    " and {} more (--json lists them)",
                    names.len() - SHOWN
                ));
            }
            text
        };
        if !g.relied_on_by.is_empty() {
            println!("  relied on by: {}", list(&g.relied_on_by));
        }
        if !g.blocking.is_empty() {
            println!(
                "  can't be checked until it is filled: {}",
                list(&g.blocking)
            );
        }
        if !g.equations.is_empty() {
            println!(
                "  its equation lemmas ({}) are unfinished too",
                g.equations
                    .iter()
                    .map(|e| format!("`{e}`"))
                    .collect::<Vec<_>>()
                    .join(", ")
            );
        }
    }
    discard(session);
    ExitCode::SUCCESS
}

/// `uses`: the declarations of the project that refer to each name, or
/// with `unused`, the definitions of the namespaces nothing refers to
/// (`dead`: the definitions no root reaches).
fn uses(
    names: &[String],
    unused: bool,
    dead: bool,
    roots: &[String],
    json: bool,
    project: Option<&Path>,
    cache: &CacheArgs,
) -> ExitCode {
    // Every namespace must be loaded, not just reported from its cache entry:
    // `defs_named` and `users_of` read the declarations and checked terms of
    // the loaded namespaces (SW-4335).
    let Some((session, _, order)) =
        load_project_goals(project, &Target::Everything, Load::Everything, cache)
    else {
        return ExitCode::FAILURE;
    };
    let by_namespace = |users: &[stitchwort_driver::uses::User]| {
        let mut last = None;
        for u in users {
            if last != Some(&u.namespace) {
                let ns = if u.namespace.is_empty() {
                    "(top level)"
                } else {
                    &u.namespace
                };
                println!("  {ns}");
                last = Some(&u.namespace);
            }
            println!("    {}  {}:{}", u.declaration, u.file, u.line);
        }
    };
    if unused {
        // Any name that declarations are under, as their full names have it.
        let holds = |name: &str| {
            let ev = session.elab.ev();
            let mut paths = (order.iter())
                .flat_map(|ns| session.elab.namespace_def_range(ns))
                .map(|id| ev.def(stitchwort_core::DefId(id)).path());
            order.iter().any(|ns| is_under(ns, name))
                || paths.any(|path| **path != *name && is_under(path, name))
        };
        if let Some(unknown) = names.iter().find(|name| !holds(name)) {
            eprintln!("error: there's no namespace `{unknown}` in the project");
            note_nearest(
                stitchwort_elab::project::nearest_theorem(order.iter().cloned(), unknown),
                unknown,
            );
            return ExitCode::from(2);
        }
        let users = if dead {
            let mut root_ids = Vec::new();
            for name in roots {
                match one_named(&session, &order, name) {
                    Ok(id) => root_ids.push(id),
                    Err(code) => return code,
                }
            }
            session.dead_in(&order, names, &root_ids)
        } else {
            session.unused_in(&order, names)
        };
        if json {
            if dead {
                println!(
                    "{}",
                    serde_json::json!({"ok": true, "version": 1, "dead": users})
                );
            } else {
                println!(
                    "{}",
                    serde_json::json!({"ok": true, "version": 1, "unused": users})
                );
            }
        } else if users.is_empty() {
            println!(
                "nothing {} in {}",
                if dead { "dead" } else { "unused" },
                names.join(", ")
            );
        } else {
            println!("{} {}:", users.len(), if dead { "dead" } else { "unused" });
            by_namespace(&users);
        }
        discard(session);
        return ExitCode::SUCCESS;
    }
    let mut answers = Vec::new();
    for name in names {
        let id = match one_named(&session, &order, name) {
            Ok(id) => id,
            Err(code) => return code,
        };
        let path = session.elab.ev().def(id).path().to_string();
        answers.push((path, session.users_of(&order, id)));
    }
    if json {
        let declarations: Vec<_> = answers
            .iter()
            .map(|(name, users)| serde_json::json!({"name": name, "users": users}))
            .collect();
        println!(
            "{}",
            serde_json::json!({"ok": true, "version": 1, "declarations": declarations})
        );
    } else {
        for (name, users) in &answers {
            if users.is_empty() {
                println!("`{name}` is used by nothing in the project");
            } else {
                println!("`{name}` is used by {}:", users.len());
                by_namespace(users);
            }
        }
    }
    discard(session);
    ExitCode::SUCCESS
}

/// The one declaration `name` means in `namespaces`, or exit 2 (reported)
/// when the project has none or more than one.
fn one_named(
    session: &Session,
    namespaces: &[String],
    name: &str,
) -> Result<stitchwort_core::DefId, ExitCode> {
    let found = session.defs_named(namespaces, name);
    match found.as_slice() {
        [] => {
            eprintln!("error: there's no declaration `{name}` in the project");
            Err(ExitCode::from(2))
        }
        [id] => Ok(*id),
        _ => {
            let paths: Vec<String> = found
                .iter()
                .map(|id| session.elab.ev().def(*id).path().to_string())
                .collect();
            eprintln!(
                "error: `{name}` is ambiguous: {}; name one in full",
                paths
                    .iter()
                    .map(|p| format!("`{p}`"))
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            Err(ExitCode::from(2))
        }
    }
}

/// The project's open goals and its namespaces in canonical order, for
/// `goal`'s listings and `uses`. `load` says whether every namespace must be
/// loaded or a plain check's cache may answer for one. `None` (reported) if
/// the project can't be loaded.
fn load_project_goals(
    project: Option<&Path>,
    target: &Target,
    load: Load,
    cache: &CacheArgs,
) -> Option<(Session, stitchwort_driver::reliance::Reliance, Vec<String>)> {
    let project = locate_project(project, "list goals of", "goal --at hello.sw:3")?;
    let mut session = new_session(false);
    use_cache(&mut session, cache, &project.dir);
    let loaded = session.load_project_for(&project.files, &project.name, target, load);
    let order = match loaded {
        Ok(loaded) => loaded.checked,
        Err(diagnostics) => {
            report(&session.sources, &diagnostics);
            return None;
        }
    };
    let reported = std::mem::take(&mut session.warnings);
    let reliance = session.reliance(&reported);
    Some((session, reliance, order))
}

/// `goal --summary`: how many open goals each namespace has, in the
/// project's order, and the total, so a reader working through a book sees
/// their progress chapter by chapter. With `--json`: `namespaces` (`name`,
/// `open`) and `open`.
fn goal_summary(project: Option<&Path>, json: bool, cache: &CacheArgs) -> ExitCode {
    let Some((session, reliance, order)) =
        load_project_goals(project, &Target::Everything, Load::Diagnostics, cache)
    else {
        return ExitCode::FAILURE;
    };
    let mut counts: Vec<(&str, usize)> = order.iter().map(|ns| (ns.as_str(), 0)).collect();
    for goal in &reliance.goals {
        // A goal is in the longest namespace that prefixes its declaration:
        // both `A` and `A.B` may be namespaces.
        let owner = order
            .iter()
            .filter(|ns| {
                goal.place
                    .declaration
                    .strip_prefix(ns.as_str())
                    .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
            })
            .max_by_key(|ns| ns.len());
        if let Some(owner) = owner
            && let Some((_, open)) = counts.iter_mut().find(|(name, _)| *name == owner)
        {
            *open += 1;
        }
    }
    let total = reliance.goals.len();
    if json {
        let each: Vec<_> = counts
            .iter()
            .map(|(name, open)| serde_json::json!({"name": name, "open": open}))
            .collect();
        println!(
            "{}",
            serde_json::json!({"ok": true, "namespaces": each, "open": total})
        );
        discard(session);
        return ExitCode::SUCCESS;
    }
    for (name, open) in &counts {
        if *open == 0 {
            println!("{name}: done");
        } else {
            println!("{name}: {open} open");
        }
    }
    let plural = |n: usize, word: &str| format!("{n} {word}{}", if n == 1 { "" } else { "s" });
    println!(
        "{} open in {} of {}",
        plural(total, "goal"),
        counts.iter().filter(|(_, open)| *open > 0).count(),
        plural(counts.len(), "namespace"),
    );
    discard(session);
    ExitCode::SUCCESS
}

/// `goal --at --json`'s answer: version 2; `at` (`file`, `line`, `column`,
/// 1-based); `declaration`; `context`: `kind` (`proof` or `program`),
/// `target` (the goal, or the expected type), `checked` (whether `target`
/// is what the expression was checked against rather than a type found for
/// it), `hasType` (the type found, when it isn't `target`), `range` (the
/// expression: 1-based `line`, `column`, `endLine`, `endColumn`; columns in
/// UTF-16 units), `locals` (`name`, `type`, `value?`) and `step` (on a step
/// of a proof, else null: `form`, `description`, `range`, `index` and `of`
/// from 1, `before`, `after`, `kind`, `adds`, `rule`, `target`). Every
/// goal (`target`, `before`, `after`) is as written, and its
/// `…Computed` twin (`targetComputed`, `beforeComputed`, `afterComputed`)
/// is what it computes to, or null when it prints the same (D3522).
/// A report as JSON with `ok` added: true when the run succeeds, which for
/// a search is when it found something.
fn with_ok(report: &impl serde::Serialize, ok: bool) -> serde_json::Value {
    let mut value = serde_json::to_value(report).expect("a report serialises");
    if let Some(object) = value.as_object_mut() {
        object.insert("ok".into(), ok.into());
    }
    value
}

fn goal_json(
    file: &str,
    line: usize,
    column: usize,
    context: &stitchwort_driver::at::Context,
) -> serde_json::Value {
    let range = |[l1, c1, l2, c2]: [u32; 4]| serde_json::json!({"line": l1 + 1, "column": c1 + 1, "endLine": l2 + 1, "endColumn": c2 + 1});
    let kind = |proof: bool| if proof { "proof" } else { "program" };
    let step = context.step.as_ref().map(|s| {
        serde_json::json!({
            "form": s.form,
            "description": s.description,
            "range": range(s.range),
            "index": s.index,
            "of": s.of,
            "kind": kind(s.proof),
            "before": s.before,
            "beforeComputed": s.before_computed,
            "after": s.after,
            "afterComputed": s.after_computed,
            "adds": s.adds,
            "rule": s.rule,
            "target": s.target,
        })
    });
    serde_json::json!({
        "ok": true,
        "version": 2,
        "at": {"file": file, "line": line, "column": column},
        "declaration": context.declaration,
        "context": {
            "kind": kind(context.proof),
            "target": context.ty,
            "targetComputed": context.ty_computed,
            "checked": context.checked,
            "hasType": context.found,
            "range": range(context.range),
            "locals": context.locals,
            "facts": context.facts,
            "notes": context.notes,
            "step": step,
        },
    })
}

/// Nothing was checked at the point (a comment, a signature, between
/// declarations): status 2, with `"context": null` in JSON.
fn no_goal(path: &Path, line: usize, column: usize, json: bool) -> ExitCode {
    let name = path.display();
    if json {
        println!(
            "{}",
            serde_json::json!({
                "version": 1,
                "at": {"file": name.to_string(), "line": line, "column": column},
                "context": null,
            })
        );
    }
    eprintln!("no goal at {name}:{line}:{column}: nothing was checked there");
    ExitCode::from(2)
}

/// The project that file `path` is a source file of: `--project`'s, or the
/// one found from the file's folder up; its folder, the file's path in it,
/// and its namespace line if it has one. `None` for a file on its own (no
/// project, or not one of its source files when found by looking).
fn project_of_file(
    path: &Path,
    flag: Option<&Path>,
) -> Result<Option<(PathBuf, String, Option<String>)>, String> {
    let absolute = std::fs::canonicalize(path)
        .map_err(|err| format!("can't read {}: {err}", path.display()))?;
    let dir = match flag {
        Some(dir) => Some(
            std::fs::canonicalize(dir)
                .map_err(|err| format!("can't read the project {}: {err}", dir.display()))?,
        ),
        None => absolute.parent().and_then(find_project),
    };
    let Some(dir) = dir else {
        return Ok(None);
    };
    let not_source = |why: &str| {
        if flag.is_some() {
            Err(format!(
                "{} isn't a source file of the project {}: {why}",
                path.display(),
                dir.display()
            ))
        } else {
            Ok(None)
        }
    };
    let Ok(relative) = absolute.strip_prefix(&dir) else {
        return not_source("it isn't in its folder");
    };
    let relative: Vec<String> = (relative.components())
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect();
    let relative = relative.join("/");
    let mut sources = stitchwort_syntax::SourceMap::new();
    let files = DiskFiles { root: dir.clone() };
    match project_sources(&files, &project_name(&dir), &mut sources) {
        Ok(found) => {
            let Some((_, text)) = found.iter().find(|(p, _)| *p == relative) else {
                return not_source("it isn't under its source folders");
            };
            let mut scratch = SourceMap::new();
            let id = scratch.add(relative.clone(), text.as_str());
            let namespace = parse_namespace_line(id, text, STACK)
                .ok()
                .flatten()
                .map(|line| line.path.text);
            Ok(Some((dir, relative, namespace)))
        }
        Err(errors) if flag.is_some() => Err(errors
            .first()
            .map_or("the project can't be read".into(), |d| d.message.clone())),
        Err(_) => Ok(None),
    }
}

/// Why the project that `path` is in, found from its folder up, can't be read,
/// if it is in one that can't: [`project_of_file`] then takes the file as one
/// on its own.
fn unreadable_project(path: &Path) -> Option<String> {
    let absolute = std::fs::canonicalize(path).ok()?;
    let dir = find_project(absolute.parent()?)?;
    let name = project_name(&dir);
    let errors = project_sources(&DiskFiles { root: dir }, &name, &mut SourceMap::new()).err()?;
    errors.first().map(|d| d.message.clone())
}

/// Prints what `search --at` found (or why it couldn't), logs it, and
/// gives the exit status.
fn finish_search_at(
    session: Session,
    result: Result<stitchwort_driver::search_at::AtReport, stitchwort_syntax::Diagnostic>,
    json: bool,
    log: Option<&Path>,
    at: &str,
    started: std::time::Instant,
) -> ExitCode {
    use stitchwort_driver::search_at::render_text;
    if let Some(log) = log {
        let entry = match &result {
            Ok(report) => stitchwort_cli::search_log::at_entry(at, report, started),
            Err(d) => stitchwort_cli::search_log::error_entry(
                &stitchwort_cli::search_log::private_at(at),
                d,
                started,
            ),
        };
        stitchwort_cli::search_log::append(log, &entry);
    }
    let code = match result {
        Ok(report) => {
            let found = report.total.closing > 0 || !report.tactics.is_empty();
            if json {
                println!("{}", with_ok(&report, found));
            } else {
                print!("{}", render_text(&report));
            }
            if found {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        Err(d) => {
            if json {
                println!(
                    "{}",
                    serde_json::json!({"ok": false, "version": 1, "error": {"code": d.code, "message": d.message}})
                );
            }
            report(&session.sources, &[d]);
            ExitCode::from(2)
        }
    };
    discard(session);
    code
}

/// For `search` of a file or project that doesn't check (SW-935): one
/// line saying so, with the first error, instead of every error again on
/// every search; `check` shows them all.
fn unchecked_summary(
    sources: &stitchwort_syntax::SourceMap,
    diagnostics: &[stitchwort_syntax::Diagnostic],
    what: &str,
) {
    use stitchwort_syntax::{Kind, Limit, Severity};
    // A proof that was stopped is `out_of_time_summary`'s.
    let errors: Vec<_> = (diagnostics.iter())
        .filter(|d| {
            d.severity == Severity::Error && !matches!(d.kind, Kind::Resource(Limit::Deadline))
        })
        .collect();
    let goals = (diagnostics.iter())
        .filter(|d| d.severity == Severity::Goal)
        .count();
    let plural = |n: usize, one: &str, many: &str| {
        if n == 1 {
            format!("1 {one}")
        } else {
            format!("{n} {many}")
        }
    };
    let Some(first) = errors.first() else {
        if goals > 0 {
            eprintln!(
                "note: {what} has {} open: the declarations with them aren't searched",
                plural(goals, "goal", "goals")
            );
        }
        return;
    };
    let place = first
        .primary_span()
        .map(|span| {
            let (file, line) = stitchwort_driver::render::location(sources, span);
            format!(" at {file}:{line}")
        })
        .unwrap_or_default();
    eprintln!(
        "warning: {what} doesn't check ({}; the first{place}: [{}] {}): only what checked is searched; `stitchwort check` shows the errors",
        plural(errors.len(), "error", "errors"),
        first.code,
        first.message
    );
}

/// How long a `search` or a `doc` spends, altogether, on proofs of the file
/// or project that the check cache doesn't have (SW-8748, SW-8771): what they
/// are for is the library, or a statement, and one proof can run for minutes.
const LOOKUP_PROOF_TIME: std::time::Duration = std::time::Duration::from_secs(3);

/// Gives the proofs of what `session` loads next [`LOOKUP_PROOF_TIME`].
fn limit_proof_time(session: &mut Session) {
    session.elab.set_proof_time(LOOKUP_PROOF_TIME);
    // They explain an error, and `unchecked_summary` shows none whole.
    session.elab.options.no_counterexamples = true;
}

/// Says which theorems a `search` or a `doc` left out because their proofs
/// weren't checked within [`LOOKUP_PROOF_TIME`].
fn out_of_time_summary(session: &Session, what: &str) {
    const NAMED: usize = 3;
    let left_out = session.elab.proofs_out_of_time();
    if left_out.is_empty() {
        return;
    }
    let mut names: Vec<String> = (left_out.iter().take(NAMED))
        .map(|name| format!("`{name}`"))
        .collect();
    if left_out.len() > NAMED {
        names.push(format!("{} more", left_out.len() - NAMED));
    }
    let theorems = match left_out.len() {
        1 => "1 theorem".to_string(),
        n => format!("{n} theorems"),
    };
    eprintln!(
        "note: {theorems} of {what} left out, whose proofs take too long to check here: {}; once \
         `stitchwort check` has accepted them, they are looked in too",
        names.join(", ")
    );
}

/// `search` (SW-915): loads the file, or the project (or neither), and the
/// whole library, searches it and prints the report.
#[allow(clippy::too_many_arguments)]
fn search(
    query: &str,
    file: Option<&Path>,
    project: Option<&Path>,
    options: &stitchwort_driver::search::Options,
    json: bool,
    log: Option<&Path>,
    cache: &CacheArgs,
    duplicates: Option<&str>,
) -> ExitCode {
    use stitchwort_driver::search::Scope;
    let mut strip = None;
    // The namespaces of a project that was scanned but not loaded.
    let mut logged: Option<Vec<String>> = None;
    let started = std::time::Instant::now();
    // The project, if any, is found before the session starts: its cache
    // directory holds the library's name index and the core, which are
    // read as the session starts (SW-4935).
    let found = match (file, project) {
        (Some(_), _) => None,
        (None, Some(_)) => match locate_project(project, "search", "search 'PATTERN' hello.sw") {
            Some(found) => Some(found),
            None => return ExitCode::from(2),
        },
        (None, None) => {
            let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
            stitchwort_driver::project::find_project(&cwd)
                .and_then(|dir| locate_project(Some(&dir), "search", ""))
        }
    };
    use_index_cache(cache, found.as_ref().map_or(Path::new("."), |p| &p.dir));
    // Before the library is checked, which may take minutes.
    if duplicates.is_none() {
        let mut sources = SourceMap::new();
        let stack = stitchwort_core::Limits::for_stack(STACK).stack;
        let mut read = stitchwort_driver::search::check_query(query, stack, &mut sources);
        if read.is_ok() && file.is_none() && found.is_none() {
            read = stitchwort_driver::search::check_library_names(query, stack, &mut sources);
        }
        if let Err(d) = read {
            if let Some(log) = log {
                let entry = stitchwort_cli::search_log::error_entry(query, &d, started);
                stitchwort_cli::search_log::append(log, &entry);
            }
            return refuse_query(&sources, d, json);
        }
    }
    let mut session = new_session(false);
    if duplicates.is_none() {
        limit_proof_time(&mut session);
    }
    // Held until the library is loaded.
    let fill;
    let scope = match file {
        Some(path) => {
            fill = use_cache_for_library(&mut session, cache, Path::new("."));
            let text = match std::fs::read_to_string(path) {
                Ok(text) => text,
                Err(err) => {
                    eprintln!("error: can't read {}: {err}", path.display());
                    return ExitCode::from(2);
                }
            };
            let context = file_mode_context(path, &text, "searched");
            let folder = path
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or(Path::new("."));
            if let Some(name) = path.file_name().and_then(|n| n.to_str()) {
                session.include_in_folder(
                    std::rc::Rc::new(DiskFiles {
                        root: folder.to_path_buf(),
                    }),
                    name,
                );
            }
            // A file that doesn't check (a proof being written) is
            // reported, and its declarations that did are still searched.
            // Its namespace and imports stay, so a pattern names things as
            // the file does.
            if let Err(diagnostics) = session.load_file(&path.display().to_string(), &text, context)
            {
                unchecked_summary(&session.sources, &diagnostics, "the file");
                out_of_time_summary(&session, "the file");
            }
            std::mem::take(&mut session.warnings);
            Scope::File
        }
        None => {
            match found {
                Some(project) => {
                    strip = (project.dir.canonicalize().ok()).and_then(|dir| {
                        dir.file_name().map(|n| format!("{}/", n.to_string_lossy()))
                    });
                    fill = use_cache_for_library(&mut session, cache, &project.dir);
                    session.include_from(std::rc::Rc::new(DiskFiles {
                        root: project.dir.clone(),
                    }));
                    let sources = match project_sources(
                        &project.files,
                        &project.name,
                        &mut session.sources,
                    ) {
                        Ok(sources) => sources,
                        Err(diagnostics) => {
                            report(&session.sources, &diagnostics);
                            return ExitCode::from(2);
                        }
                    };
                    // Under `--in Std` the project is loaded only if the
                    // query might name something it declares (the search
                    // cache note, 4.2): a lowercase name means the
                    // project's with it, a hole without.
                    let words = (duplicates.is_none()
                        && stitchwort_driver::search::within_library(&options.within))
                    .then(|| stitchwort_driver::search::query_words(query))
                    .flatten();
                    let (analysis, skip) = match words {
                        Some(words) => match session.scan_cached(&project.name, sources.clone()) {
                            Some(scan) => {
                                let skip = !scan.declares_any(&words);
                                (
                                    stitchwort_driver::project::analyse_scan(
                                        &mut session,
                                        &project.name,
                                        &scan,
                                    ),
                                    skip,
                                )
                            }
                            None => (session.analyse_cached(&project.name, sources), false),
                        },
                        None => (session.analyse_cached(&project.name, sources), false),
                    };
                    if !analysis.diagnostics.is_empty() {
                        report(&session.sources, &analysis.diagnostics);
                        return ExitCode::from(2);
                    }
                    let names: Vec<String> = analysis
                        .namespaces
                        .iter()
                        .map(|ns| ns.name.clone())
                        .collect();
                    if skip {
                        logged = Some(names);
                        Scope::Project(Vec::new())
                    } else {
                        // A namespace that doesn't check is reported, and
                        // its declarations that did are still searched.
                        // `--duplicates` needs the namespace and what it uses.
                        let target = match duplicates {
                            Some(ns) => Target::Subtrees(vec![ns.to_string()]),
                            None => Target::Everything,
                        };
                        match session.load_analysis(&project.name, analysis, &target) {
                            Ok(_) => {
                                std::mem::take(&mut session.warnings);
                            }
                            Err(diagnostics) => {
                                unchecked_summary(&session.sources, &diagnostics, "the project");
                                out_of_time_summary(&session, "the project");
                            }
                        }
                        session.elab.leave_namespace();
                        Scope::Project(names)
                    }
                }
                None => {
                    fill = use_cache_for_library(&mut session, cache, Path::new("."));
                    Scope::Project(Vec::new())
                }
            }
        }
    };
    if let Err(diagnostics) = session.elab.load_all_libraries() {
        report(&session.sources, &diagnostics);
        return ExitCode::from(2);
    }
    drop(fill);
    if let Some(namespace) = duplicates {
        return finish_duplicates(session, namespace, &scope, json, strip);
    }
    let found = session.search(query, options, &scope);
    if let Some(log) = log {
        let scope_json = match (file, &scope) {
            (Some(path), _) => serde_json::json!({
                "file": stitchwort_cli::search_log::private_path(&path.display().to_string())
            }),
            (None, Scope::Project(ns)) => {
                serde_json::json!({"namespaces": logged.as_ref().unwrap_or(ns)})
            }
            (None, Scope::File | Scope::ProjectFile { .. }) => serde_json::Value::Null,
        };
        let entry = match &found {
            Ok(report) => stitchwort_cli::search_log::entry(report, options, scope_json, started),
            Err(d) => stitchwort_cli::search_log::error_entry(query, d, started),
        };
        stitchwort_cli::search_log::append(log, &entry);
    }
    let code = match found {
        Ok(found) => {
            if json {
                println!("{}", with_ok(&found, found.total > 0));
            } else {
                let color = color_on_stdout();
                let layout = stitchwort_cli::search_render::Layout {
                    color,
                    width: stitchwort_cli::search_render::terminal_width(),
                    strip,
                    italic: stitchwort_cli::search_render::terminal_italic(),
                };
                print!("{}", stitchwort_cli::search_render::render(&found, &layout));
            }
            if found.total > 0 {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        Err(d) => refuse_query(&session.sources, d, json),
    };
    discard(session);
    code
}

/// Reports a query `search` can't read, and gives the exit status for it.
fn refuse_query(sources: &SourceMap, d: Diagnostic, json: bool) -> ExitCode {
    if json {
        println!(
            "{}",
            serde_json::json!({"ok": false, "version": 1, "error": {"code": d.code, "message": d.message}})
        );
    }
    report(sources, &[d]);
    ExitCode::from(2)
}

/// `search --duplicates NAMESPACE` (SW-2185): prints each theorem of the
/// namespace that a lemma already states, with the lemmas, and the totals.
/// Exits with status 0 whatever it finds, 2 if the namespace has no theorem.
fn finish_duplicates(
    mut session: Session,
    namespace: &str,
    scope: &stitchwort_driver::search::Scope,
    json: bool,
    strip: Option<String>,
) -> ExitCode {
    let code = match session.search_duplicates(namespace, scope) {
        Ok(found) => {
            if json {
                println!("{}", with_ok(&found, true));
            } else {
                let shown = |file: &str| -> String {
                    match &strip {
                        Some(prefix) => file.strip_prefix(prefix.as_str()).unwrap_or(file),
                        None => file,
                    }
                    .to_string()
                };
                for d in &found.duplicates {
                    println!("{}  {}:{}", d.theorem, shown(&d.file), d.line);
                    for l in &d.lemmas {
                        println!(
                            "  restates {} : {}  {}:{}",
                            l.name,
                            l.ty,
                            shown(&l.file),
                            l.line
                        );
                    }
                }
                println!(
                    "{} of {} theorem{} in {namespace} restate{} an existing lemma (compared with {} lemmas)",
                    found.duplicates.len(),
                    found.theorems,
                    if found.theorems == 1 { "" } else { "s" },
                    if found.duplicates.len() == 1 { "s" } else { "" },
                    found.lemmas
                );
                if found.out_of_budget > 0 {
                    println!(
                        "warning: {} comparison{} ran out of budget: a duplicate may be missed",
                        found.out_of_budget,
                        if found.out_of_budget == 1 { "" } else { "s" }
                    );
                }
            }
            ExitCode::SUCCESS
        }
        Err(d) => {
            if json {
                println!(
                    "{}",
                    serde_json::json!({"ok": false, "version": 1, "error": {"code": d.code, "message": d.message}})
                );
            }
            report(&session.sources, &[d]);
            ExitCode::from(2)
        }
    };
    discard(session);
    code
}

/// `audit`'s options.
struct AuditArgs {
    json: bool,
    strict: bool,
    allowed_axioms: Option<String>,
    no_search: bool,
    counterexample_budget: Option<u64>,
    verbose: bool,
    trust: bool,
    coverage: bool,
}

/// How much of what an audit rests on came from the check cache, which an
/// entry is trusted by, and how much this run checked: library files and
/// namespaces, and of the namespaces it checked, their declarations, each of
/// which may have come from a record of its own.
#[derive(Default)]
struct CacheShare {
    files: [usize; 2],
    declarations: [usize; 2],
}

impl CacheShare {
    /// Adds what `session` has loaded: from the cache first, then checked.
    fn add(&mut self, session: &Session) {
        let s = session.elab.check_cache_stats();
        self.files[0] += s.core_hits + s.hits + s.namespace_hits;
        self.files[1] += s.core_misses + s.misses + s.namespace_misses;
        self.declarations[0] += s.proof_hits + s.def_hits;
        self.declarations[1] += s.proof_misses + s.def_misses;
    }

    /// The line that says so, if anything came from the cache.
    fn line(&self) -> Option<String> {
        let [files, checked] = self.files;
        let of_files = format!(
            "{files} of {} library files and namespaces",
            files + checked
        );
        let what = match (files, self.declarations[0]) {
            (0, 0) => return None,
            (_, 0) => of_files,
            (_, 1) => format!("{of_files}, and 1 declaration of the others"),
            (_, n) => format!("{of_files}, and {n} declarations of the others"),
        };
        Some(format!(
            "note: taken from the check cache, not checked again: {what}. `--no-cache` checks everything"
        ))
    }

    /// One of the two counts, for `--json`: from the cache (0) or checked (1).
    fn json(&self, which: usize) -> serde_json::Value {
        serde_json::json!({
            "files": self.files[which],
            "declarations": self.declarations[which],
        })
    }
}

/// What a program trusts beyond the kernel, as `audit` lists it.
struct ProgramTrust {
    /// Its `main`'s full name (`main` in a file with no `namespace` line).
    main: String,
    /// The file as given, or in a project the one `main` is in.
    file: String,
    /// Whether it is a project's, where `main` alone doesn't say which
    /// program is meant: the report then always names it.
    in_project: bool,
    trust: stitchwort_driver::trust::Trust,
}

/// What `audit` can say of the trust of a program.
enum TrustFound {
    Listed(ProgramTrust),
    /// There is a `main`, but it can't be run: why, in words.
    NotRun(String),
    /// No definition has the name.
    NoMain,
}

/// What the program whose `main` has the full name `main` trusts beyond the
/// kernel (`stitchwort_driver::trust`). The loaded namespace has been left,
/// as `audit` leaves it, so names are looked for in full.
fn trust_of(session: &mut Session, main: &str) -> TrustFound {
    let found = session.main_by_full_name(main).and_then(|found| {
        let trust = session.trust(&found)?;
        Ok((found.span, trust))
    });
    match found {
        Ok((span, trust)) => TrustFound::Listed(ProgramTrust {
            main: main.to_string(),
            file: session.sources.get(span.file).name.clone(),
            in_project: true,
            trust,
        }),
        Err(d) if d.code == "E-NO-MAIN" => {
            if (session.elab.failed_decls().iter()).any(|f| f.full_name() == main) {
                TrustFound::NotRun(format!("`{main}` has an error"))
            } else {
                TrustFound::NoMain
            }
        }
        Err(d) => TrustFound::NotRun(d.message.clone()),
    }
}

/// The note, on the error stream, for a `main` whose trust can't be listed.
fn note_not_listed(main: &str, why: &str) {
    eprintln!("note: what `{main}` trusts isn't listed: {why}");
}

/// What the programs of a project trust, for `audit` of the namespaces
/// `roots` (`None` for the whole project), of those in `namespaces`. A
/// root's program is its own `main`, or else the one `main` under it; of
/// several, none is chosen, and a note says how to ask for one. Whatever
/// isn't listed is said on the error stream, since a report without the
/// list would read as if there were nothing to tell. Also gives the full
/// names of the `main`s left out for being several.
fn trust_in_project(
    session: &mut Session,
    roots: Option<&[String]>,
    namespaces: &[String],
) -> (Vec<ProgramTrust>, Vec<String>) {
    let mains: Vec<String> = {
        let g = &session.elab.ev();
        let defined: BTreeSet<&str> = g.env.defs().iter().map(|d| &**d.name()).collect();
        let failed: BTreeSet<String> = (session.elab.failed_decls().iter())
            .map(|f| f.full_name())
            .collect();
        (namespaces.iter())
            .map(|n| format!("{n}.main"))
            .filter(|m| defined.contains(m.as_str()) || failed.contains(m))
            .collect()
    };
    let mut listed: Vec<ProgramTrust> = Vec::new();
    let mut several: Vec<String> = Vec::new();
    let mut without: Vec<String> = Vec::new();
    let searched: Vec<Option<&String>> = match roots {
        Some(roots) => roots.iter().map(Some).collect(),
        None => vec![None],
    };
    for root in searched {
        let own = root.map(|r| format!("{r}.main"));
        let found: Vec<&String> = match mains.iter().find(|m| Some(*m) == own.as_ref()) {
            Some(own) => vec![own],
            None => (mains.iter())
                .filter(|m| root.is_none_or(|r| is_under(m, r)))
                .collect(),
        };
        let place = root.map_or("the project".to_string(), |r| format!("`{r}`"));
        match found[..] {
            [] => without.push(place),
            [main] if listed.iter().any(|p| p.main == *main) => {}
            [main] => match trust_of(session, main) {
                TrustFound::Listed(program) => listed.push(program),
                TrustFound::NotRun(why) => note_not_listed(main, &why),
                TrustFound::NoMain => without.push(place),
            },
            [first, ..] => {
                let shown: Vec<String> = found.iter().take(3).map(|m| format!("`{m}`")).collect();
                let more = match found.len() - shown.len() {
                    0 => String::new(),
                    n => format!(" and {n} more"),
                };
                eprintln!(
                    "note: what a program trusts isn't listed, since {place} has {} programs \
                     ({}{more}): name one, as in `stitchwort audit {first}`",
                    found.len(),
                    shown.join(", "),
                );
                several.extend(found.into_iter().cloned());
            }
        }
    }
    if !without.is_empty() {
        eprintln!(
            "note: there is no `main` in {}, so there is no program to list the trust of: only \
             theorems are audited",
            without.join(", ")
        );
    }
    several.sort();
    several.dedup();
    (listed, several)
}

/// Whether `target` names the standard library or a namespace of it.
fn is_std_target(target: &str) -> bool {
    target == "Std" || target.starts_with("Std.")
}

/// Whether the full name `path` is `root` or under it.
fn is_under(path: &str, root: &str) -> bool {
    path == root || path.strip_prefix(root).is_some_and(|r| r.starts_with('.'))
}

/// `audit` (SW-912, D2040): loads the files or the project's namespaces,
/// audits the theorems the targets select (`stitchwort_driver::audit`) and
/// prints the findings, as text or JSON.
#[inline(never)]
fn audit(
    targets: &[String],
    args: &AuditArgs,
    project: Option<&Path>,
    cache: &CacheArgs,
) -> ExitCode {
    use stitchwort_driver::audit;
    // Files that are source files of a project (with a namespace line) are
    // audited in it, as the namespaces they declare: their imports of the
    // project's other namespaces then resolve (SW-6248).
    let in_project = match project_audit_targets(targets, project) {
        Ok(found) => found,
        Err(code) => return code,
    };
    let (targets, project) = match &in_project {
        Some((dir, names)) => (names.as_slice(), Some(dir.as_path())),
        None => (targets, project),
    };
    // The allowlist from the flag, else the project's, else the default.
    let mut allowed: Option<Vec<String>> = args.allowed_axioms.as_ref().map(|list| {
        (list.split(','))
            .map(str::trim)
            .filter(|a| !a.is_empty())
            .map(str::to_string)
            .collect()
    });
    if let Some(list) = &allowed
        && let Some(unknown) = audit::unknown_axioms(list).first()
    {
        eprintln!(
            "error: `{unknown}` isn't an axiom: the axioms are {}",
            audit::AXIOMS.join(", ")
        );
        return ExitCode::from(2);
    }
    let search = (!args.no_search).then(|| {
        use stitchwort_elab::counterexample::ON_AUDIT;
        ON_AUDIT.for_time(args.counterexample_budget)
    });
    let files: Vec<&String> = targets.iter().filter(|t| is_file_target(t)).collect();
    if !files.is_empty() {
        let names: Vec<String> = (targets.iter())
            .filter(|t| !is_file_target(t))
            .cloned()
            .collect();
        if files.len() > 1 && !names.is_empty() {
            eprintln!("error: name theorems after one file: `stitchwort audit FILE NAME...`");
            return ExitCode::from(2);
        }
        if !is_file_target(&targets[0]) {
            eprintln!("error: give the file first: `stitchwort audit FILE NAME...`");
            return ExitCode::from(2);
        }
        let options = audit::Options {
            allowed: allowed_or_default(allowed),
            search,
        };
        let mut audits = Vec::new();
        let mut trusts = Vec::new();
        let mut share = CacheShare::default();
        let mut errors = 0;
        // Each file gets its own session, as for `check`.
        for file in files {
            let mut session = new_session(false);
            use_cache(&mut session, cache, Path::new("."));
            // A file with errors is still audited, theorem by theorem.
            let loaded = load_file(&mut session, Path::new(file.as_str()), Some("checked"));
            if !loaded && session.elab.failed_decls().is_empty() {
                return ExitCode::FAILURE;
            }
            // A failure with no declaration of its own to blame (a failed
            // import) is still an error.
            errors += session.errors().has.len().max(usize::from(!loaded));
            let namespace = session.elab.current_namespace().map(str::to_string);
            session.elab.leave_namespace();
            if args.coverage {
                return print_coverage(&session, &[], args);
            }
            match audit_loaded(&mut session, &[], &names, true, &options) {
                Ok(found) => audits.extend(found),
                Err(code) => return code,
            }
            if names.is_empty() {
                let main = namespace.map_or("main".to_string(), |n| format!("{n}.main"));
                match trust_of(&mut session, &main) {
                    TrustFound::Listed(program) => trusts.push(ProgramTrust {
                        file: file.to_string(),
                        in_project: false,
                        ..program
                    }),
                    TrustFound::NotRun(why) => note_not_listed(&main, &why),
                    // On the error stream: the report on the output is the
                    // theorems', and a library's is complete without this.
                    TrustFound::NoMain => eprintln!(
                        "note: {file} has no `{main}`, so there is no program to list the trust of: only its theorems are audited"
                    ),
                }
            }
            share.add(&session);
            drop(session);
        }
        let found = Audited {
            audits: &audits,
            trusts: &trusts,
            unlisted: &[],
            errors,
            share,
        };
        return print_audit(&found, &options.allowed, args);
    }
    let std_only = !targets.is_empty() && targets.iter().all(|t| is_std_target(t));
    // The library's own tests count towards its coverage.
    let mut session = if args.coverage && std_only {
        let mut first = new_session(false);
        if let Err(code) = all_in_library(&mut first, targets) {
            return code;
        }
        discard(first);
        started(Session::try_with_library_tests())
    } else {
        new_session(false)
    };
    // Which theorems: those under the `roots`, and those `named`.
    let mut roots: Vec<String> = Vec::new();
    let mut named: Vec<String> = Vec::new();
    // The `main`s named in full, whose trust is asked for, and the
    // project's namespaces.
    let mut programs: Vec<String> = Vec::new();
    let mut project_namespaces: Vec<String> = Vec::new();
    let mut loaded = true;
    if std_only {
        // The standard library is loaded with every session.
        roots = targets.to_vec();
    } else {
        let Some(project) = locate_project(project, "audit", "audit hello.sw") else {
            return ExitCode::FAILURE;
        };
        if allowed.is_none() {
            let config = project.dir.join("stitchwort.yaml");
            let text = std::fs::read_to_string(&config).unwrap_or_default();
            let mut sources = SourceMap::new();
            let id = sources.add("stitchwort.yaml", text.clone());
            match stitchwort_cli::project::parse_config(id, "stitchwort.yaml", &text) {
                Ok(config) => allowed = config.allowed_axioms,
                Err(d) => {
                    report(&sources, &[d]);
                    return ExitCode::FAILURE;
                }
            }
        }
        use_cache(&mut session, cache, &project.dir);
        session.include_from(std::rc::Rc::new(DiskFiles {
            root: project.dir.clone(),
        }));
        let sources = match project_sources(&project.files, &project.name, &mut session.sources) {
            Ok(sources) => sources,
            Err(diagnostics) => {
                report(&session.sources, &diagnostics);
                return ExitCode::FAILURE;
            }
        };
        let analysis = session.analyse_cached(&project.name, sources);
        if !analysis.diagnostics.is_empty() {
            report(&session.sources, &analysis.diagnostics);
            return ExitCode::FAILURE;
        }
        // Each target is a namespace or a prefix of some (their theorems,
        // and those of the namespaces under them), or a theorem's full name
        // (its namespace is loaded).
        let mut namespaces = Vec::new();
        for target in targets {
            if is_std_target(target) {
                roots.push(target.clone());
            } else if (analysis.namespaces.iter()).any(|n| is_under(&n.name, target)) {
                namespaces.push(target.clone());
                roots.push(target.clone());
            } else if let Some(namespace) = namespace_of(&analysis, target) {
                namespaces.push(namespace.to_string());
                if *target == format!("{namespace}.main") {
                    programs.push(target.clone());
                } else {
                    named.push(target.clone());
                }
            } else {
                let known: BTreeSet<String> = (analysis.namespaces.iter())
                    .map(|n| n.name.clone())
                    .collect();
                let d = unknown_namespace(&project.name, target, &known, &analysis.file_namespaces);
                report(&session.sources, &[d]);
                return ExitCode::FAILURE;
            }
        }
        project_namespaces = (analysis.namespaces.iter())
            .map(|n| n.name.clone())
            .collect();
        let load = if targets.is_empty() {
            Target::Everything
        } else {
            Target::Subtrees(namespaces)
        };
        match session.load_analysis(&project.name, analysis, &load) {
            Ok(_) => {
                let reported = std::mem::take(&mut session.warnings);
                report(&session.sources, &reported);
            }
            Err(diagnostics) => {
                loaded = false;
                report(&session.sources, &diagnostics);
                // Errors in declarations leave the rest checked, and
                // audited; anything else (a bad project) leaves nothing.
                if session.elab.failed_decls().is_empty() {
                    return ExitCode::FAILURE;
                }
            }
        }
        session.elab.leave_namespace();
    }
    // The library's files load as programs need them: for its theorems, those
    // that declare one asked about, with all that they need. What proves a
    // definition may be in any file, so coverage takes every one.
    if let Err(code) = all_in_library(&mut session, &roots) {
        return code;
    }
    for root in roots.iter().filter(|r| is_std_target(r)) {
        let mut library = session.elab.load_libraries_under(root);
        // Some theorems are made only when a file asks for them (a time's), and
        // that may be another than the one that declares what they are about.
        if library.is_ok()
            && (in_library(&session, root) || session.elab.library_may_time(root))
            && (args.coverage
                || audit::theorems(&session.elab.ev(), &|path| is_under(path, root)).is_empty())
        {
            library = session.elab.load_all_libraries();
        }
        if let Err(diagnostics) = library {
            report(&session.sources, &diagnostics);
            return ExitCode::FAILURE;
        }
        if !in_library(&session, root) {
            return not_in_library(&session, root);
        }
    }
    let options = audit::Options {
        allowed: allowed_or_default(allowed),
        search,
    };
    if args.coverage {
        let code = print_coverage(&session, &roots, args);
        discard(session);
        return code;
    }
    // Only programs named: no theorem was asked about.
    let audits = if roots.is_empty() && named.is_empty() && !programs.is_empty() {
        Vec::new()
    } else {
        match audit_loaded(&mut session, &roots, &named, false, &options) {
            Ok(audits) => audits,
            Err(code) => return code,
        }
    };
    let mut trusts = Vec::new();
    for main in &programs {
        match trust_of(&mut session, main) {
            TrustFound::Listed(program) => trusts.push(program),
            TrustFound::NotRun(why) => {
                eprintln!("error: what `{main}` trusts can't be listed: {why}");
                return ExitCode::FAILURE;
            }
            TrustFound::NoMain => {
                eprintln!("error: there's no `{main}`");
                return ExitCode::FAILURE;
            }
        }
    }
    let mut unlisted = Vec::new();
    let own_roots: Vec<String> = (roots.iter())
        .filter(|r| !is_std_target(r))
        .cloned()
        .collect();
    if !std_only && (targets.is_empty() || !own_roots.is_empty()) {
        let asked = (!targets.is_empty()).then_some(own_roots.as_slice());
        let (listed, several) = trust_in_project(&mut session, asked, &project_namespaces);
        for program in listed {
            if !trusts.iter().any(|t: &ProgramTrust| t.main == program.main) {
                trusts.push(program);
            }
        }
        unlisted = several;
    }
    let errors = session.errors().has.len().max(usize::from(!loaded));
    let mut share = CacheShare::default();
    share.add(&session);
    discard(session);
    let found = Audited {
        audits: &audits,
        trusts: &trusts,
        unlisted: &unlisted,
        errors,
        share,
    };
    print_audit(&found, &options.allowed, args)
}

/// For `audit FILE [NAME...]` where the file (or every file) is a source
/// file of one project and starts with a `namespace` line: the project's
/// folder and the targets to audit in it, the file's namespace, or the
/// theorems `NAME...` as full names. `None` for files on their own, or in
/// a project but with no namespace (file mode, whose error says what to
/// do).
fn project_audit_targets(
    targets: &[String],
    flag: Option<&Path>,
) -> Result<Option<(PathBuf, Vec<String>)>, ExitCode> {
    let files: Vec<&String> = targets.iter().filter(|t| is_file_target(t)).collect();
    // Misuse is reported by the file mode below.
    if files.is_empty()
        || !is_file_target(&targets[0])
        || (files.len() > 1 && files.len() < targets.len())
    {
        return Ok(None);
    }
    let mut dir: Option<PathBuf> = None;
    let mut namespaces: Vec<String> = Vec::new();
    for file in &files {
        match project_of_file(Path::new(file.as_str()), flag) {
            Ok(Some((found, _, Some(namespace)))) if dir.as_ref().is_none_or(|d| *d == found) => {
                dir = Some(found);
                if !namespaces.contains(&namespace) {
                    namespaces.push(namespace);
                }
            }
            Ok(_) => return Ok(None),
            Err(message) => {
                eprintln!("error: {message}");
                return Err(ExitCode::FAILURE);
            }
        }
    }
    let Some(dir) = dir else { return Ok(None) };
    let names = &targets[1..];
    let audited = if names.is_empty() || files.len() > 1 {
        namespaces
    } else {
        let namespace = &namespaces[0];
        (names.iter())
            .map(|n| {
                if n.starts_with(&format!("{namespace}.")) {
                    n.clone()
                } else {
                    format!("{namespace}.{n}")
                }
            })
            .collect()
    };
    Ok(Some((dir, audited)))
}

/// `audit --coverage` (SW-5447): prints which definitions under `roots` are
/// proved, tested or untouched, as text or JSON.
fn print_coverage(session: &Session, roots: &[String], args: &AuditArgs) -> ExitCode {
    let report = session.def_coverage(roots);
    if args.json {
        println!("{}", with_ok(&report, true));
        return ExitCode::SUCCESS;
    }
    for d in &report.definitions {
        println!("{:<9} {} ({}:{})", d.level.name(), d.name, d.file, d.line);
    }
    if !report.definitions.is_empty() {
        println!();
    }
    for c in report.namespaces.iter().chain([&report.total]) {
        println!(
            "{}: {} proved, {} tested, {} untouched",
            c.namespace, c.proved, c.tested, c.untouched
        );
    }
    ExitCode::SUCCESS
}

/// The allowlist given, or the default.
fn allowed_or_default(allowed: Option<Vec<String>>) -> BTreeSet<String> {
    use stitchwort_driver::audit::DEFAULT_ALLOWED;
    allowed
        .unwrap_or_else(|| DEFAULT_ALLOWED.iter().map(|a| a.to_string()).collect())
        .into_iter()
        .collect()
}

/// Whether the library has `root` or something under it, in its list of names
/// or loaded: what is made with a declaration is in no list.
fn in_library(session: &Session, root: &str) -> bool {
    let ev = session.elab.ev();
    session.elab.library_has(root) || (ev.env.def_ids()).any(|id| is_under(ev.def(id).path(), root))
}

/// Whether the library has each of `roots` that is of it, asked before all of
/// it is loaded for the others, which takes minutes. The error is printed.
fn all_in_library(session: &mut Session, roots: &[String]) -> Result<(), ExitCode> {
    for root in roots.iter().filter(|root| is_std_target(root)) {
        if let Err(diagnostics) = session.elab.load_libraries_under(root) {
            report(&session.sources, &diagnostics);
            return Err(ExitCode::FAILURE);
        }
        if !in_library(session, root) && !session.elab.library_may_time(root) {
            return Err(not_in_library(session, root));
        }
    }
    Ok(())
}

fn not_in_library(session: &Session, root: &str) -> ExitCode {
    eprintln!("error: there's no `{root}` in the standard library");
    note_nearest(session.elab.nearest_library_name(root), root);
    ExitCode::FAILURE
}

/// The note under the error that there's no `name`: what it may have been meant
/// for, if anything.
fn note_nearest(nearest: Option<String>, name: &str) {
    if let Some(near) = nearest {
        eprintln!("  note: did you mean `{near}`?");
    } else if name.contains(char::is_whitespace) {
        eprintln!("  note: give each name as an argument of its own");
    }
}

/// Audits the theorems of a loaded session: those under `roots` and those
/// `named` (each must be found), or with neither, every one outside the
/// library. In a file, a name is as written in it (`foo`, not `Main.foo`).
fn audit_loaded(
    session: &mut Session,
    roots: &[String],
    named: &[String],
    file: bool,
    options: &stitchwort_driver::audit::Options,
) -> Result<Vec<stitchwort_driver::audit::TheoremAudit>, ExitCode> {
    let matches =
        |path: &str, name: &str| path == name || (file && path.ends_with(&format!(".{name}")));
    let everything = roots.is_empty() && named.is_empty();
    let keep = |path: &str| {
        if everything {
            return !path.starts_with("Std.");
        }
        roots.iter().any(|r| is_under(path, r)) || named.iter().any(|n| matches(path, n))
    };
    let selected = stitchwort_driver::audit::theorems(&session.elab.ev(), &keep);
    // Those with no definition to audit get a verdict too.
    let without = session.audit_failed(&keep);
    for name in named {
        if !selected.iter().any(|(_, p)| matches(p, name))
            && !without.iter().any(|a| matches(&a.name, name))
        {
            eprintln!("error: there's no theorem `{name}`");
            let g = session.elab.ev();
            let theorems = (g.env.def_ids())
                .map(|id| g.def(id))
                .filter(|def| def.theorem() && !def.path().starts_with("Std."))
                .map(|def| if file { def.name() } else { def.path() }.to_string())
                .filter(|theorem| !theorem.contains('%'));
            note_nearest(
                stitchwort_elab::project::nearest_theorem(theorems, name),
                name,
            );
            return Err(ExitCode::FAILURE);
        }
    }
    // In a file, theorems are shown by the names written in it.
    let selected: Vec<_> = if file {
        let g = &session.elab.ev();
        (selected.into_iter())
            .map(|(id, _)| (id, g.def(id).name().to_string()))
            .collect()
    } else {
        selected
    };
    let mut audits = session.audit(&selected, options);
    // Unless they were audited (a failed definition that exists).
    for failed in without {
        if !audits.iter().any(|a| a.name == failed.name) {
            audits.push(failed);
        }
    }
    // A lane audits every namespace it touched, and some (an AoC day's
    // program namespace, say) have no theorems: say so and carry on, so the
    // namespaces that do have theorems are still audited. A namespace the
    // project doesn't have is an error before this (`E-NAMESPACE-UNKNOWN`).
    for root in roots {
        if !audits.iter().any(|a| is_under(&a.name, root)) {
            eprintln!("note: no theorems in `{root}`");
        }
    }
    Ok(audits)
}

/// What an audit found.
struct Audited<'a> {
    audits: &'a [stitchwort_driver::audit::TheoremAudit],
    trusts: &'a [ProgramTrust],
    /// The `main`s whose trust isn't listed because there are several.
    unlisted: &'a [String],
    /// How many errors there are in what was loaded.
    errors: usize,
    share: CacheShare,
}

/// Prints `audit`'s findings, as text or JSON, and gives its exit status.
fn print_audit(found: &Audited, allowed: &BTreeSet<String>, args: &AuditArgs) -> ExitCode {
    use stitchwort_driver::audit;
    let Audited {
        audits,
        trusts,
        unlisted,
        errors,
        ref share,
    } = *found;
    // The counts cover every audited declaration, generated ones included;
    // only the number before the colon is the theorems written in source.
    let failed = audits
        .iter()
        .filter(|a| a.worst() == Some(audit::Severity::Fail))
        .count();
    let warned = audits
        .iter()
        .filter(|a| a.worst() == Some(audit::Severity::Warn))
        .count();
    let ok = failed == 0 && errors == 0 && (!args.strict || warned == 0);
    let written: Vec<_> = audits.iter().filter(|a| !a.generated).collect();
    let generated = audits.len() - written.len();
    let total = written.len();
    let assuming = audits
        .iter()
        .filter(|a| a.status == audit::Status::Assuming)
        .count();
    let unchecked = audits
        .iter()
        .filter(|a| a.status == audit::Status::Unfinished)
        .count();
    let unsearched = audits.iter().filter(|a| a.unsearched()).count();
    if args.json {
        let json = serde_json::json!({
            "version": 2,
            "ok": ok,
            "strict": args.strict,
            "allowed_axioms": allowed,
            "searched": !args.no_search,
            "from_cache": share.json(0),
            "checked": share.json(1),
            "theorems": audits,
            "unlisted_programs": unlisted,
            "trust": trusts.iter().map(|ProgramTrust { main, file, trust, .. }| serde_json::json!({
                "program": main,
                "file": file,
                "partial": trust.partial,
                "operations": trust.operations,
                "unnamed": trust.unnamed,
                "natives": trust.natives,
                "meanings": trust.meanings,
            })).collect::<Vec<_>>(),
            "summary": {
                "theorems": total,
                "generated": generated,
                "failed": failed,
                "warned": warned,
                "passed": audits.len() - failed - warned,
                "assuming": assuming,
                "unfinished": unchecked,
                "unsearched": unsearched,
                "errors": errors,
            },
        });
        println!("{json}");
        return exit(ok);
    }
    for a in audits {
        let mark = match a.worst() {
            Some(audit::Severity::Fail) => "✗",
            Some(audit::Severity::Warn) => "!",
            None if args.verbose || !a.meanings.is_empty() => "✓",
            None => continue,
        };
        println!("{mark} {}", a.name);
        // Shown without `--verbose`: a proof that rests on a meaning is
        // about the database only as far as the meaning fits its text.
        for meaning in &a.meanings {
            println!("    {}", meaning.line());
        }
        for finding in &a.findings {
            let kind = match finding.severity {
                audit::Severity::Fail => "fail",
                audit::Severity::Warn => "warn",
            };
            println!("    {kind}: {}", finding.message);
        }
        if args.verbose {
            if a.status == audit::Status::Checked {
                let axioms = if a.axioms.is_empty() {
                    "none".to_string()
                } else {
                    a.axioms.join(", ")
                };
                println!("    axioms: {axioms}");
            }
            if let Some(search) = &a.search {
                println!("    search: {}", search.line);
                if let Some(witness) = &search.witness {
                    println!("    witness: {witness}");
                }
            }
        }
    }
    for ProgramTrust {
        main,
        file,
        in_project,
        trust,
    } in trusts
    {
        if *in_project {
            println!("{main}:");
        } else if trusts.len() > 1 {
            println!("{file}:");
        }
        print!(
            "{}",
            if args.trust {
                trust.detail()
            } else {
                trust.summary()
            }
        );
    }
    let s = if total == 1 { "" } else { "s" };
    let separated = if generated > 0 {
        let lemma = if generated == 1 { "lemma" } else { "lemmas" };
        format!(" and {generated} generated {lemma}")
    } else {
        String::new()
    };
    let strict = if args.strict && warned > 0 {
        " (--strict: warnings fail)"
    } else {
        ""
    };
    // Relying on a declaration with an error (its stand-in, D3527) is said
    // apart from relying on an open goal.
    let on_errors = (audits.iter())
        .filter(|a| a.status == audit::Status::Assuming)
        .filter(|a| !a.open_goals.is_empty() && a.open_goals.iter().all(|g| g.is_error()))
        .count();
    let mut parts = Vec::new();
    if assuming > on_errors {
        parts.push(format!("{} rely on open goals", assuming - on_errors));
    }
    if on_errors > 0 {
        parts.push(format!("{on_errors} rely on errors"));
    }
    if unchecked > 0 {
        parts.push(format!("{unchecked} not checked"));
    }
    if unsearched > 0 {
        let names = match (args.verbose, unsearched) {
            (true, _) => "",
            (false, 1) => ": `--verbose` names it",
            (false, _) => ": `--verbose` names them",
        };
        parts.push(format!("{unsearched} not searched{names}"));
    }
    let goals = match parts.is_empty() {
        true => String::new(),
        false => format!(" ({})", parts.join(", ")),
    };
    let in_project = match errors {
        0 => String::new(),
        1 => " (1 error in the project)".to_string(),
        n => format!(" ({n} errors in the project)"),
    };
    println!(
        "audited {total} theorem{s}{separated}: {failed} failed, {warned} with \
         warnings{strict}, {} passed{goals}{in_project}",
        audits.len() - failed - warned
    );
    // On the error stream: the report is the same whatever was cached.
    if let Some(line) = share.line() {
        eprintln!("{line}");
    }
    exit(ok)
}

/// `fmt`: formats files or folders in place (`-` is standard input and
/// output), or with no files the project's sources.
#[inline(never)]
fn fmt_command(files: &[PathBuf], check: bool, project: Option<&Path>) -> ExitCode {
    let mut paths = Vec::new();
    let mut stdin = false;
    let mut skipped = Vec::new();
    let mut failure = false;
    if files.is_empty() {
        let Some(project) = locate_project(project, "format", "fmt hello.sw") else {
            return ExitCode::FAILURE;
        };
        let mut sources = SourceMap::new();
        match project_sources(&project.files, &project.name, &mut sources) {
            Ok(found) => {
                paths.extend(found.into_iter().map(|(path, _)| project.dir.join(path)));
            }
            Err(diagnostics) => {
                report(&sources, &diagnostics);
                return ExitCode::from(2);
            }
        }
    } else {
        for file in files {
            if file == Path::new("-") {
                stdin = true;
            } else if file.is_dir() {
                let found = sw_files_in(file);
                if found.is_empty() {
                    eprintln!("error: there's no .sw file in {}", file.display());
                    failure = true;
                }
                for path in found {
                    if deliberately_unformatted(&path) {
                        skipped.push(path);
                    } else {
                        paths.push(path);
                    }
                }
            } else if check && deliberately_unformatted(file) {
                // Named, but --check only reports: a caller (the pre-commit
                // hook) passes whatever is staged. Formatting a named file
                // in place is still done, since the user asked for that.
                skipped.push(file.clone());
            } else {
                paths.push(file.clone());
            }
        }
    }

    let mut would_change = false;
    if stdin {
        let mut text = String::new();
        if let Err(err) = std::io::stdin().read_to_string(&mut text) {
            eprintln!("error: can't read standard input: {err}");
            return ExitCode::from(2);
        }
        let mut sources = SourceMap::new();
        let id = sources.add("-", text.clone());
        match stitchwort_fmt::format_in(id, &text) {
            Ok(formatted) => {
                // Always the whole text, changed or not: an editor replaces
                // its buffer with what this prints.
                would_change |= formatted != text;
                if !check {
                    print!("{formatted}");
                }
            }
            Err(FmtError::Refused(diagnostics)) => {
                report(&sources, &diagnostics);
                failure = true;
            }
            Err(FmtError::Internal(message)) => {
                eprintln!("error: formatter bug in -: {message} (file left unchanged)");
                failure = true;
            }
        }
    }

    for path in &paths {
        failure |= !format_file(path, check, &mut would_change);
    }

    if !skipped.is_empty() {
        eprintln!(
            "{} file{} skipped as deliberately unformatted",
            skipped.len(),
            if skipped.len() == 1 { "" } else { "s" }
        );
        for path in &skipped {
            eprintln!("{}", path.display());
        }
    }

    if failure {
        ExitCode::from(2)
    } else if check && would_change {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

/// Every `.sw` file under `dir`, recursively, sorted by path. Hidden and
/// symlinked folders below `dir` are skipped; `dir` itself is walked even
/// when its name starts with a dot.
fn sw_files_in(dir: &Path) -> Vec<PathBuf> {
    fn walk(dir: &Path, found: &mut Vec<PathBuf>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let Ok(file_type) = entry.file_type() else {
                continue;
            };
            let path = entry.path();
            if file_type.is_dir() {
                if !entry.file_name().to_string_lossy().starts_with('.') {
                    walk(&path, found);
                }
            } else if file_type.is_file()
                && path.extension().is_some_and(|extension| extension == "sw")
            {
                found.push(path);
            }
        }
    }
    let mut found = Vec::new();
    walk(dir, &mut found);
    found.sort();
    found
}

/// Whether `path` is one the repository keeps as written (D1019): its path
/// relative to the nearest enclosing directory that has a `.git` (a file or a
/// folder, found by walking up from the file) is under an entry of
/// [`stitchwort_fmt::DELIBERATELY_UNFORMATTED`]. A file outside a repository
/// is never skipped.
fn deliberately_unformatted(path: &Path) -> bool {
    let Ok(absolute) = std::fs::canonicalize(path) else {
        return false;
    };
    let Some(root) = absolute
        .ancestors()
        .skip(1)
        .find(|dir| dir.join(".git").exists())
    else {
        return false;
    };
    let Ok(relative) = absolute.strip_prefix(root) else {
        return false;
    };
    let relative = relative
        .to_string_lossy()
        .replace(std::path::MAIN_SEPARATOR, "/");
    stitchwort_fmt::DELIBERATELY_UNFORMATTED
        .iter()
        .any(|excluded| relative.starts_with(excluded))
}

/// Formats `path` in place, unless `check`; prints it if it changed. Returns
/// whether the file was formatted (or, with `check`, would be).
fn format_file(path: &Path, check: bool, would_change: &mut bool) -> bool {
    let text = match std::fs::read_to_string(path) {
        Ok(text) => text,
        Err(err) => {
            eprintln!("error: can't read {}: {err}", path.display());
            return false;
        }
    };
    let mut sources = SourceMap::new();
    let id = sources.add(path.display().to_string(), text.clone());
    match stitchwort_fmt::format_in(id, &text) {
        Ok(formatted) => {
            if formatted == text {
                return true;
            }
            *would_change = true;
            if !check && let Err(err) = write_atomically(path, &formatted) {
                eprintln!("error: can't write {}: {err}", path.display());
                return false;
            }
            println!("{}", path.display());
            true
        }
        Err(FmtError::Refused(diagnostics)) => {
            report(&sources, &diagnostics);
            false
        }
        Err(FmtError::Internal(message)) => {
            eprintln!(
                "error: formatter bug in {}: {message} (file left unchanged)",
                path.display()
            );
            false
        }
    }
}

/// Writes `text` to a temporary file beside `path` and renames it over
/// `path`, so an interrupted write leaves the old file whole. The file keeps
/// its permissions.
fn write_atomically(path: &Path, text: &str) -> std::io::Result<()> {
    use std::sync::atomic::{AtomicU64, Ordering};
    static TEMPORARY: AtomicU64 = AtomicU64::new(0);

    let permissions = std::fs::metadata(path)?.permissions();
    let directory = path.parent().unwrap_or(Path::new("."));
    let name = path.file_name().map_or_else(
        || "file".to_string(),
        |name| name.to_string_lossy().into_owned(),
    );
    let number = TEMPORARY.fetch_add(1, Ordering::Relaxed);
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |duration| duration.as_nanos());
    let name = if name.len() > 200 {
        format!(".sw-{}-{nanos}-{number}.tmp", std::process::id())
    } else {
        format!(".{name}.{}-{nanos}-{number}.tmp", std::process::id())
    };
    let temporary = directory.join(name);
    let result = (|| {
        let mut file = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&temporary)?;
        file.write_all(text.as_bytes())?;
        file.set_permissions(permissions)?;
        file.sync_all()?;
        std::fs::rename(&temporary, path)
    })();
    if result.is_err() {
        let _ = std::fs::remove_file(&temporary);
    }
    result
}

/// Which runner `run` uses for `main`.
#[derive(Clone, Copy)]
enum Runner {
    /// The machine of `stitchwort-rt`.
    Machine,
    /// The reference evaluator.
    Reference,
    /// Native code: `main` and everything it reaches compiled, or the run
    /// refused (docs/proposals/native-only.md, NO5); `verbose` says what
    /// happened on standard error, and `trace` counts references through
    /// the runtime for the allocation trace.
    #[cfg_attr(not(feature = "native"), allow(dead_code))]
    Native { verbose: bool, trace: bool },
    /// [`Runner::Native`] where the program compiles to native code and the
    /// native stack can be reserved, else the whole program on
    /// [`Runner::Machine`] with one warning naming why (D3449; whole
    /// program, never per body).
    #[cfg_attr(not(feature = "native"), allow(dead_code))]
    NativeIfPossible { verbose: bool, trace: bool },
    /// The fast runtime, profiled; the report shows `top` rows.
    Profile { top: usize },
}

/// Where `run` keeps native code between runs (`stitchwort_native::code_cache`):
/// `native-code` in the cache directory `load_main` used, unless
/// `--no-cache`.
pub(crate) fn native_code_cache(
    target: &str,
    project: Option<&Path>,
    cache: &CacheArgs,
) -> Option<PathBuf> {
    let base = if is_file_target(target) {
        PathBuf::from(".")
    } else {
        locate_project(project, "run", "run hello.sw")?.dir
    };
    native_code_path(cache, &base)
}

/// The native code cache file for the project (or folder) at `base`, as
/// `run`, `build --native` and `test --native` all share it; `None` under
/// `--no-cache`.
pub(crate) fn native_code_path(cache: &CacheArgs, base: &Path) -> Option<PathBuf> {
    cache_dir(cache, base).map(|dir| dir.join("native-code"))
}

/// The native code cache in `path` for this build of the compiler. A file
/// that can't be read, or is another build's, gives an empty cache.
#[cfg(feature = "native")]
pub(crate) fn open_native_cache(
    path: Option<&Path>,
) -> Option<stitchwort_native::code_cache::CodeCache> {
    path.map(|path| {
        stitchwort_native::code_cache::CodeCache::open(
            path.to_path_buf(),
            stitchwort_driver::driver::FINGERPRINT,
        )
    })
}

/// Writes `cache` back. A cache that can't be written costs the next run
/// the compiling.
#[cfg(feature = "native")]
pub(crate) fn save_native_cache(cache: Option<&stitchwort_native::code_cache::CodeCache>) {
    if let Some(cache) = cache {
        let _ = cache.save();
    }
}

fn run_main(
    session: &mut Session,
    main: &Main,
    runner: Runner,
    native_cache: Option<&Path>,
) -> ExitCode {
    #[cfg(not(feature = "native"))]
    let _ = native_cache;
    let mut runner = runner;
    #[cfg(feature = "native")]
    let mut native = None;
    #[cfg(feature = "native")]
    match runner {
        Runner::Native { verbose, trace } => {
            match compile_native(session, main, verbose, trace, native_cache) {
                Ok(compiled) => native = Some(compiled),
                Err(CompileNativeError::Reported(code)) => return code,
                Err(CompileNativeError::Refused(why)) => {
                    report_native_refusal(&why);
                    return ExitCode::FAILURE;
                }
            }
        }
        Runner::NativeIfPossible { verbose, trace } => {
            let refused = NATIVE_STACK_REFUSED
                .get()
                .map(|e| vec![format!("can't reserve a stack for native code: {e}")]);
            let compiled = match refused {
                Some(why) => Err(CompileNativeError::Refused(why)),
                None => compile_native(session, main, verbose, trace, native_cache),
            };
            match compiled {
                Ok(compiled) => {
                    native = Some(compiled);
                    runner = Runner::Native { verbose, trace };
                }
                Err(CompileNativeError::Reported(code)) => return code,
                Err(CompileNativeError::Refused(why)) => {
                    warn_machine_fallback(
                        "running on the machine, not as native code",
                        &why,
                        verbose,
                    );
                    runner = Runner::Machine;
                }
            }
        }
        _ => {}
    }
    #[cfg(not(feature = "native"))]
    if let Runner::NativeIfPossible { verbose, .. } = runner {
        warn_machine_fallback(
            "running on the machine, not as native code",
            &["this `stitchwort` was built without the `native` feature".into()],
            verbose,
        );
        runner = Runner::Machine;
    }
    let mut input = std::io::stdin().lock();
    // On Unix a signal that ends the run flushes what's printed so far
    // (`catch_signals`, SW-1635).
    #[cfg(unix)]
    let mut output = stitchwort_host::terminal::ProgramOutput;
    #[cfg(not(unix))]
    let mut output = std::io::BufWriter::new(std::io::stdout().lock());
    #[cfg(unix)]
    let (mut terminal, restore) = (
        stitchwort_host::terminal::UnixTerminal,
        stitchwort_host::terminal::Restore,
    );
    #[cfg(not(unix))]
    let (mut terminal, restore) = (stitchwort_cli::run::NoTerminal, ());
    let result = match runner {
        Runner::Reference => session.run_main_on(main, &mut input, &mut output, &mut terminal),
        Runner::Machine => session.run_main_fast_on(main, &mut input, &mut output, &mut terminal),
        Runner::Profile { top } => {
            run_main_profiled(session, main, top, &mut input, &mut output, &mut terminal)
        }
        #[cfg(feature = "native")]
        Runner::Native { verbose, .. } => run_main_native(
            native.expect("compiled for `run --native`"),
            verbose,
            &mut input,
            &mut output,
            &mut terminal,
        ),
        #[cfg(not(feature = "native"))]
        Runner::Native { .. } => {
            unreachable!("`run --native` is refused without the `native` feature")
        }
        Runner::NativeIfPossible { .. } => {
            unreachable!("a plain `run` settles on one runner first")
        }
    };
    // Out of keys mode before an error is shown, so it's on the normal
    // screen.
    drop(restore);
    match result {
        Ok(()) => ExitCode::SUCCESS,
        // `main` returned an `ExitStatus`.
        Err(stitchwort_cli::run::RunError::Exit(code)) => ExitCode::from(code),
        // `main` failed and nothing handled it (D1048): not a runtime error.
        Err(stitchwort_cli::run::RunError::Failed(msg)) => {
            eprintln!("error: {msg}");
            ExitCode::FAILURE
        }
        Err(stitchwort_cli::run::RunError::Unreachable { at }) => {
            report_unreachable(session, at.as_deref(), main)
        }
        Err(err) => {
            report(&session.sources, &[err.diagnostic(main)]);
            ExitCode::from(2)
        }
    }
}

/// Reports a run of `main` that stopped at code with nothing to run, in the
/// body of global `at`: a `?` standing for data, which fails the run with
/// status 1 (D3777), or else an internal error.
fn report_unreachable(session: &Session, at: Option<&str>, main: &Main) -> ExitCode {
    let diagnostic = session.unreachable_diagnostic(at, main);
    let internal = diagnostic.code == "E-INTERNAL";
    report(&session.sources, &[diagnostic]);
    if internal {
        ExitCode::from(2)
    } else {
        ExitCode::FAILURE
    }
}

/// `run --profile`: `main` on the fast runtime, profiled, with the profile on
/// standard error after the run, or when a signal ends it.
fn run_main_profiled(
    session: &Session,
    main: &Main,
    top: usize,
    input: &mut impl std::io::BufRead,
    output: &mut impl std::io::Write,
    terminal: &mut dyn stitchwort_cli::run::Terminal,
) -> Result<(), stitchwort_cli::run::RunError> {
    let every = std::time::Duration::from_millis(1);
    let sampling = stitchwort_rt::profile::Sampling::Every(every);
    let (result, profile) =
        session.run_main_fast_profiling_on(main, sampling, input, output, terminal, |profile| {
            #[cfg(unix)]
            {
                let profile = profile.clone();
                stitchwort_host::terminal::on_signal(move || {
                    eprint!("{}", profile.report(top));
                });
            }
            #[cfg(not(unix))]
            let _ = profile;
        });
    if let Some(profile) = profile {
        eprint!("{}", profile.report(top));
    }
    result
}

/// `main` compiled for `run --native`: the code (with its image), and the
/// stack the run reserves.
#[cfg(feature = "native")]
struct CompiledNative {
    islands: stitchwort_native::n1::Islands,
    limits: stitchwort_rt::Limits,
    stack: usize,
}

/// Why [`compile_native`] gave no code.
#[cfg(feature = "native")]
enum CompileNativeError {
    /// Lowering failed and the error is already reported: the exit status.
    Reported(ExitCode),
    /// Native code refuses the program: the message and its notes.
    Refused(Vec<String>),
}

/// Warns, once, that the whole program runs on the machine because native
/// code can't run it (`doing` says which: a run or a build). `why` is the refusal's message, then its notes, which
/// only `verbose` shows.
fn warn_machine_fallback(doing: &str, why: &[String], verbose: bool) {
    let first = why.first().map_or("", String::as_str);
    if verbose {
        eprintln!("warning: {doing}: {first}");
        for note in why.iter().skip(1) {
            eprintln!("  note: {note}");
        }
    } else {
        eprintln!("warning: {doing}: {first} (--verbose says more)");
    }
}

/// Compiles `main` and every body it reaches to native code for `run
/// --native` (docs/proposals/native-only.md, NO5), or says why it can't, as
/// `build --native` would. The caller decides whether that is an error
/// (`--native`) or a fall back to the machine (a plain run).
#[cfg(feature = "native")]
fn compile_native(
    session: &Session,
    main: &Main,
    verbose: bool,
    trace: bool,
    cache: Option<&Path>,
) -> Result<CompiledNative, CompileNativeError> {
    let program = session.lower_fast(main).map_err(|err| {
        report(&session.sources, &[err.diagnostic(main)]);
        CompileNativeError::Reported(ExitCode::from(2))
    })?;
    let limits = stitchwort_rt::Limits::from_core(session.elab.options.limits);
    let image = stitchwort_rt::code::compile(&program);
    let options = stitchwort_native::n1::Options {
        trace_refcounts: trace,
        count_bodies: false,
        pc_map: false,
        number_words: false,
    };
    let mut cache = open_native_cache(cache);
    let compiled =
        stitchwort_native::n1::compile_cached(&program, image, &[], options, cache.as_mut());
    save_native_cache(cache.as_ref());
    let compiled = compiled.and_then(|islands| {
        let limits = limits.for_native(islands.max_frame);
        let stack = stitchwort_native::n1::stack_for(
            limits.frames as u64,
            islands.max_frame,
            &islands.widest,
        )?;
        Ok((islands, limits, stack))
    });
    let (islands, limits, stack) = compiled.map_err(CompileNativeError::Refused)?;
    // The thread's stack is the cap, so whatever the run sizes fits.
    debug_assert!(stack <= stitchwort_host::NATIVE_STACK);
    if verbose {
        eprintln!("{}", islands.note());
    }
    Ok(CompiledNative {
        islands,
        limits,
        stack,
    })
}

/// Why `main` can't be compiled to native code (`stitchwort_native`'s
/// message, then its notes), as an error.
fn report_native_refusal(why: &[String]) {
    let mut lines = why.iter();
    if let Some(message) = lines.next() {
        eprintln!("error: {message}");
    }
    for note in lines {
        eprintln!("  note: {note}");
    }
}

/// `run --native`: `main` as native code, compiled by [`compile_native`],
/// with the runner on the native executor and the machine running nothing.
#[cfg(feature = "native")]
fn run_main_native(
    native: CompiledNative,
    verbose: bool,
    input: &mut impl std::io::BufRead,
    output: &mut impl std::io::Write,
    terminal: &mut dyn stitchwort_cli::run::Terminal,
) -> Result<(), stitchwort_cli::run::RunError> {
    let CompiledNative {
        islands,
        limits,
        stack,
    } = native;
    let executed_before = stitchwort_rt::machine::instructions_executed();
    // `run --native` runs on a thread whose stack is
    // `stitchwort_host::NATIVE_STACK` (`main`), and `stack` is at most that
    // (`compile_native`'s assertion); the runtime checks it against the
    // thread's real stack in any case.
    let result =
        stitchwort_rt::run_main_native(Box::new(islands), limits, stack, input, output, terminal);
    if verbose {
        eprintln!(
            "native: the machine executed {} instructions",
            stitchwort_rt::machine::instructions_executed() - executed_before
        );
    }
    result
}

/// `run --js`: writes `main` and a runner as JavaScript to a temporary
/// directory and runs it with Node, which inherits standard input, output
/// and error.
fn run_main_js(session: &mut Session, main: Main) -> ExitCode {
    use stitchwort_js::run::{EXIT_FAIL, EXIT_IO, EXIT_RESOURCE, EXIT_STATUS, EXIT_UNREACHABLE};
    let program = match session.extract_program(&main) {
        Ok(program) => program,
        Err(diagnostic) => {
            report(&session.sources, &[diagnostic]);
            return ExitCode::FAILURE;
        }
    };
    let written = TempDir::new().and_then(|dir| {
        let [module, launcher, error_file] =
            stitchwort_js::run::FILE_NAMES.map(|name| dir.path.join(name));
        std::fs::write(module, &program.module)?;
        std::fs::write(&launcher, &program.launcher)?;
        Ok((dir, launcher, error_file))
    });
    let (dir, launcher, error_file) = match written {
        Ok(written) => written,
        Err(err) => {
            eprintln!("error: can't write the JavaScript program: {err}");
            return ExitCode::FAILURE;
        }
    };
    let mut node = std::process::Command::new("node");
    node.arg(&launcher);
    // Kept until Node has ended. Without it the run is as good, but for
    // outliving a `stitchwort` that is killed.
    #[cfg(unix)]
    let _tie = stitchwort_cli::node_wait::tie(&mut node).ok();
    #[cfg(unix)]
    if !dir.keep {
        stitchwort_cli::node_wait::leave_folder(&mut node, &dir.path);
    }
    #[cfg(unix)]
    stitchwort_cli::node_wait::pass_on_ignored_signals(&mut node);
    node.arg(&error_file).args(stitchwort_rt::host::args());
    let status = match node.spawn().and_then(|mut node| {
        #[cfg(unix)]
        stitchwort_cli::node_wait::set_node(node.id());
        node.wait()
    }) {
        Ok(status) => status,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            eprintln!(
                "error: `run --js` needs Node.js, but there's no `node` on the PATH (it's in the nix dev shell)"
            );
            return ExitCode::FAILURE;
        }
        Err(err) => {
            eprintln!("error: can't start `node`: {err}");
            return ExitCode::FAILURE;
        }
    };
    let message = || {
        std::fs::read_to_string(&error_file)
            .unwrap_or_default()
            .trim()
            .to_string()
    };
    match status.code() {
        Some(0) => ExitCode::SUCCESS,
        Some(EXIT_RESOURCE) => {
            let diagnostic = Diagnostic::error(
                "E-RESOURCE",
                format!("ran out of resources: {} (in Node.js)", message()),
            )
            .with_label(main.span, "while running this program")
            .with_note(
                "this isn't a type error or a failed test: there's no answer within the limits",
            );
            report(&session.sources, &[diagnostic]);
            ExitCode::from(2)
        }
        Some(EXIT_FAIL) => {
            let msg = std::fs::read_to_string(&error_file).unwrap_or_default();
            eprintln!("error: {msg}");
            ExitCode::FAILURE
        }
        // `main` returned an `ExitStatus`: its number is in the error file.
        Some(EXIT_STATUS) => ExitCode::from(message().parse::<u8>().unwrap_or(2)),
        Some(EXIT_IO) => {
            report(&session.sources, &[Diagnostic::error("E-IO", message())]);
            ExitCode::from(2)
        }
        Some(EXIT_UNREACHABLE) => {
            let at = message();
            report_unreachable(session, (!at.is_empty()).then_some(at.as_str()), &main)
        }
        // Node has reported what went wrong.
        Some(_) => ExitCode::from(2),
        // Ended by a signal (Ctrl-C, after putting the terminal back): the
        // status a shell expects, as for a native run.
        #[cfg(unix)]
        None if std::os::unix::process::ExitStatusExt::signal(&status).is_some() => {
            ExitCode::from(128u8.wrapping_add(
                std::os::unix::process::ExitStatusExt::signal(&status).unwrap_or(0) as u8,
            ))
        }
        None => {
            eprintln!("error: `node` was stopped by a signal ({status})");
            ExitCode::from(2)
        }
    }
}

/// A temporary directory made here, by its whole path, and removed when
/// dropped, or the directory `STITCHWORT_RUN_JS_DIR` names, kept.
struct TempDir {
    path: PathBuf,
    keep: bool,
}

impl TempDir {
    fn new() -> std::io::Result<TempDir> {
        // For looking at the generated program: it's written there, and kept.
        if let Some(dir) = std::env::var_os("STITCHWORT_RUN_JS_DIR") {
            let path = PathBuf::from(dir);
            std::fs::create_dir_all(&path)?;
            return Ok(TempDir { path, keep: true });
        }
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.subsec_nanos());
        let parent = std::env::temp_dir();
        std::fs::create_dir_all(&parent)?;
        let path = std::path::absolute(
            parent.join(format!("stitchwort-run-js-{}-{nanos}", std::process::id())),
        )?;
        // Not `create_dir_all`, which takes a directory that is there
        // already: it is removed at the end, so it must be this run's own.
        std::fs::create_dir(&path)?;
        Ok(TempDir { path, keep: false })
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        if !self.keep {
            let _ = std::fs::remove_dir_all(&self.path);
        }
    }
}

#[inline(never)]
fn eval(path: &Path, expr: &str, cache: &CacheArgs) -> ExitCode {
    let mut session = new_session(false);
    use_cache(&mut session, cache, Path::new("."));
    if !load_for_evaluation(&mut session, path) {
        return ExitCode::FAILURE;
    }
    match evaluate(&mut session, expr, false) {
        Ok(output) => {
            println!("{output}");
            ExitCode::SUCCESS
        }
        Err(diagnostic) => {
            report(&session.sources, &[diagnostic]);
            ExitCode::FAILURE
        }
    }
}

/// Loads `path` for `eval` and `repl`. A source file of a project (found
/// from the file's folder, as `check` and `test` find it) is loaded as its
/// namespace in the project, so its imports of other namespaces resolve, and
/// the namespace's names are imported for the expressions typed. Any other
/// file is loaded on its own.
fn load_for_evaluation(session: &mut Session, path: &Path) -> bool {
    let Ok(Some((dir, _, _))) = project_of_file(path, None) else {
        return load(session, path);
    };
    let Ok(text) = std::fs::read_to_string(path) else {
        return load(session, path);
    };
    let mut scratch = SourceMap::new();
    let id = scratch.add("<file>", text.as_str());
    let Ok(Some(line)) = parse_namespace_line(id, &text, session.elab.options.limits.stack) else {
        return load(session, path);
    };
    let namespace = line.path.text;
    // The file's own `import`s, which `check` gives its namespace: an
    // expression sees what the file sees, not only the namespace's own names
    // (SW-3735).
    let (module, _) =
        stitchwort_syntax::parse_module_recovering(id, &text, session.elab.options.limits.stack);
    let imports: String = (module.imports.iter())
        .filter_map(|import| text.get(import.span.range()))
        .map(str::trim)
        .collect::<Vec<_>>()
        .join("\n");
    let project = Project {
        name: project_name(&dir),
        files: DiskFiles { root: dir.clone() },
        dir,
    };
    let Some(config) = read_project_config(&project) else {
        return false;
    };
    let target = Target::Namespaces(vec![namespace.clone()]);
    match session.load_project_for(&project.files, &project.name, &target, Load::Everything) {
        Ok(_) => {
            let mut reported = std::mem::take(&mut session.warnings);
            let goals = goals_open(&reported);
            if open_goals_mode(config.open_goals) == stitchwort_cli::project::OpenGoals::Warn
                && goals > 0
            {
                // A project that allows open goals (a course's exercises)
                // would otherwise print a box for each one on every start.
                reported.retain(|d| d.severity != Severity::Goal);
                report(&session.sources, &reported);
                eprintln!(
                    "{}; `stitchwort goal` lists them",
                    open_goals_allowed(goals)
                );
            } else {
                report(&session.sources, &reported);
            }
        }
        Err(diagnostics) => {
            report(&session.sources, &diagnostics);
            return false;
        }
    }
    let diagnostics = session.add_imports("<input>", &format!("import {namespace} (..)"));
    if !diagnostics.is_empty() {
        report(&session.sources, &diagnostics);
    }
    // The file's imports, as `check` reads them: an expression may name what
    // the file imports, which `import {namespace} (..)` alone doesn't bring.
    if !imports.is_empty() {
        let diagnostics = session.add_imports("<input>", &imports);
        if !diagnostics.is_empty() {
            report(&session.sources, &diagnostics);
            return false;
        }
    }
    true
}

/// Evaluates `expr`, or with `type_only`, shows it with its type.
fn evaluate(session: &mut Session, expr: &str, type_only: bool) -> Result<String, Diagnostic> {
    let (value, ty) = evaluate_parts(session, expr, type_only)?;
    Ok(format!("{value}: {ty}"))
}

/// [`evaluate`], as the value (or the expression, with `type_only`) and the
/// type, for showing each in its own colour.
fn evaluate_parts(
    session: &mut Session,
    expr: &str,
    type_only: bool,
) -> Result<(String, String), Diagnostic> {
    let expr = expr.trim();
    let parsed = session.parse_expression("<input>", expr)?;
    if type_only {
        let (_, ty) =
            (session.elab.infer_expr_type_only(&parsed)).map_err(|d| session.naming_goals(d))?;
        return Ok((expr.to_string(), session.elab.show(&ty)));
    }
    let evaluated = (session.elab.evaluate_expr(&parsed)).map_err(|d| session.naming_goals(d))?;
    if let Some(note) = evaluated.note() {
        eprintln!("note: {note}");
    }
    Ok((evaluated.value, evaluated.ty))
}

/// How the REPL shows a result: plain, or with colour.
fn show_result(parts: (String, String), color: bool) -> String {
    if color {
        stitchwort_cli::repl_color::colour_result(&parts.0, &parts.1)
    } else {
        format!("{}: {}", parts.0, parts.1)
    }
}

/// Whether the REPL's own output, on stdout, is coloured: as
/// [`color_on_stderr`], by whether stdout is a terminal.
fn color_on_stdout() -> bool {
    let choice = match COLOR.load(std::sync::atomic::Ordering::Relaxed) {
        1 => ColorChoice::Always,
        2 => ColorChoice::Never,
        _ => ColorChoice::Auto,
    };
    let no_color = std::env::var("NO_COLOR").ok();
    let on = choice.enabled(std::io::stdout().is_terminal(), no_color.as_deref());
    if on {
        stitchwort_cli::theme::init();
    }
    on
}

/// The words a REPL line starts with when it is a declaration, not an
/// expression.
const DECLARATION_STARTS: [&str; 9] = [
    "def",
    "theorem",
    "type",
    "interface",
    "instance",
    "ability",
    "test",
    "export",
    "opaque",
];

/// Whether `input` begins a declaration: a keyword that starts one, or an
/// attribute (`@[…]`).
fn starts_declaration(input: &str) -> bool {
    input.starts_with("@[")
        || DECLARATION_STARTS.iter().any(|word| {
            input
                .strip_prefix(word)
                .is_some_and(|rest| rest.is_empty() || rest.starts_with(char::is_whitespace))
        })
}

/// Whether `text`, which doesn't parse, stops short: the parser got to the
/// end of what was typed and wanted more, so the REPL asks for another line.
fn needs_more_input(session: &mut Session, text: &str) -> bool {
    let id = session.sources.add("<input>", text);
    let (_, errors) =
        stitchwort_syntax::parse_module_recovering(id, text, session.elab.options.limits.stack);
    let end = text.trim_end().len() as u32;
    errors
        .first()
        .and_then(Diagnostic::primary_span)
        .is_some_and(|span| span.start >= end)
}

/// Reports what the REPL got wrong. A one-line input shows its errors as a
/// caret under the input and the message, with no box or file name; goals
/// and what spans more than the line are shown in full, as everywhere.
fn report_input(sources: &SourceMap, diagnostics: &[Diagnostic]) {
    let color = color_on_stderr();
    for diagnostic in diagnostics {
        match stitchwort_cli::render::render_compact(sources, diagnostic, color, REPL_PROMPT.len())
        {
            Some(compact) => eprint!("{compact}"),
            None => report(sources, std::slice::from_ref(diagnostic)),
        }
    }
}

const REPL_PROMPT: &str = "sw> ";

/// The REPL's `:help`.
const REPL_HELP: &str = "  expression         evaluate it and show its value and type
  :t expression      show its type, without evaluating it
  import Std (List)  bring a namespace's names into scope
  def, theorem, type, interface, instance, ability, test
                     declare it for the rest of the session; a declaration
                     that isn't finished asks for more lines (`...`), and a
                     blank line gives up. Declaring a name again replaces
                     it: definitions made earlier keep the one they used
  Tab                complete a name in scope, a member after a dot
                     (`[1, 2].` gives `length`, `map`, …; `xs.` by the type
                     of `xs`), a namespace after `import`, or a `:` command
  :help              this list
  :q                 quit";

#[inline(never)]
fn repl(path: Option<&Path>) -> ExitCode {
    let session = std::rc::Rc::new(std::cell::RefCell::new(new_session(false)));
    if let Some(path) = path
        && !load_for_evaluation(&mut session.borrow_mut(), path)
    {
        return ExitCode::FAILURE;
    }
    let color = color_on_stdout();
    let mut editor = match rustyline::Editor::<
        stitchwort_cli::repl_color::ReplHelper,
        rustyline::history::DefaultHistory,
    >::new()
    {
        Ok(mut editor) => {
            editor.set_helper(Some(stitchwort_cli::repl_color::ReplHelper {
                color,
                session: session.clone(),
            }));
            editor
        }
        Err(err) => {
            eprintln!("error: can't start the REPL: {err}");
            return ExitCode::FAILURE;
        }
    };
    println!(
        "Stitchwort {}. Enter an expression to evaluate it, or a declaration (`def`, `theorem`, `type`, …) to add it to the session; `import Std (List)` to use a namespace's names, `:t expr` for its type, `:help`, `:q` to quit.",
        env!("CARGO_PKG_VERSION")
    );

    loop {
        let line = match editor.readline(REPL_PROMPT) {
            Ok(line) => line,
            Err(ReadlineError::Interrupted | ReadlineError::Eof) => return ExitCode::SUCCESS,
            Err(err) => {
                eprintln!("error: {err}");
                return ExitCode::FAILURE;
            }
        };
        let mut input = line.trim().to_string();
        if input.is_empty() {
            continue;
        }
        if starts_declaration(&input) {
            // A declaration may take several lines: more are asked for
            // while what was typed stops in the middle.
            while needs_more_input(&mut session.borrow_mut(), &input) {
                match editor.readline("...> ") {
                    Ok(more) if more.trim().is_empty() => break,
                    Ok(more) => {
                        input.push('\n');
                        input.push_str(&more);
                    }
                    Err(ReadlineError::Interrupted) => {
                        input.clear();
                        break;
                    }
                    Err(_) => return ExitCode::SUCCESS,
                }
            }
            if input.is_empty() {
                continue;
            }
            let _ = editor.add_history_entry(input.replace('\n', " "));
            let added = session.borrow_mut().add_declarations("<input>", &input);
            match added {
                Ok((declared, reported)) => {
                    report_input(&session.borrow().sources, &reported);
                    for name in declared {
                        // What the name now stands for, as a reminder.
                        if let Ok(shown) = evaluate_parts(&mut session.borrow_mut(), &name, true) {
                            println!("{}", show_result(shown, color));
                        }
                    }
                }
                Err(diagnostics) => report_input(&session.borrow().sources, &diagnostics),
            }
            continue;
        }
        let _ = editor.add_history_entry(&input);
        let input = input.as_str();
        if input == "import" || input.starts_with("import ") {
            // Imports accumulate over the session, as a file's do.
            let diagnostics = session.borrow_mut().add_imports("<input>", input);
            if !diagnostics.is_empty() {
                report_input(&session.borrow().sources, &diagnostics);
            }
            continue;
        }
        let result = match input {
            ":q" | ":quit" => return ExitCode::SUCCESS,
            ":help" | ":h" | ":?" => {
                println!("{REPL_HELP}");
                continue;
            }
            _ => match input.strip_prefix(":t ") {
                Some(expr) => evaluate_parts(&mut session.borrow_mut(), expr, true),
                None => evaluate_parts(&mut session.borrow_mut(), input, false),
            },
        };
        match result {
            Ok(parts) => println!("{}", show_result(parts, color)),
            Err(diagnostic) => report_input(&session.borrow().sources, &[diagnostic]),
        }
    }
}

#[inline(never)]
fn build(
    target: &str,
    out: &Path,
    source_map: bool,
    project: Option<&Path>,
    cache: &CacheArgs,
    mut phases: phases::Phases,
) -> ExitCode {
    if !is_file_target(target) {
        return build_namespace(target, out, source_map, project, cache, phases);
    }
    let path = Path::new(target);
    let mut session = new_session(false);
    use_cache(&mut session, cache, Path::new("."));
    let mut reported = Vec::new();
    if !load_file_into(&mut session, path, Some("built"), &mut reported) {
        return ExitCode::FAILURE;
    }
    phases.mark("load and check");
    if refuse_goals(&reported) {
        return ExitCode::FAILURE;
    }
    let extracted = session.extract();
    phases.mark("JS generation");
    let output = match extracted {
        Ok(output) => output,
        Err(diagnostic) => {
            report(&session.sources, &[diagnostic]);
            return ExitCode::FAILURE;
        }
    };
    let stem = path
        .file_stem()
        .map_or("out".into(), |s| s.to_string_lossy());
    let map = source_map.then_some(MapSources {
        sources: &session.sources,
        project: None,
    });
    let code = write_output(out, &stem, output, map);
    phases.mark("write");
    code
}

/// `dev js-tailrec`: [`Session::audit_tailrec`] on the whole library.
fn js_tailrec_command() -> ExitCode {
    let session = match Session::try_eager_library_for_stack(STACK) {
        Ok(session) => session,
        Err(report) => {
            eprintln!("{report}");
            return ExitCode::FAILURE;
        }
    };
    match session.audit_tailrec() {
        Ok(paths) => {
            for path in paths {
                println!("{path}");
            }
            ExitCode::SUCCESS
        }
        Err(diagnostic) => {
            report(&session.sources, &[diagnostic]);
            ExitCode::FAILURE
        }
    }
}

/// `build --js NAMESPACE`: the exports of one namespace of the project, in
/// `{NAMESPACE}.js` and `{NAMESPACE}.d.ts`.
fn build_namespace(
    namespace: &str,
    out: &Path,
    source_map: bool,
    project: Option<&Path>,
    cache: &CacheArgs,
    mut phases: phases::Phases,
) -> ExitCode {
    let Some(project) = locate_project(project, "build", "build --js hello.sw") else {
        return ExitCode::FAILURE;
    };
    let mut session = new_session(false);
    use_cache(&mut session, cache, &project.dir);
    let mut reported = Vec::new();
    if !load_project_into(
        &mut session,
        &project,
        &Target::Namespaces(vec![namespace.to_string()]),
        &mut reported,
    ) {
        return ExitCode::FAILURE;
    }
    phases.mark("load and check");
    if refuse_goals(&reported) {
        return ExitCode::FAILURE;
    }
    let extracted = session.extract_namespace(namespace);
    phases.mark("JS generation");
    match extracted {
        Ok(output) => {
            let map = source_map.then_some(MapSources {
                sources: &session.sources,
                project: Some((&project.name, &project.dir)),
            });
            let code = write_output(out, namespace, output, map);
            phases.mark("write");
            code
        }
        Err(diagnostic) => {
            report(&session.sources, &[diagnostic]);
            ExitCode::FAILURE
        }
    }
}

/// Under `--strict` (or `open-goals: error`), `build` doesn't write JavaScript
/// while goals are open: only checked code is built (D636). Says so if there
/// are any.
fn refuse_goals(reported: &[Diagnostic]) -> bool {
    refuse_open_goals(goals_open(reported))
}

/// [`refuse_goals`], given how many goals are open.
fn refuse_open_goals(goals: usize) -> bool {
    if goals > 0 {
        let s = if goals == 1 { "" } else { "s" };
        eprintln!(
            "error: nothing was built: {goals} goal{s} open, and `--strict` or `check: \
             open-goals: error` wants everything built checked; fill in every `?`"
        );
    }
    goals > 0
}

/// What a source map needs to name the `.sw` files: the sources, and for a
/// project build, the project's name and folder (its files are displayed as
/// `name/path`).
struct MapSources<'a> {
    sources: &'a SourceMap,
    project: Option<(&'a str, &'a Path)>,
}

/// Writes `{stem}.js` and `{stem}.d.ts` in `out`, and with `map`,
/// `{stem}.js.map` too, which the module refers to.
fn write_output(
    out: &Path,
    stem: &str,
    mut output: stitchwort_js::Output,
    map: Option<MapSources>,
) -> ExitCode {
    let js = out.join(format!("{stem}.js"));
    let dts = out.join(format!("{stem}.d.ts"));
    let map_file = out.join(format!("{stem}.js.map"));
    if let Some(map) = &map {
        let json = stitchwort_js::sourcemap::to_json(
            &format!("{stem}.js"),
            &output.mappings,
            map.sources,
            &|file| source_path(out, map.project, &file.name),
        );
        let written = std::fs::create_dir_all(out).and_then(|()| std::fs::write(&map_file, json));
        if let Err(err) = written {
            eprintln!("error: can't write output: {err}");
            return ExitCode::FAILURE;
        }
        output
            .js
            .push_str(&format!("//# sourceMappingURL={stem}.js.map\n"));
    }
    let written = std::fs::create_dir_all(out)
        .and_then(|()| std::fs::write(&js, output.js))
        .and_then(|()| std::fs::write(&dts, output.dts));
    match written {
        Ok(()) => {
            if map.is_some() {
                println!(
                    "wrote {}, {} and {}",
                    js.display(),
                    dts.display(),
                    map_file.display()
                );
            } else {
                println!("wrote {} and {}", js.display(), dts.display());
            }
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("error: can't write output: {err}");
            ExitCode::FAILURE
        }
    }
}

/// How a source map refers to the file the compiler calls `name`, and
/// whether the map holds its text: a file on disk by its path from `out`
/// (the text is there to read), and anything else (the embedded library) as
/// `stitchwort:{name}`, with its text.
fn source_path(out: &Path, project: Option<(&str, &Path)>, name: &str) -> (String, bool) {
    let on_disk = match project {
        Some((project, dir)) => name
            .strip_prefix(project)
            .and_then(|rest| rest.strip_prefix('/'))
            .map(|rest| dir.join(rest)),
        None => Some(PathBuf::from(name)),
    };
    let relative = on_disk
        .filter(|path| path.is_file())
        .and_then(|path| {
            Some((
                std::path::absolute(path).ok()?,
                std::path::absolute(out).ok()?,
            ))
        })
        .map(|(path, out)| relative_path(&out, &path));
    match relative {
        Some(path) => (path, false),
        None => (format!("stitchwort:{name}"), true),
    }
}

/// `path` from the folder `from`, written with `/`s. Both are absolute.
fn relative_path(from: &Path, path: &Path) -> String {
    let from: Vec<_> = from.components().collect();
    let path: Vec<_> = path.components().collect();
    let common = from.iter().zip(&path).take_while(|(a, b)| a == b).count();
    let mut parts: Vec<String> = vec!["..".into(); from.len() - common];
    parts.extend(
        path[common..]
            .iter()
            .map(|c| c.as_os_str().to_string_lossy().into_owned()),
    );
    parts.join("/")
}

fn report(sources: &SourceMap, diagnostics: &[Diagnostic]) {
    let color = color_on_stderr();
    let full_goals = FULL_GOALS.load(std::sync::atomic::Ordering::Relaxed);
    static SEEN_NOTES: std::sync::Mutex<Option<stitchwort_core::collections::HashSet<String>>> =
        std::sync::Mutex::new(None);
    for diagnostic in diagnostics {
        if diagnostic.severity == Severity::Hint && !lint_mode() {
            continue;
        }
        let diagnostic = &stitchwort_cli::render::with_repeated_generic_notes_cut(
            diagnostic,
            SEEN_NOTES
                .lock()
                .unwrap()
                .get_or_insert_with(Default::default),
        );
        if diagnostic.code == "GOAL" && !full_goals {
            let cut = stitchwort_cli::render::with_long_goal_lines_cut(
                diagnostic,
                stitchwort_cli::render::GOAL_LINE_LIMIT,
            );
            eprint!("{}", render(sources, &cut, color));
        } else {
            eprint!("{}", render(sources, diagnostic, color));
        }
    }
}

/// `dev fmt-tree`: the formatter's report over files and folders.
fn fmt_tree_command(paths: &[PathBuf], print: bool) -> ExitCode {
    let Some(files) = sw_files_of(paths) else {
        return ExitCode::FAILURE;
    };
    let mut total = stitchwort_fmt::printer::TreeStats::default();
    let (mut refused, mut failed, mut unstable) = (0, 0, 0);
    let (mut long_before, mut long_after) = (0, 0);
    for file in &files {
        let text = match std::fs::read_to_string(file) {
            Ok(text) => text,
            Err(e) => {
                eprintln!("error: {}: {e}", file.display());
                return ExitCode::FAILURE;
            }
        };
        let gate = match stitchwort_fmt::printer::gate(&text) {
            Ok(gate) => gate,
            Err(stitchwort_fmt::Error::Refused(_)) => {
                refused += 1;
                continue;
            }
            Err(stitchwort_fmt::Error::Internal(problem)) => {
                failed += 1;
                println!("{}: {problem}", file.display());
                continue;
            }
        };
        if print {
            print!("{}", gate.text);
        }
        total.add(&gate.stats);
        long_before += gate.long_lines.0;
        long_after += gate.long_lines.1;
        if let Err(problem) = &gate.check {
            failed += 1;
            println!("{}: {problem}", file.display());
        }
        if !gate.idempotent {
            unstable += 1;
            println!("{}: formatting twice differs from once", file.display());
        }
    }
    println!(
        "{} files ({refused} not formatted: they don't parse): {failed} fail a check, {unstable} not \
         idempotent",
        files.len()
    );
    println!("{} declarations", total.decls);
    println!(
        "parameter groups merged (D3565): {}; code lines over 120: {long_before} before, \
         {long_after} after",
        total.merged_groups
    );
    if failed > 0 || unstable > 0 {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

/// `dev tokens`: the tokens with trivia after rule N, one line a token.
fn tokens_command(paths: &[PathBuf]) -> ExitCode {
    let Some(files) = sw_files_of(paths) else {
        return ExitCode::FAILURE;
    };
    let id = SourceMap::new().next_id();
    let mut status = ExitCode::SUCCESS;
    for file in &files {
        let text = match std::fs::read_to_string(file) {
            Ok(text) => text,
            Err(e) => {
                eprintln!("error: {}: {e}", file.display());
                return ExitCode::FAILURE;
            }
        };
        match stitchwort_fmt::tidy::token_dump(id, &text) {
            Ok(dump) => print!("{dump}"),
            Err(message) => {
                eprintln!("error: {message}");
                status = ExitCode::FAILURE;
            }
        }
    }
    status
}

/// `dev doc`: each declaration's layout document and printed text, per file.
/// `dev keys`: the project's namespaces' check cache keys.
/// `dev term`: the kernel terms of the declarations named, or of the names in
/// the file given first, and with `helpers` the helpers lifted out of them.
#[allow(clippy::too_many_arguments)]
fn term_command(
    names: &[String],
    show_type: bool,
    cases: bool,
    raw: bool,
    core: bool,
    helpers: bool,
    run: bool,
    std: bool,
    project: Option<&Path>,
    cache: &CacheArgs,
) -> ExitCode {
    // A file path, as `check FILE` takes it, and then the declarations in it:
    // no project is needed.
    let from_file = names.first().is_some_and(|first| is_file_target(first));
    let no_project =
        project.is_none() && std::env::current_dir().is_ok_and(|cwd| find_project(&cwd).is_none());
    // Found before the session starts, which reads the library's names and
    // the core from the cache folder there.
    let found = if std || from_file || no_project {
        None
    } else {
        match locate_project(project, "print a term of", "dev term hello.sw Main.double") {
            Some(found) => Some(found),
            None => return ExitCode::FAILURE,
        }
    };
    let base = found.as_ref().map_or(Path::new("."), |p| &p.dir);
    use_index_cache(cache, base);
    let mut session = new_session(false);
    use_cache(&mut session, cache, base);
    let lookups: &[String] = if from_file {
        let first = &names[0];
        if names.len() == 1 {
            eprintln!(
                "error: `{first}` is a file: give a declaration's name in it too, as in `stitchwort dev term FILE NAME`"
            );
            return ExitCode::FAILURE;
        }
        if std {
            eprintln!("error: `--std` names a library declaration, not a file");
            return ExitCode::FAILURE;
        }
        if project.is_some() {
            eprintln!("error: a file is checked on its own, so don't also give `--project`");
            return ExitCode::FAILURE;
        }
        if !load_file(&mut session, Path::new(first), Some("checked")) {
            return ExitCode::FAILURE;
        }
        &names[1..]
    } else {
        names
    };
    let several = lookups.len() > 1;
    let mut status = ExitCode::SUCCESS;
    // Each lookup's full name, or `None` for one already reported as being in
    // no namespace of the project.
    let mut full_names: Vec<Option<String>> = Vec::with_capacity(lookups.len());
    if std {
        for name in lookups {
            match library_declaration(&mut session, name) {
                Ok(found) => full_names.push(Some(found.unwrap_or_else(|| name.clone()))),
                Err(diagnostics) => {
                    report(&session.sources, &diagnostics);
                    return ExitCode::FAILURE;
                }
            }
        }
    } else if from_file {
        for name in lookups {
            // The file's own declaration first, as written in it, then the
            // library's.
            if session.elab.ev().env.def_named(name).is_some() {
                full_names.push(Some(name.clone()));
                continue;
            }
            // `f.time` is made once it is asked for: `f` is what to look for.
            let (declared, time) = match name.strip_suffix(".time") {
                Some(owner) => (owner, ".time"),
                None => (name.as_str(), ""),
            };
            let own = definitions_ending_in(&session, declared);
            if own.len() > 1 {
                let own: Vec<String> = own.iter().map(|full| format!("`{full}{time}`")).collect();
                eprintln!(
                    "error: `{name}` is more than one declaration of the file: {}",
                    own.join(", ")
                );
                status = ExitCode::FAILURE;
                full_names.push(None);
                continue;
            }
            let full = match own.into_iter().next() {
                Some(own) => Some(format!("{own}{time}")),
                None => library_declaration(&mut session, name).unwrap_or_default(),
            };
            full_names.push(Some(full.unwrap_or_else(|| name.clone())));
        }
    } else if let Some(project) = found {
        session.include_from(std::rc::Rc::new(DiskFiles {
            root: project.dir.clone(),
        }));
        let sources = match project_sources(&project.files, &project.name, &mut session.sources) {
            Ok(sources) => sources,
            Err(diagnostics) => {
                report(&session.sources, &diagnostics);
                return ExitCode::FAILURE;
            }
        };
        let analysis = session.analyse_cached(&project.name, sources);
        if !analysis.diagnostics.is_empty() {
            report(&session.sources, &analysis.diagnostics);
            return ExitCode::FAILURE;
        }
        // The names' namespaces are loaded together; a name in no namespace is
        // reported, and the rest still print.
        let mut namespaces: Vec<String> = Vec::new();
        // The names in no namespace, each with the error if the library
        // hasn't got it either.
        let mut elsewhere: Vec<(usize, Diagnostic)> = Vec::new();
        for name in lookups {
            match namespace_of(&analysis, name).map(str::to_string) {
                Some(namespace) => {
                    if !namespaces.contains(&namespace) {
                        namespaces.push(namespace);
                    }
                    full_names.push(Some(name.clone()));
                }
                None => {
                    let d = run_unknown_namespace(&project.name, name, &analysis);
                    elsewhere.push((full_names.len(), d));
                    full_names.push(None);
                }
            }
        }
        if !namespaces.is_empty()
            && let Err(diagnostics) =
                session.load_analysis(&project.name, analysis, &Target::Namespaces(namespaces))
        {
            report(&session.sources, &diagnostics);
            return ExitCode::FAILURE;
        }
        for (at, d) in elsewhere {
            full_names[at] = library_declaration(&mut session, &lookups[at]).unwrap_or_default();
            if full_names[at].is_none() {
                report(&session.sources, &[d]);
                status = ExitCode::FAILURE;
            }
        }
    } else {
        // No project to look in: a name is the library's, or unknown.
        for name in lookups {
            let found = library_declaration(&mut session, name).unwrap_or_default();
            if found.is_none() {
                eprintln!("error: the library has no declaration `{name}`");
                eprintln!(
                    "  note: there's no stitchwort.yaml here or in any folder above, so only the \
                     library was searched; for a file's own declaration give the file first, as \
                     in `stitchwort dev term hello.sw {name}`"
                );
                status = ExitCode::FAILURE;
            }
            full_names.push(found);
        }
    }
    for (name, full) in lookups.iter().zip(full_names) {
        let Some(full) = full else {
            continue;
        };
        // A time function is made when something names it: make it as source
        // naming `f.time` would.
        if let Some(owner) = full.strip_suffix(".time")
            && !session
                .elab
                .ev()
                .env
                .defs()
                .iter()
                .any(|d| d.path().to_string() == full)
            && let Some(id) = definition_named(&session, owner)
            && let Err(d) = session.elab.time_function(id)
        {
            report(&session.sources, &[d]);
            status = ExitCode::FAILURE;
            continue;
        }
        let g = &session.elab.ev();
        let Some(def) = g.env.def_named(&full) else {
            eprintln!("error: there's no declaration `{name}`");
            if let Some(full) = definition_ending_in(&session, name) {
                eprintln!("  note: did you mean `{full}`?");
            }
            status = ExitCode::FAILURE;
            continue;
        };
        if several {
            println!("== {name}");
        }
        let show = |term: &stitchwort_core::Term| {
            if raw {
                format!("{term:#?}")
            } else if core {
                stitchwort_core::pretty::term_core(g, &[], term, cases)
            } else if cases {
                stitchwort_core::pretty::term_with_cases(g, &[], term)
            } else {
                stitchwort_core::pretty::term(g, &[], term)
            }
        };
        if show_type {
            println!("type: {}", show(def.ty()));
        }
        match def.body() {
            Some(body) => println!("value: {}", show(body)),
            None => println!("value: (no body)"),
        }
        if run {
            match def.own_run_body() {
                Some(body) => println!("run: {}", show(body)),
                None => println!("run: (the value)"),
            }
        }
        if helpers {
            print_helpers(g, &full);
        }
    }
    discard(session);
    status
}

/// The definition whose full name is `name`, if there is one.
fn definition_named(session: &Session, name: &str) -> Option<stitchwort_core::DefId> {
    let g = session.elab.ev();
    let at = (g.env.defs().iter()).rposition(|def| def.path().to_string() == name)?;
    Some(stitchwort_core::DefId(at))
}

/// The full name of the library declaration `name`, with or without its
/// `Std.` (`List.length` is `Std.List.length`), loading the library files
/// it may be in; `None` if there is none.
fn library_declaration(
    session: &mut Session,
    name: &str,
) -> Result<Option<String>, Vec<Diagnostic>> {
    let full = match name.starts_with("Std.") {
        true => name.to_string(),
        false => format!("Std.{name}"),
    };
    // `f.time` is made once it is asked for: `f` is what to look for.
    let declared = full.strip_suffix(".time").unwrap_or(&full).to_string();
    // The core is always loaded; for the rest, load the longest prefix of
    // the name that is a library file or folder.
    if session.elab.ev().env.def_named(&declared).is_none() {
        let parts: Vec<&str> = declared.split('.').collect();
        let target = (2..=parts.len())
            .rev()
            .map(|n| parts[..n].join("."))
            .find(|target| session.elab.library_files_named(target).is_ok());
        if let Some(target) = target {
            session.elab.check_library_targets(&[target])?;
        }
    }
    let found = session.elab.ev().env.def_named(&declared).is_some();
    Ok(found.then_some(full))
}

/// `dev term --helpers`: the declarations lifted out of `owner` (`f.%match1`,
/// `f.%if1`, …), one per line with its hash, marked where a later one has the
/// same hash as an earlier one: the elaborator can lift the same body twice.
fn print_helpers(g: &stitchwort_core::Ev, owner: &str) {
    let prefix = format!("{owner}.%");
    // Each helper already printed with a hash, in order.
    let mut seen: Vec<(String, String)> = Vec::new();
    for (i, def) in g.env.defs().iter().enumerate() {
        let name = def.path().to_string();
        if !name.starts_with(&prefix) {
            continue;
        }
        let hash = match stitchwort_core::hash::def_hash(g, stitchwort_core::DefId(i)) {
            Ok(Some(hash)) => hash.hex(),
            _ => "<none>".to_string(),
        };
        let same = seen
            .iter()
            .find(|(_, earlier)| *earlier == hash)
            .map(|(earlier, _)| earlier.clone());
        match same {
            Some(earlier) => println!("helper: {name} {hash} (same as {earlier})"),
            None => println!("helper: {name} {hash}"),
        }
        seen.push((name, hash));
    }
}

fn keys_command(project: Option<&Path>, cache: &CacheArgs) -> ExitCode {
    let Some(project) = locate_project_or(project, PROJECT_ONLY) else {
        return ExitCode::FAILURE;
    };
    let mut session = new_session(false);
    use_cache(&mut session, cache, &project.dir);
    match stitchwort_driver::cache_tools::explain_keys(&mut session, &project.files, &project.name)
    {
        Ok(lines) => {
            print!("{}", stitchwort_driver::cache_tools::render_keys(&lines));
            ExitCode::SUCCESS
        }
        Err(diagnostics) => {
            report(&session.sources, &diagnostics);
            ExitCode::FAILURE
        }
    }
}

/// `dev cache-compare`: whether two check cache folders hold the same entries.
fn cache_compare_command(a: &Path, b: &Path) -> ExitCode {
    match stitchwort_driver::cache_tools::compare(a, b) {
        Ok(comparison) => {
            print!("{}", comparison.render());
            exit(comparison.identical())
        }
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}

fn doc_command(paths: &[PathBuf]) -> ExitCode {
    let Some(files) = sw_files_of(paths) else {
        return ExitCode::FAILURE;
    };
    let mut status = ExitCode::SUCCESS;
    for file in &files {
        let text = match std::fs::read_to_string(file) {
            Ok(text) => text,
            Err(e) => {
                eprintln!("error: {}: {e}", file.display());
                return ExitCode::FAILURE;
            }
        };
        match stitchwort_fmt::printer::declaration_docs(&text) {
            Ok(docs) => {
                for (n, (doc, size, printed)) in docs.iter().enumerate() {
                    println!("decl {}", n + 1);
                    println!("size {size}");
                    println!(
                        "text {}",
                        stitchwort_fmt::printer::engine::dump_escape(printed)
                    );
                    print!("{doc}");
                }
            }
            Err(e) => {
                eprintln!("error: {e}");
                status = ExitCode::FAILURE;
            }
        }
    }
    status
}

/// `dev passes`: the tree after each tidy pass, per file.
fn passes_command(paths: &[PathBuf]) -> ExitCode {
    let Some(files) = sw_files_of(paths) else {
        return ExitCode::FAILURE;
    };
    let id = SourceMap::new().next_id();
    let mut status = ExitCode::SUCCESS;
    for file in &files {
        let text = match std::fs::read_to_string(file) {
            Ok(text) => text,
            Err(e) => {
                eprintln!("error: {}: {e}", file.display());
                return ExitCode::FAILURE;
            }
        };
        match stitchwort_syntax::lex_with_trivia(id, &text) {
            Ok(_) => print!("{}", stitchwort_fmt::passes::dump_after_each(id, &text)),
            Err(d) => {
                eprintln!("error: {}", d.message);
                status = ExitCode::FAILURE;
            }
        }
    }
    status
}

/// The `.sw` files under `paths`, for a `dev` command; `None`, with the error
/// printed, if one can't be read or has none.
fn sw_files_of(paths: &[PathBuf]) -> Option<Vec<PathBuf>> {
    let mut files = Vec::new();
    for path in paths {
        let before = files.len();
        if let Err(e) = sw_files(path, &mut files) {
            eprintln!("error: {}: {e}", path.display());
            return None;
        }
        if files.len() == before {
            eprintln!("error: there's no .sw file in {}", path.display());
            return None;
        }
    }
    Some(files)
}

/// The `.sw` files under `path`, in name order.
fn sw_files(path: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    if path.is_dir() {
        let mut entries: Vec<PathBuf> = std::fs::read_dir(path)?
            .map(|entry| entry.map(|e| e.path()))
            .collect::<std::io::Result<_>>()?;
        entries.sort();
        for entry in entries {
            sw_files(&entry, out)?;
        }
    } else if path.extension().is_some_and(|e| e == "sw") {
        out.push(path.to_path_buf());
    }
    Ok(())
}

/// `dev tree --expression`: each file parsed as one expression, its tree
/// printed, or `error: MESSAGE` on standard error if it doesn't parse.
fn expression_tree_command(paths: &[PathBuf]) -> ExitCode {
    let Some(files) = sw_files_of(paths) else {
        return ExitCode::FAILURE;
    };
    let id = SourceMap::new().next_id();
    let mut status = ExitCode::SUCCESS;
    for file in &files {
        let text = match std::fs::read_to_string(file) {
            Ok(text) => text,
            Err(e) => {
                eprintln!("error: {}: {e}", file.display());
                return ExitCode::FAILURE;
            }
        };
        match stitchwort_syntax::parse_expression_tree(id, &text, TREE_STACK) {
            (Ok(_), tree) => print!("{}", tree.dump(&text)),
            (Err(error), _) => {
                eprintln!("error: {}", error.message);
                status = ExitCode::FAILURE;
            }
        }
    }
    status
}

fn tree_command(
    paths: &[PathBuf],
    print: bool,
    time: Option<u32>,
    parse_only: bool,
    spans: bool,
) -> ExitCode {
    let Some(files) = sw_files_of(paths) else {
        return ExitCode::FAILURE;
    };
    let mut texts = Vec::new();
    for file in &files {
        match std::fs::read_to_string(file) {
            Ok(text) => texts.push(text),
            Err(e) => {
                eprintln!("error: {}: {e}", file.display());
                return ExitCode::FAILURE;
            }
        }
    }
    let id = SourceMap::new().next_id();
    // The lossless tree alone (`lowered` false), or the compiler's tree
    // lowered from it, what `check` pays.
    let time_parse = |rounds: u32, lowered: bool| {
        (0..rounds.max(1))
            .map(|_| {
                let start = std::time::Instant::now();
                for text in &texts {
                    if lowered {
                        std::hint::black_box(stitchwort_syntax::parse_module_recovering(
                            id, text, TREE_STACK,
                        ));
                    } else {
                        std::hint::black_box(stitchwort_syntax::parse_tree(id, text, TREE_STACK));
                    }
                }
                start.elapsed()
            })
            .min()
            .unwrap_or_default()
    };
    let bytes: usize = texts.iter().map(String::len).sum();
    if let Some(rounds) = time
        && parse_only
    {
        println!(
            "{} files, {bytes} bytes, best of {rounds}: parse and lower {:.1} ms",
            files.len(),
            time_parse(rounds, true).as_secs_f64() * 1000.0
        );
        return ExitCode::SUCCESS;
    }
    let mut total = stitchwort_syntax::tree::TreeStats::default();
    let mut failed = 0;
    let mut parse_errors = 0;
    let (mut checked, mut misses, mut unparsed, mut internal) = (0, 0, 0, 0);
    let mut synthetic = std::collections::BTreeMap::new();
    for (file, text) in files.iter().zip(&texts) {
        let (module, errors, tree) = stitchwort_syntax::parse_module_and_tree(id, text, TREE_STACK);
        parse_errors += errors.len();
        // The parser's own bugs, such as a tree that lost a node.
        for error in errors.iter().filter(|e| e.code == "E-INTERNAL") {
            internal += 1;
            let at = error.primary_span().map_or(0, |span| span.start as usize);
            let line = text[..at].matches('\n').count() + 1;
            println!("{}:{line}: {}", file.display(), error.message);
        }
        if print {
            println!("{}:\n{}", file.display(), tree.dump(text));
        }
        match tree.check_round_trip(text) {
            Ok(stats) => {
                total.decls += stats.decls;
                total.errors += stats.errors;
                total.unlexed += stats.unlexed;
                total.nodes += stats.nodes;
                total.misnested += stats.misnested;
            }
            Err(problem) => {
                failed += 1;
                println!("{}: {problem}", file.display());
            }
        }
        if spans {
            let check = tree.check_spans(&module);
            checked += check.checked;
            unparsed += check.unparsed;
            misses += check.misses.len();
            for (kind, count) in check.synthetic {
                *synthetic.entry(kind).or_insert(0) += count;
            }
            for miss in &check.misses {
                let at = miss.span.start as usize;
                let line = text[..at].matches('\n').count() + 1;
                let column = at - text[..at].rfind('\n').map_or(0, |n| n + 1) + 1;
                let written: String = text[miss.span.range()]
                    .split_whitespace()
                    .collect::<Vec<_>>()
                    .join(" ")
                    .chars()
                    .take(80)
                    .collect();
                println!(
                    "{}:{line}:{column}: {} is no node: {written}",
                    file.display(),
                    miss.what
                );
            }
        }
    }
    println!(
        "{} files ({failed} not read back): {} declarations ({} not parsed, {} of them not \
         lexed), {} nodes, {} with marks that don't nest, {internal} internal errors",
        files.len(),
        total.decls,
        total.errors,
        total.unlexed,
        total.nodes,
        total.misnested
    );
    if spans {
        let made_up: Vec<String> = synthetic
            .iter()
            .map(|(kind, count)| format!("{count} {kind:?}"))
            .collect();
        println!(
            "{checked} spans of the compiler's tree checked, {misses} not a node or a token; \
             besides, {unparsed} in declarations that didn't parse, and these the lowering \
             makes up that are no node: {}",
            made_up.join(", ")
        );
    }
    if let Some(rounds) = time {
        println!(
            "{bytes} bytes, best of {rounds}: parse and lower {:.1} ms, parse to the lossless tree \
             alone {:.1} ms (the lowering is the difference)",
            time_parse(rounds, true).as_secs_f64() * 1000.0,
            time_parse(rounds, false).as_secs_f64() * 1000.0
        );
    }
    if failed > 0 || parse_errors > 0 || total.misnested > 0 || misses > 0 || internal > 0 {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

#[cfg(test)]
#[path = "../../driver/tests/support/temp_folder.rs"]
mod temp_folder;

#[cfg(test)]
mod session_tests {
    use std::cell::RefCell;
    use std::sync::atomic::AtomicBool;
    use std::sync::{Arc, Weak};

    use super::*;

    thread_local! {
        /// For each session [`new_session`] made on this thread, a flag that
        /// lives as long as the session does.
        static MADE: RefCell<Vec<Weak<AtomicBool>>> = const { RefCell::new(Vec::new()) };
    }

    /// Gives `session` its flag: the one that cancels its checks, which
    /// nothing in a command sets or watches.
    pub(super) fn count(session: &Session) {
        let flag = Arc::new(AtomicBool::new(false));
        MADE.with_borrow_mut(|made| made.push(Arc::downgrade(&flag)));
        session.elab.kernel.machine.budget.set_cancel_flag(flag);
    }

    /// How many sessions were made on this thread, and how many are alive.
    fn made_and_alive() -> (usize, usize) {
        MADE.with_borrow(|made| {
            let alive = made.iter().filter(|flag| flag.strong_count() > 0);
            (made.len(), alive.count())
        })
    }

    /// SW-8907: 15 files took 6 GB, since each file's session was kept, as
    /// the last one is, whose process is about to exit.
    #[test]
    fn test_of_several_files_keeps_only_the_last_session() {
        let dir = crate::temp_folder::TempFolder::new("stitchwort-sessions");
        let files = ["a.sw", "b.sw", "c.sw"].map(|name| {
            let file = dir.join(name);
            std::fs::write(&file, "test \"one\" := 1 + 1 == 2\n").expect("write");
            file.display().to_string()
        });
        let cache = CacheArgs {
            no_cache: true,
            no_project_cache: false,
            cache_dir: None,
        };
        let output = TestOutput {
            only: None,
            json: false,
            more_follow: false,
        };
        let (passed, counts) = stitchwort_host::with_stack(STACK, || {
            let code = test(&files, &cache, None, false, None, false, &output);
            (code == ExitCode::SUCCESS, made_and_alive())
        });
        assert!(passed);
        assert_eq!(counts, (3, 1), "sessions made, and still alive");
    }
}
