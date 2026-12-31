//! `stitchwort run --js` (docs/evaluator-speed.md §5): a program's `main`,
//! with everything it uses, as an ES module that Node runs.
//!
//! Two files. `program.mjs` is the generated code (the same as `build --js`
//! generates, but for what `main` uses rather than for exports), then a
//! runner that does what `stitchwort_driver`'s `run_loop` does: it steps
//! `main ()` as a partial computation, performs each `IO` operation for real
//! and replies, until the result. `run.mjs` starts `program.mjs` in a
//! worker thread with a large stack, since generated code recurses on the
//! JS stack (a loop only for tail calls), and a non-tail recursion over a
//! long list would overflow Node's default stack.
//!
//! What runs is the term `stitchwort run` runs: `main ()` checked against
//! `() -> {IO, Partial} ()`, or `() -> {IO, Fail, Partial} ()` for a `main`
//! that may fail, so a total or pure `main` arrives lifted, as in the Rust
//! runner. The runner performs `Fail.stop` itself, as it performs `print`
//! (docs/proposals/partial-stage-2.md). Unlike `build --js`, a `Delay` isn't erased to a token
//! here (docs/proposals/partial.md §7.6): its constants build
//! `StitchwortDelay` objects, and the runner steps them with the machine of
//! `stitchwort_core::step`, frame for frame. JS has no tick limit and no
//! evaluation budget: a loop just loops, as with `stitchwort run`.
//!
//! The runner reports how a run failed by its exit code, with the message
//! in a file the CLI names: [`EXIT_RESOURCE`] when the program ran out of
//! the engine's stack or memory (or made a number or string too large for
//! it), [`EXIT_IO`] when reading or writing failed, [`EXIT_FAIL`] when `main`
//! failed with an unhandled `Fail`, [`EXIT_STATUS`] when `main` returned an
//! `ExitStatus` other than 0 (the status is the message).

use std::fmt::Write;

use stitchwort_core::backend::View;
use stitchwort_core::partial::Primitive;
use stitchwort_core::registry::Builtin;
use stitchwort_core::{DataId, Limits, ResourceError, Term};
use stitchwort_syntax::Diagnostic;

use super::{
    CHARS_OF_TEXT, Convention, Gen, Options, RUNTIME, RUNTIME_CODECS, TEXT_AS_STRING,
    TEXT_OF_CHARS, erasable, field_key_at, js_string_literal,
};

/// The generated files.
pub struct Program {
    /// `program.mjs`: the code, and the runner.
    pub module: String,
    /// `run.mjs`: starts `program.mjs` in a worker thread. Run as
    /// `node run.mjs [--parent-pipe=FD:INODE]
    /// [--temporary-folder=DEVICE:INODE:PATH] [--ignored-signals=NAMES]
    /// ERROR_FILE [ARGUMENT...]` ([`PARENT_PIPE`], [`TEMPORARY_FOLDER`],
    /// [`IGNORED_SIGNALS`]).
    pub launcher: String,
}

/// The names `stitchwort` gives, in the folder it writes a [`Program`] to,
/// the module, the launcher and the error file.
pub const FILE_NAMES: [&str; 3] = ["program.mjs", "run.mjs", "error.txt"];

/// The launcher's option naming a descriptor it inherits, the read end of a
/// pipe, and that pipe's inode: the run ends when the pipe does.
pub const PARENT_PIPE: &str = "--parent-pipe=";
/// The launcher's option naming the folder that `stitchwort` made for this
/// run, by its device, its inode and its whole path: removed with the
/// [`FILE_NAMES`] in it when the pipe of [`PARENT_PIPE`] ends, since
/// `stitchwort`, which removes it otherwise, is then gone.
pub const TEMPORARY_FOLDER: &str = "--temporary-folder=";
/// The launcher's option naming the signals to ignore, with commas between.
pub const IGNORED_SIGNALS: &str = "--ignored-signals=";

/// The runner's exit code when the program ran out of resources.
pub const EXIT_RESOURCE: i32 = 70;
/// The runner's exit code when reading standard input or writing standard
/// output failed.
pub const EXIT_IO: i32 = 71;
/// The runner's exit code when `main` failed with `Fail` and nothing handled
/// it: the message is in the error file (docs/proposals/errors.md §3.5).
pub const EXIT_FAIL: i32 = 72;
/// The runner's exit code when `main` returned an `ExitStatus` that isn't 0:
/// the status itself is in the error file, as a decimal number. (The
/// worker can't exit with the status, since 70 to 72 are taken.)
pub const EXIT_STATUS: i32 = 73;
/// The runner's exit code when the program reached code with nothing to
/// run: an open goal (`?`) standing for data, whose assumption's name
/// (`half.?1`) is in the error file, or a branch the kernel found
/// impossible (the file is empty), which only a false goal's erased proof
/// reaches.
pub const EXIT_UNREACHABLE: i32 = 74;

/// The worker thread's stack, in megabytes. It's reserved, not used: memory
/// is taken only as deep as the program recurses. 2 GB is about ten million
/// frames of a simple recursion.
pub const STACK_MB: u32 = 2048;

/// The JS name of the continuation `y => Done y` (see
/// `stitchwort_rt::erasure::is_done_continuation`).
pub(crate) const DONE_K: &str = "DONE_K";

/// The JS for one of `Delay`'s constants, taking its runtime arguments
/// (its type arguments are erased; [`generate_program`] checks).
pub(crate) fn primitive_js(prim: Primitive) -> &'static str {
    match prim {
        Primitive::Now => "(v) => new StitchwortDelay(D_NOW, v, undefined, undefined)",
        Primitive::Lift => "(c) => new StitchwortDelay(D_LIFT, c, undefined, undefined)",
        Primitive::BindD => "(d) => (k) => new StitchwortDelay(D_BIND, d, k, undefined)",
        Primitive::MapSig => "(m) => (d) => new StitchwortDelay(D_MAP, m, d, undefined)",
        Primitive::Pfix => "(f) => (x) => new StitchwortDelay(D_PFIX, f, x, undefined)",
        Primitive::FoldD => "(done) => (call) => (d) => new StitchwortDelay(D_FOLD, done, call, d)",
        Primitive::Delay => unreachable!("`Delay` is a type, so it's erased"),
    }
}

/// How many runtime arguments each constant takes in [`primitive_js`].
fn runtime_arity(prim: Primitive) -> usize {
    match prim {
        Primitive::Now | Primitive::Lift => 1,
        Primitive::BindD | Primitive::MapSig | Primitive::Pfix => 2,
        Primitive::FoldD => 3,
        Primitive::Delay => 0,
    }
}

fn internal(message: String) -> Diagnostic {
    Diagnostic::error("E-EXPORT", format!("internal error: {message}"))
}

/// Generates the program that runs `main`: the closed term of type
/// `{IO, Partial} ()` or `{IO, Fail, Partial} ()` that `stitchwort run` runs
/// (`Main`'s term in the driver). Constructors are tagged by name here, so
/// the runner tells a `Fail` operation from an `IO` one by its tag, in
/// either row.
pub fn generate_program(g: &View<'_>, limits: Limits, main: &Term) -> Result<Program, Diagnostic> {
    generate_program_with(g, limits, main, Options::default())
}

/// [`generate_program`] with `options`. With `effect_counters`, the runner
/// also counts the operations it routes, the frames routing looks at, and
/// the frames below the focus at each operation (`operations`, `visited`
/// and `below`, beside the effect runtime's counts; as
/// `stitchwort_rt::RouteCounts`), the ticks (`ticks`) and the operations a
/// handler around partial code captured (`captured`), and prints them to
/// standard error at the
/// end as a line `stitchwort-route-counts {"operations":…,…}`, for tests.
pub fn generate_program_with(
    g: &View<'_>,
    limits: Limits,
    main: &Term,
    options: Options,
) -> Result<Program, Diagnostic> {
    let _op = g.machine.budget.operation(Limits::stack_only(limits.stack));
    erasable(g)?;
    let counters = options.effect_counters;
    // The program doesn't cross a boundary, so no data type has fields to
    // read (`run --js` generates no wrappers or codecs).
    let mut codegen = Gen::new(g, options, Default::default())?;
    codegen.run_delay = true;
    if codegen.text.is_none() {
        return Err(internal(
            "the prelude's `Text` doesn't have the representation `run --js` expects".into(),
        ));
    }
    let shapes = Shapes::new(g)?;

    let host = g.env.registry().ctor(Builtin::IoHost);
    let used = codegen.set_reach([], &[main], false)?;
    for &id in &used {
        let info = codegen.try_info(id)?;
        let def = g.def(id);
        // A host operation with no JavaScript beside it (the sockets', so
        // far) would stop the program half way, at its first
        // call. So a program is refused before it runs if a definition it
        // reaches calls `IO.host` and holds such an operation's name.
        if let Some(body) = def.body()
            && let Some(&name) = unperformable(body, host).first()
        {
            // The label names one definition's first; which of them the
            // program would perform can't be told from a handler, so the
            // note lists every one it reaches, in the table's order.
            let mut reached: Vec<&str> = Vec::new();
            for &other in &used {
                if let Some(body) = g.def(other).body() {
                    reached.extend(unperformable(body, host));
                }
            }
            let all: Vec<String> = stitchwort_rt::host::table::TABLE
                .iter()
                .filter(|op| reached.contains(&op.name))
                .map(|op| format!("`{}`", op.name))
                .collect();
            let mut refused =
                Diagnostic::error("E-JS-HOST", "this program can't run under `--js` yet")
                    .with_label(
                        def.span(),
                        format!(
                            "`{}` calls the host operation `{name}`, which Node has no code for",
                            def.name()
                        ),
                    );
            if all.len() > 1 {
                refused = refused.with_note(format!(
                    "the program reaches {} host operations Node has no code for: {}",
                    all.len(),
                    all.join(", ")
                ));
            }
            return Err(refused.with_note(
                "run it without `--js`: `stitchwort run` and built executables have sockets",
            ));
        }
        if let Some(prim) = g.env.builtins().primitive(id) {
            let runtime = info.mask.iter().filter(|erased| !**erased).count();
            if info.convention != Convention::Erased && runtime != runtime_arity(prim) {
                return Err(internal(format!(
                    "`{}` takes {runtime} runtime arguments, not {}",
                    def.name(),
                    runtime_arity(prim)
                )));
            }
        } else if def.body().is_none()
            && !def.is_open_goal()
            && !info.result_erased
            && !codegen.is_native(id)
        {
            return Err(Diagnostic::error(
                "E-EXPORT",
                format!("can't generate JavaScript for `{}`", def.name()),
            )
            .with_label(
                def.span(),
                "it hasn't been checked successfully, so it has no definition to generate",
            ));
        }
    }

    let mut js = String::from(RUNTIME);
    js.push('\n');
    if codegen.float.is_some() {
        js.push_str(crate::FLOAT_BITS);
    }
    if codegen.array.is_some() {
        js.push_str(crate::VERSION_ARRAYS);
    }
    js.push_str(TEXT_AS_STRING);
    js.push_str(CHARS_OF_TEXT);
    js.push_str(TEXT_OF_CHARS);
    js.push_str(RUNTIME_CODECS);
    js.push('\n');
    js.push_str(&shapes.js());
    js.push_str(DELAY_RUNTIME);
    // The runner takes computations apart with the effect runtime's loop.
    let effect = codegen
        .effect
        .as_ref()
        .ok_or_else(|| internal("the core's effect machinery isn't loaded".into()))?;
    js.push_str(effect.runtime());
    js.push('\n');
    js.push_str(&codegen.unread(&used)?);
    for id in crate::dependency_order(&codegen, &used) {
        js.push_str(
            &codegen.def(id).map_err(|e| {
                e.with_label(g.def(id).span(), "while generating JavaScript for this")
            })?,
        );
    }
    let mut env = Vec::new();
    let main_js = codegen.expr(main, &mut env)?;
    let _ = writeln!(
        js,
        "\n// `main()`, as `stitchwort run` runs it.\nconst MAIN = () => {main_js};"
    );
    js.push_str(&codegen.hoisted_vars());
    js.push_str(
        &RUNNER
            .replace("@HOST_SUPPORT@", stitchwort_rt::files::JS)
            .replace("@HOST_OPERATIONS@", &host_operations())
            .replace(
                "@WIRE_DEPTH@",
                &stitchwort_rt::host::table::MAX_DEPTH.to_string(),
            )
            .replace("@EXIT_IO@", &EXIT_IO.to_string())
            .replace("@EXIT_FAIL@", &EXIT_FAIL.to_string())
            .replace("@EXIT_STATUS@", &EXIT_STATUS.to_string())
            .replace("@EXIT_UNREACHABLE@", &EXIT_UNREACHABLE.to_string())
            .replace("@EXIT_RESOURCE@", &EXIT_RESOURCE.to_string())
            .replace(
                "@TEXT_TOO_LONG@",
                &ResourceError::TextTooLong(None).to_string(),
            )
            .replace(
                "@COUNT_OPERATION@",
                if counters {
                    "effCount.operations++;\n          effCount.below += frames.length;\n          "
                } else {
                    ""
                },
            )
            .replace(
                "@COUNT_VISIT@",
                if counters {
                    "effCount.visited++;\n            "
                } else {
                    ""
                },
            )
            .replace(
                "@COUNT_TICK@",
                if counters {
                    "effCount.ticks++;\n              "
                } else {
                    ""
                },
            )
            .replace(
                "@COUNT_CAPTURE@",
                if counters {
                    "effCount.captured++;\n              "
                } else {
                    ""
                },
            )
            .replace(
                "@REPORT_COUNTS@",
                if counters {
                    "__fs.writeSync(2, `stitchwort-route-counts ${JSON.stringify({ operations: effCount.operations, visited: effCount.visited, below: effCount.below, ticks: effCount.ticks, captured: effCount.captured })}\\n`);\n  "
                } else {
                    ""
                },
            ),
    );
    Ok(Program {
        module: js,
        launcher: LAUNCHER
            .replace("@STACK_MB@", &STACK_MB.to_string())
            .replace("@PARENT_PIPE@", PARENT_PIPE)
            .replace("@TEMPORARY_FOLDER@", TEMPORARY_FOLDER)
            .replace("@FILE_NAMES@", &format!("{FILE_NAMES:?}"))
            .replace("@IGNORED_SIGNALS@", IGNORED_SIGNALS)
            .replace("@EXIT_RESOURCE@", &EXIT_RESOURCE.to_string())
            .replace("@EXIT_UNREACHABLE@", &EXIT_UNREACHABLE.to_string()),
    })
}

/// The names of the host operations without JavaScript that `body` holds
/// as texts, in its order, if `body` also builds `IO.host`'s operation
/// (`host`); none otherwise. The name is a text at run time, so this is the
/// nearest a look at the code comes to which operations a program calls.
fn unperformable(body: &Term, host: Option<(DataId, usize)>) -> Vec<&'static str> {
    let Some((io, index)) = host else {
        return Vec::new();
    };
    let mut calls = false;
    let mut found = Vec::new();
    for (term, _) in body.subterms() {
        match term {
            Term::Ctor(d, c, _) if *d == io && *c == index => calls = true,
            Term::Chars(chars) => {
                let name: String = chars.as_slice().iter().collect();
                let row = stitchwort_rt::host::table::TABLE
                    .iter()
                    .find(|op| op.js.is_none() && op.name == name);
                found.extend(row.map(|op| op.name));
            }
            _ => {}
        }
    }
    if calls { found } else { Vec::new() }
}

/// The entries of the runner's map of `IO.host`'s operations: each one of
/// the table's that has JavaScript, by name.
fn host_operations() -> String {
    let mut js = String::new();
    for op in stitchwort_rt::host::table::TABLE {
        if let Some(body) = op.js {
            let _ = writeln!(
                js,
                "    [{}, {{ perform: {body}, waits: {} }}],",
                js_string_literal(op.name),
                op.waits
            );
        }
    }
    js
}

/// The JS for constructors the runner takes apart or builds: each one's tag,
/// and its runtime fields' keys.
struct Shapes {
    lines: Vec<(&'static str, String)>,
}

impl Shapes {
    fn new(g: &View<'_>) -> Result<Shapes, Diagnostic> {
        let data = |b: Builtin| -> Result<DataId, Diagnostic> {
            g.env
                .registry()
                .data(b)
                .ok_or_else(|| internal(format!("the prelude doesn't declare `{}`", b.name())))
        };
        let ctor_of = |b: Builtin| -> Result<(DataId, usize), Diagnostic> {
            g.env
                .registry()
                .ctor(b)
                .ok_or_else(|| internal(format!("the prelude doesn't declare `{}`", b.name())))
        };
        let mut lines = Vec::new();
        // A constructor's tag, and its runtime fields' keys, which must be
        // `fields` many.
        let mut ctor = |name: &'static str, d: DataId, c: usize, fields: &[&'static str]| {
            let data = g.data(d);
            let ctor = &data.ctors()[c];
            if data.record() {
                return Err(internal(format!("`{}` is a record", data.name())));
            }
            let keys: Vec<String> = (0..ctor.fields.len())
                .filter(|i| !ctor.field_erased[*i])
                .map(|i| field_key_at(g, d, c, i))
                .collect();
            if keys.len() != fields.len() {
                return Err(internal(format!(
                    "`{}` has {} runtime fields, not {}",
                    ctor.name,
                    keys.len(),
                    fields.len()
                )));
            }
            lines.push((name, js_string_literal(&ctor.name)));
            for (field, key) in fields.iter().zip(keys) {
                lines.push((field, js_string_literal(&key)));
            }
            Ok(())
        };
        let comp = data(Builtin::Comp)?;
        ctor("done", comp, 0, &["doneValue"])?;
        ctor("call", comp, 1, &["callOp", "callRest"])?;
        let plus = data(Builtin::Plus)?;
        ctor("left", plus, 0, &["leftOp"])?;
        ctor("right", plus, 1, &["rightOp"])?;
        ctor("recur", data(Builtin::Rec)?, 0, &["recurArg"])?;
        ctor("mkSigMap", data(Builtin::SigMap)?, 0, &["inject", "reply"])?;
        let io = data(Builtin::Io)?;
        ctor("print", io, ctor_of(Builtin::Print)?.1, &["printText"])?;
        ctor(
            "readLine",
            io,
            ctor_of(Builtin::ReadLine)?.1,
            &["readLineUnit"],
        )?;
        ctor(
            "readAll",
            io,
            ctor_of(Builtin::ReadAll)?.1,
            &["readAllUnit"],
        )?;
        ctor(
            "console",
            io,
            ctor_of(Builtin::IoConsole)?.1,
            &["consoleUnit"],
        )?;
        ctor(
            "keysMode",
            io,
            ctor_of(Builtin::KeysMode)?.1,
            &["keysModeOn"],
        )?;
        ctor(
            "readBytes",
            io,
            ctor_of(Builtin::ReadBytes)?.1,
            &["readBytesUnit"],
        )?;
        ctor("write", io, ctor_of(Builtin::IoWrite)?.1, &["writeText"])?;
        let bool_ = data(Builtin::Bool)?;
        ctor("false_", bool_, ctor_of(Builtin::False)?.1, &[])?;
        ctor("true_", bool_, ctor_of(Builtin::True)?.1, &[])?;
        let list = data(Builtin::List)?;
        ctor("nil", list, ctor_of(Builtin::Nil)?.1, &[])?;
        ctor("cons", list, ctor_of(Builtin::Cons)?.1, &["head", "tail"])?;
        ctor(
            "randomSeed",
            io,
            ctor_of(Builtin::RandomSeed)?.1,
            &["randomSeedUnit"],
        )?;
        ctor("args", io, ctor_of(Builtin::Args)?.1, &["argsUnit"])?;
        ctor(
            "printError",
            io,
            ctor_of(Builtin::PrintError)?.1,
            &["printErrorText"],
        )?;
        // `IO.host`, whose argument is a pair of a name and a `Host.Wire`.
        ctor("host", io, ctor_of(Builtin::IoHost)?.1, &["hostCall"])?;
        ctor(
            "pair",
            data(Builtin::Pair)?,
            ctor_of(Builtin::MkPair)?.1,
            &["pairFirst", "pairSecond"],
        )?;
        let wire = data(Builtin::Wire)?;
        ctor("wireAbsent", wire, ctor_of(Builtin::WireAbsent)?.1, &[])?;
        ctor(
            "wireNumber",
            wire,
            ctor_of(Builtin::WireNumber)?.1,
            &["wireValue"],
        )?;
        ctor(
            "wireWords",
            wire,
            ctor_of(Builtin::WireWords)?.1,
            &["wireText"],
        )?;
        ctor(
            "wireItems",
            wire,
            ctor_of(Builtin::WireItems)?.1,
            &["wireList"],
        )?;
        // Its field is a `Bytes`, which this runner stores as its list of
        // bytes, each a bigint (`Data::unboxed_field`).
        ctor(
            "wireBytes",
            wire,
            ctor_of(Builtin::WireBytes)?.1,
            &["wireBuffer"],
        )?;
        // `Fail`'s one operation, once its library file has loaded: a `main`
        // that may fail loads it.
        if let Some(fail) = g.env.registry().loaded_data(Builtin::Fail) {
            ctor("stop", fail, 0, &["stopMessage"])?;
        }
        let maybe = data(Builtin::Option)?;
        ctor("nothing", maybe, 0, &[])?;
        ctor("just", maybe, 1, &["someValue"])?;
        ctor("unit", data(Builtin::UnitType)?, 0, &[])?;
        // `Console`, a record: no tag, its fields' keys.
        let console = data(Builtin::Console)?;
        let fields = &g.data(console).ctors()[0].fields;
        let names = [
            "consoleInput",
            "consoleOutput",
            "consoleColumns",
            "consoleRows",
        ];
        if fields.len() != names.len() {
            return Err(internal(format!(
                "`Console` has {} fields, not {}",
                fields.len(),
                names.len()
            )));
        }
        for (i, name) in names.into_iter().enumerate() {
            lines.push((name, js_string_literal(&field_key_at(g, console, 0, i))));
        }
        Ok(Shapes { lines })
    }

    fn js(&self) -> String {
        let mut js = String::from(
            "// The constructors the runner takes apart and builds: tags and keys.\nconst SHAPE = {\n",
        );
        for (name, value) in &self.lines {
            let _ = writeln!(js, "  {name}: {value},");
        }
        js.push_str("};\n");
        js
    }
}

/// `Delay` values: one of its six constants applied to its runtime
/// arguments, or a handler's resumption applied to a reply. Building one
/// runs nothing.
const DELAY_RUNTIME: &str = r#"
// A partial computation (docs/proposals/partial.md §7.4): `now v`, `lift c`,
// `bindD d k`, `mapSig m d`, `pfix f x` or `foldD done call d`
// (docs/proposals/partial-handlers.md), or `k y` for a resumption `k` of a
// `foldD` (`a` what it captured, `b` the reply). Only the runner looks
// inside.
const D_NOW = 0, D_LIFT = 1, D_BIND = 2, D_MAP = 3, D_PFIX = 4, D_FOLD = 5, D_RESUMED = 6;
class StitchwortDelay {
  constructor(kind, a, b, c) {
    this.kind = kind;
    this.a = a;
    this.b = b;
    this.c = c;
  }
}

// `y => Done y`, the continuation of an operation the elaborator writes:
// one value, so the runner can tell a request in tail position.
const DONE_K = (y) => ({ tag: SHAPE.done, [SHAPE.doneValue]: y });
"#;

/// The runner: `run_loop` and `perform` of `stitchwort_driver::run`, and the
/// machine of `stitchwort_core::step`.
const RUNNER: &str = r#"
// The runner (`stitchwort run --js`). It runs in a worker thread that
// `run.mjs` starts with a large stack.
import * as __fs from "node:fs";
import * as __wt from "node:worker_threads";
import * as __tty from "node:tty";
import { execFileSync as __execFileSync } from "node:child_process";

{
  const errorFile = __wt.workerData.errorFile;
  // Shared with the launcher (`run.mjs`), which puts the terminal back
  // however the run ends: [keys mode on, screen set up, columns, rows].
  const terminalState = __wt.workerData.terminalState;
  // `stty -g` as it was before the run, if standard input is a terminal.
  const savedSettings = __wt.workerData.savedSettings;
  // The program's arguments, for `IO.args`.
  const programArgs = __wt.workerData.programArgs;

  // Reading or writing failed: E-IO.
  class IoError extends Error {}
  // `main` failed with `Fail.stop msg`, and nothing handled it.
  class FailError extends Error {}

  const sleeper = new Int32Array(new SharedArrayBuffer(4));
  // A non-blocking descriptor with nothing ready yet: wait a little.
  const pause = () => Atomics.wait(sleeper, 0, 0, 2);

  // Standard output, buffered, and flushed before every read and at the end.
  // The bytes not yet written are in memory shared with the launcher: a
  // signal arrives in its thread while this one computes, and it writes
  // them before the run ends. `held[HELD_LOCK]` is `WORKER_HOLDS` or
  // `LAUNCHER_HOLDS` while that thread reads or changes them, and neither
  // writes while holding it, so neither waits long for the other.
  const held = __wt.workerData.held;
  const heldBytes = Buffer.from(__wt.workerData.heldBytes);
  const HELD_LOCK = 0, HELD_LENGTH = 1;
  const WORKER_HOLDS = 1;
  const FLUSH_AT = 1 << 16;
  const lockHeld = () => {
    while (Atomics.compareExchange(held, HELD_LOCK, 0, WORKER_HOLDS) !== 0) {}
  };
  const unlockHeld = () => Atomics.store(held, HELD_LOCK, 0);
  const writeAll = (bytes) => {
    let offset = 0;
    while (offset < bytes.length) {
      try {
        offset += __fs.writeSync(1, bytes, offset, bytes.length - offset);
      } catch (e) {
        if (e.code === "EAGAIN") {
          pause();
          continue;
        }
        throw new IoError(`can't write standard output: ${e.message}`);
      }
    }
  };
  // `held[HELD_WRITING]` tells the launcher that this thread has bytes in
  // hand to write (`WORKER_WRITES`), and this thread that a signal is
  // ending the run (`RUN_ENDS`): the launcher waits for a write that has
  // begun, writes what is held itself, and ends the run, so no other write
  // begins, and this thread only waits for that.
  const HELD_WRITING = 2;
  const WORKER_WRITES = 1, RUN_ENDS = 2;
  const writing = (write) => {
    if ((Atomics.or(held, HELD_WRITING, WORKER_WRITES) & RUN_ENDS) !== 0) {
      Atomics.and(held, HELD_WRITING, ~WORKER_WRITES);
      for (;;) Atomics.wait(sleeper, 0, 0);
    }
    try {
      write();
    } finally {
      Atomics.and(held, HELD_WRITING, ~WORKER_WRITES);
    }
  };
  const flush = () => {
    if (Atomics.load(held, HELD_LENGTH) === 0) return;
    writing(() => {
      lockHeld();
      let bytes;
      try {
        // A copy: the launcher may take the lock once it is released.
        bytes = Buffer.from(heldBytes.subarray(0, held[HELD_LENGTH]));
        held[HELD_LENGTH] = 0;
      } finally {
        unlockHeld();
      }
      writeAll(bytes);
    });
  };
  // Keys mode (docs/proposals/terminal-io.md §4.3, §4.7) through `stty` on
  // standard input. The launcher restores whatever is still on at the end.
  const ENTER_SCREEN = Buffer.from("\x1b[?1049h\x1b[?25l\x1b[?7l");
  const LEAVE_SCREEN = Buffer.from("\x1b[?7h\x1b[?25h\x1b[?1049l");
  const KEYS_ON = 0, SCREEN_ON = 1, COLUMNS = 2, ROWS = 3;
  const inputIsTerminal = __tty.isatty(0);
  const outputIsTerminal = __tty.isatty(1);
  const stty = (args) => {
    __execFileSync("stty", args, { stdio: ["inherit", "ignore", "ignore"] });
  };
  const enterKeys = () => {
    if (terminalState[KEYS_ON] === 1) return;
    flush();
    // Recorded before it's done, so a failure part-way is still undone.
    terminalState[KEYS_ON] = 1;
    if (outputIsTerminal) {
      terminalState[SCREEN_ON] = 1;
      writeAll(ENTER_SCREEN);
    }
    if (inputIsTerminal && savedSettings !== null) {
      try {
        stty(["-icanon", "-echo", "-iexten", "-ixon", "-icrnl", "-onlcr", "min", "1", "time", "0", "susp", "undef"]);
      } catch (e) {
        throw new IoError(`can't change the terminal: ${e.message}`);
      }
    }
  };
  const leaveKeys = () => {
    if (terminalState[KEYS_ON] === 0) return;
    flush();
    terminalState[KEYS_ON] = 0;
    if (terminalState[SCREEN_ON] === 1) {
      terminalState[SCREEN_ON] = 0;
      writeAll(LEAVE_SCREEN);
    }
    if (inputIsTerminal && savedSettings !== null) {
      // GNU stty can report failure after restoring: ignored.
      try {
        stty([savedSettings]);
      } catch {}
    }
  };
  const print = (text) => {
    leaveKeys();
    // UTF-8 takes at most three bytes for each UTF-16 unit; one more for
    // the end of the line.
    const room = text.length * 3 + 1;
    if (room > heldBytes.length) {
      flush();
      writing(() => writeAll(Buffer.from(text + "\n", "utf8")));
      return;
    }
    if (held[HELD_LENGTH] + room > heldBytes.length) flush();
    let length;
    lockHeld();
    try {
      length = held[HELD_LENGTH];
      length += heldBytes.write(text, length, "utf8");
      heldBytes[length] = 10;
      length += 1;
      held[HELD_LENGTH] = length;
    } finally {
      unlockHeld();
    }
    if (length >= FLUSH_AT) flush();
  };

  // Standard input, read as it's needed. `input[position..]` is what hasn't
  // been taken yet, and has no LF before `scanned`.
  let input = Buffer.alloc(0);
  let position = 0;
  let scanned = 0;
  let ended = false;
  // Lines read so far, for errors.
  let lines = 0;
  const chunk = Buffer.allocUnsafe(1 << 16);
  // The next piece of input, or null at the end.
  const readChunk = () => {
    if (ended) return null;
    for (;;) {
      let n;
      try {
        n = __fs.readSync(0, chunk, 0, chunk.length, null);
      } catch (e) {
        if (e.code === "EAGAIN") {
          pause();
          continue;
        }
        if (e.code !== "EOF") throw new IoError(`can't read standard input: ${e.message}`);
        n = 0;
      }
      if (n === 0) {
        ended = true;
        return null;
      }
      return Buffer.from(chunk.subarray(0, n));
    }
  };
  const decoder = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
  const decode = (bytes) => {
    try {
      return decoder.decode(bytes);
    } catch {
      return null;
    }
  };
  // Where the first invalid UTF-8 sequence in `bytes` starts.
  const validUpTo = (bytes) => {
    let i = 0;
    while (i < bytes.length) {
      const c = bytes[i];
      let n, low = 0x80, high = 0xbf;
      if (c < 0x80) {
        i++;
        continue;
      } else if (c >= 0xc2 && c <= 0xdf) n = 1;
      else if (c >= 0xe0 && c <= 0xef) {
        n = 2;
        if (c === 0xe0) low = 0xa0;
        if (c === 0xed) high = 0x9f;
      } else if (c >= 0xf0 && c <= 0xf4) {
        n = 3;
        if (c === 0xf0) low = 0x90;
        if (c === 0xf4) high = 0x8f;
      } else return i;
      if (i + n >= bytes.length) return i;
      if (bytes[i + 1] < low || bytes[i + 1] > high) return i;
      for (let k = 2; k <= n; k++) if (bytes[i + k] < 0x80 || bytes[i + k] > 0xbf) return i;
      i += n + 1;
    }
    return i;
  };
  const invalid = (line) => new IoError(`line ${line} of standard input isn't valid UTF-8`);
  // The next line without its line ending (a trailing LF, and a CR just
  // before it), or null at the end.
  const readLine = () => {
    for (;;) {
      const lf = input.indexOf(10, scanned);
      if (lf >= 0) {
        const end = lf > position && input[lf - 1] === 13 ? lf - 1 : lf;
        const bytes = input.subarray(position, end);
        position = scanned = lf + 1;
        lines++;
        const line = decode(bytes);
        if (line === null) throw invalid(lines);
        return line;
      }
      scanned = input.length;
      const more = readChunk();
      if (more === null) break;
      input = Buffer.concat([input.subarray(position), more]);
      scanned -= position;
      position = 0;
    }
    if (position >= input.length) return null;
    const bytes = input.subarray(position);
    position = scanned = input.length;
    lines++;
    const line = decode(bytes);
    if (line === null) throw invalid(lines);
    return line;
  };
  // Everything that remains, exactly as it is.
  const readAll = () => {
    const parts = [input.subarray(position)];
    for (let more; (more = readChunk()) !== null; ) parts.push(more);
    const bytes = Buffer.concat(parts);
    input = Buffer.alloc(0);
    position = scanned = 0;
    const text = decode(bytes);
    if (text === null) {
      const valid = bytes.subarray(0, validUpTo(bytes));
      let before = 0;
      for (let i = valid.indexOf(10); i >= 0; i = valid.indexOf(10, i + 1)) before++;
      throw invalid(lines + before + 1);
    }
    let count = 0;
    for (let i = bytes.indexOf(10); i >= 0; i = bytes.indexOf(10, i + 1)) count++;
    lines += count + (text.length > 0 && !text.endsWith("\n") ? 1 : 0);
    return text;
  };
  // The bytes of one read, for `readBytes`: what's buffered, or one read if
  // nothing is; null at the end.
  const readBytes = () => {
    let bytes = input.subarray(position);
    if (bytes.length === 0) bytes = readChunk();
    input = Buffer.alloc(0);
    position = scanned = 0;
    if (bytes === null) return null;
    for (let i = bytes.indexOf(10); i >= 0; i = bytes.indexOf(10, i + 1)) lines++;
    return bytes;
  };
  // A list of the bytes, as `Nat`s.
  const byteList = (bytes) => {
    let list = { tag: SHAPE.nil };
    for (let i = bytes.length - 1; i >= 0; i--) {
      list = { tag: SHAPE.cons, [SHAPE.head]: BigInt(bytes[i]), [SHAPE.tail]: list };
    }
    return list;
  };

  // `IO.host`'s operations, by name: the JavaScript of the table in
  // `stitchwort_rt::host::table`. Each takes and gives plain data: null
  // (`Absent`), a bigint, a string, an array of these, or a Uint8Array
  // (`Bytes`); `waits` says it may wait, so the output is written out
  // first, as before a read. A map, not an object, so that a name such as
  // "constructor" finds nothing.
@HOST_SUPPORT@  const HOST = new Map([
@HOST_OPERATIONS@  ]);
  // A `Host.Wire` as plain data, and back. `Items` may nest `room` deep,
  // as on the other runners. An answer that is none of the five is
  // `Absent`.
  const fromWire = (wire, room) => {
    switch (wire.tag) {
      case SHAPE.wireNumber:
        return wire[SHAPE.wireValue];
      case SHAPE.wireWords:
        return wire[SHAPE.wireText];
      case SHAPE.wireItems: {
        if (room === 0) {
          throw new IoError("a host operation's argument nests more than @WIRE_DEPTH@ deep");
        }
        const items = [];
        for (let l = wire[SHAPE.wireList]; l.tag === SHAPE.cons; l = l[SHAPE.tail]) {
          items.push(fromWire(l[SHAPE.head], room - 1));
        }
        return items;
      }
      case SHAPE.wireBytes: {
        const bytes = [];
        for (let l = wire[SHAPE.wireBuffer]; l.tag === SHAPE.cons; l = l[SHAPE.tail]) {
          bytes.push(Number(l[SHAPE.head]));
        }
        return Uint8Array.from(bytes);
      }
      default:
        return null;
    }
  };
  const toWire = (plain) => {
    if (typeof plain === "bigint") return { tag: SHAPE.wireNumber, [SHAPE.wireValue]: plain };
    if (typeof plain === "string") return { tag: SHAPE.wireWords, [SHAPE.wireText]: plain };
    if (Array.isArray(plain)) {
      let list = { tag: SHAPE.nil };
      for (let i = plain.length - 1; i >= 0; i--) {
        list = { tag: SHAPE.cons, [SHAPE.head]: toWire(plain[i]), [SHAPE.tail]: list };
      }
      return { tag: SHAPE.wireItems, [SHAPE.wireList]: list };
    }
    if (plain instanceof Uint8Array) return { tag: SHAPE.wireBytes, [SHAPE.wireBuffer]: byteList(plain) };
    return { tag: SHAPE.wireAbsent };
  };

  // Performs an operation of `{IO}`, which is `Plus IO NoOp`, or of
  // `{Fail, IO}`, which is `Plus Fail (Plus IO NoOp)`: its reply.
  // `Fail.stop msg` stops the run; it returns `Empty`, so there's nothing to
  // resume with.
  const perform = (o) => {
    while (o.tag === SHAPE.right) o = o[SHAPE.rightOp];
    if (o.tag !== SHAPE.left) {
      throw new Error("internal error: an operation outside `IO` and `Fail`");
    }
    const op = o[SHAPE.leftOp];
    switch (op.tag) {
      case SHAPE.stop:
        throw new FailError(op[SHAPE.stopMessage]);
      case SHAPE.print:
        print(op[SHAPE.printText]);
        return { tag: SHAPE.unit };
      case SHAPE.readLine: {
        leaveKeys();
        flush();
        const line = readLine();
        return line === null
          ? { tag: SHAPE.nothing }
          : { tag: SHAPE.just, [SHAPE.someValue]: line };
      }
      case SHAPE.readAll:
        leaveKeys();
        flush();
        return readAll();
      // Terminal control (docs/proposals/terminal-io.md §4.2, §4.7). The
      // size is kept by the launcher, which owns `process.stdout`.
      case SHAPE.console:
        return {
          [SHAPE.consoleInput]: { tag: inputIsTerminal ? SHAPE.true_ : SHAPE.false_ },
          [SHAPE.consoleOutput]: { tag: outputIsTerminal ? SHAPE.true_ : SHAPE.false_ },
          [SHAPE.consoleColumns]: BigInt(outputIsTerminal ? terminalState[COLUMNS] : 0),
          [SHAPE.consoleRows]: BigInt(outputIsTerminal ? terminalState[ROWS] : 0),
        };
      case SHAPE.keysMode:
        if (op[SHAPE.keysModeOn].tag === SHAPE.true_) enterKeys();
        else leaveKeys();
        return { tag: SHAPE.unit };
      case SHAPE.readBytes: {
        flush();
        const bytes = readBytes();
        return bytes === null
          ? { tag: SHAPE.nothing }
          : { tag: SHAPE.just, [SHAPE.someValue]: byteList(bytes) };
      }
      case SHAPE.write:
        flush();
        writing(() => writeAll(Buffer.from(op[SHAPE.writeText], "utf8")));
        return { tag: SHAPE.unit };
      case SHAPE.randomSeed: {
        // Eight random bytes as a `Nat`, a bigint: the OS's entropy.
        // (Bytes, not a 64-bit view: bit reinterpretation lives only in the
        // canonical-bits module, D701.)
        const bytes = new Uint8Array(8);
        globalThis.crypto.getRandomValues(bytes);
        let seed = 0n;
        for (const byte of bytes) seed = (seed << 8n) | BigInt(byte);
        return seed;
      }
      // Standard error, after what is pending on standard output; a
      // standard error that can't be written to is ignored.
      case SHAPE.printError: {
        leaveKeys();
        flush();
        const bytes = Buffer.from(op[SHAPE.printErrorText] + "\n", "utf8");
        writing(() => {
          let offset = 0;
          while (offset < bytes.length) {
            try {
              offset += __fs.writeSync(2, bytes, offset, bytes.length - offset);
            } catch (e) {
              if (e.code === "EAGAIN") {
                pause();
                continue;
              }
              break;
            }
          }
        });
        return { tag: SHAPE.unit };
      }
      case SHAPE.args: {
        let list = { tag: SHAPE.nil };
        for (let i = programArgs.length - 1; i >= 0; i--) {
          list = { tag: SHAPE.cons, [SHAPE.head]: programArgs[i], [SHAPE.tail]: list };
        }
        return list;
      }
      case SHAPE.host: {
        const call = op[SHAPE.hostCall];
        const name = call[SHAPE.pairFirst];
        const operation = HOST.get(name);
        if (operation === undefined) throw new IoError(`this runner can't perform \`${name}\``);
        const argument = fromWire(call[SHAPE.pairSecond], @WIRE_DEPTH@);
        if (operation.waits) flush();
        return toWire(operation.perform(argument));
      }
      default:
        throw new Error("internal error: an unknown `IO` operation");
    }
  };

  // The machine of `stitchwort_core::step`: the focus, and a stack of
  // frames on the heap. Each `Recur` that reaches a `Tie` is a tick; with
  // no tick limit, the runner just goes on.
  //
  // A handler around partial code (`foldD done call d`,
  // docs/proposals/partial-handlers.md §5.1) is an `F_HANDLE` frame below
  // `d`. `Now v` reaching it runs `done v`; a tick passes it by; every
  // operation reaching it is captured: the frames above it, their marks
  // (relative to the first of them), the operation's continuation and the
  // `Map` frames it passed become the resumption `k`, and `call op k` runs
  // below it. Stepping `k y` pushes the handler and the frames back. Frames
  // are never changed once made (an `F_AWAIT`'s `upper` is pushed back, not
  // emptied), so a captured slice can be pushed back any number of times:
  // a handler that resumes more than once copies nothing but the pointers.
  const EVAL = 0, ENTER = 1, COMP = 2, RET = 3;
  const F_BIND = 0, F_MAP = 1, F_TIE = 2, F_AWAIT = 3, F_HANDLE = 4;
  // Translates a reply back through the `Map` frames an operation passed
  // (`back`, innermost first, so they're undone outermost first).
  const translateBack = (frames, back, v) => {
    for (let i = back.length - 1; i >= 0; i--) {
      const [j, source] = back[i];
      v = frames[j].reply(source)(v);
    }
    return v;
  };
  // In `COMP` mode, `a` is a computation and `pending` the continuations
  // waiting for its result: the effect runtime's list, kept apart from the
  // machine's frames, so routing an operation looks only at `Map` and `Tie`
  // frames, never at a computation's continuations one by one
  // (docs/proposals/effect-runtime.md §9.1). `marks` holds the positions of
  // the `Map` and `Tie` frames in `frames`, bottom first, and routing walks
  // only those, never the `Bind` and `Await` frames between them (§9.1.6): a
  // deep non-tail recursion leaves an `Await` per level.
  const run = (delay) => {
    let mode = EVAL, a = delay, b, pending = null;
    const frames = [];
    const marks = [];
    for (;;) {
      switch (mode) {
        case EVAL:
          switch (a.kind) {
            case D_NOW:
              mode = RET;
              a = a.a;
              break;
            case D_LIFT:
              mode = COMP;
              a = a.a;
              pending = null;
              break;
            case D_BIND:
              frames.push({ k: F_BIND, f: a.b });
              a = a.a;
              break;
            case D_MAP:
              marks.push(frames.length);
              frames.push({ k: F_MAP, inject: a.a[SHAPE.inject], reply: a.a[SHAPE.reply] });
              a = a.b;
              break;
            case D_PFIX:
              // Building `pfix f x` ran nothing; stepping it enters the body.
              mode = ENTER;
              b = a.b;
              a = a.a;
              break;
            case D_FOLD:
              // Entering a handler: its frame waits below the handled
              // computation. No tick.
              marks.push(frames.length);
              frames.push({ k: F_HANDLE, done: a.a, call: a.b });
              a = a.c;
              break;
            case D_RESUMED: {
              // `k y`: the handler and the captured frames go back on top.
              const captured = a.a;
              const v = translateBack(captured.frames, captured.back, a.b);
              marks.push(frames.length);
              frames.push({ k: F_HANDLE, done: captured.done, call: captured.call });
              const base = frames.length;
              for (const f of captured.frames) frames.push(f);
              for (const k of captured.marks) marks.push(k + base);
              mode = COMP;
              a = captured.cont(v);
              pending = captured.after;
              break;
            }
            default:
              throw new Error("internal error: running something that isn't a `Delay`");
          }
          break;
        case ENTER:
          marks.push(frames.length);
          frames.push({ k: F_TIE, f: a });
          mode = EVAL;
          a = a(b);
          break;
        case COMP: {
          a = effRun(a, pending);
          if (a.tag === SHAPE.done) {
            mode = RET;
            a = a[SHAPE.doneValue];
            break;
          }
          let op = a[SHAPE.callOp];
          const cont = a[SHAPE.callRest];
          const after = effPending;
          // The operation leaves the focus, outwards through the marked
          // frames.
          const back = [];
          let entered = false;
          @COUNT_OPERATION@for (let p = marks.length - 1; p >= 0; p--) {
            const j = marks[p];
            const frame = frames[j];
            @COUNT_VISIT@if (frame.k === F_HANDLE) {
              // Captured: the frames above the handler become `k`.
              @COUNT_CAPTURE@const base = j + 1;
              const captured = {
                done: frame.done,
                call: frame.call,
                frames: frames.splice(base),
                marks: marks.splice(p + 1).map((k) => k - base),
                cont,
                after,
                back: back.map(([k, s]) => [k - base, s]),
              };
              frames.pop();
              marks.pop();
              mode = EVAL;
              a = frame.call(op)((y) => new StitchwortDelay(D_RESUMED, captured, y, undefined));
              entered = true;
              break;
            } else if (frame.k === F_MAP) {
              const target = frame.inject(op);
              back.push([j, op]);
              op = target;
            } else if (frame.k === F_TIE) {
              if (op.tag !== SHAPE.left) {
                op = op[SHAPE.rightOp];
                continue;
              }
              // A recursion request: one tick.
              @COUNT_TICK@const request = op[SHAPE.leftOp][SHAPE.recurArg];
              const upper = frames.splice(j);
              const upperMarks = marks.splice(p);
              const tail =
                upper.length === 1 && cont === DONE_K && after === null && back.length === 0;
              if (!tail) {
                frames.push({
                  k: F_AWAIT,
                  cont,
                  after,
                  upper,
                  marks: upperMarks.map((k) => k - j),
                  back: back.map(([k, s]) => [k - j, s]),
                });
              }
              mode = ENTER;
              a = frame.f;
              b = request;
              entered = true;
              break;
            }
          }
          if (entered) break;
          // For the host.
          const reply = translateBack(frames, back, perform(op));
          a = cont(reply);
          pending = after;
          break;
        }
        case RET: {
          const frame = frames.pop();
          if (frame === undefined) return a;
          switch (frame.k) {
            case F_BIND:
              mode = EVAL;
              a = frame.f(a);
              break;
            case F_MAP:
            case F_TIE:
              marks.pop();
              break;
            case F_HANDLE:
              marks.pop();
              mode = EVAL;
              a = frame.done(a);
              break;
            case F_AWAIT: {
              const v = translateBack(frame.upper, frame.back, a);
              const base = frames.length;
              for (const f of frame.upper) frames.push(f);
              for (const k of frame.marks) marks.push(k + base);
              mode = COMP;
              a = frame.cont(v);
              pending = frame.after;
              break;
            }
          }
          break;
        }
      }
    }
  };

  // A stack overflow's trace names the functions that were running, which
  // is what the message about it says (`depthNote`).
  Error.stackTraceLimit = 64;
  const depthNote = (e) => {
    const counts = new Map();
    for (const line of String(e.stack || "").split("\n")) {
      const m = /^\s+at (?:async )?([^\s(]+) \(/.exec(line);
      if (m) counts.set(m[1], (counts.get(m[1]) || 0) + 1);
    }
    const top = [...counts].sort((a, b) => b[1] - a[1]).slice(0, 3);
    return top.length === 0
      ? ""
      : "; the deepest calls were of " + top.map(([name, n]) => "`" + name.replace(/^\$/, "").replace(/\$d/g, ".").replace(/\$p/g, "'") + "` (" + n + " of the last 64 frames)").join(", ");
  };

  // What V8 throws for a string longer than it can hold, or repeated a
  // number of times past any length. It doesn't say how long.
  const textTooLong = (e) =>
    e instanceof RangeError && (e.message === "Invalid string length" || e.message.startsWith("Invalid count value"));

  let code = 0;
  let message = "";
  try {
    const result = run(MAIN());
    flush();
    // `main` returning an `ExitStatus` ends as its number, a `Nat`.
    if (typeof result === "bigint" && result !== 0n) {
      code = @EXIT_STATUS@;
      message = String(result);
    }
  } catch (e) {
    // What was printed before the error still appears. The first error is
    // the one reported. An error raised while this thread held the lock (a
    // stack that ran out in `print`) may have left it taken.
    Atomics.compareExchange(held, HELD_LOCK, WORKER_HOLDS, 0);
    try {
      flush();
    } catch {}
    if (e instanceof FailError) {
      code = @EXIT_FAIL@;
      message = e.message;
    } else if (e instanceof IoError) {
      code = @EXIT_IO@;
      message = e.message;
    } else if (e instanceof RangeError || (e instanceof Error && e.name === "InternalError")) {
      code = @EXIT_RESOURCE@;
      message = textTooLong(e) ? "@TEXT_TOO_LONG@" : e.message + depthNote(e);
    } else if (e instanceof Error && (e.name === "Unreachable" || e.message === "unreachable")) {
      code = @EXIT_UNREACHABLE@;
      message = e.at ?? "";
    } else {
      throw e;
    }
  }
  @REPORT_COUNTS@if (code !== 0) {
    __fs.writeFileSync(errorFile, message);
    process.exit(code);
  }
}
"#;

/// `run.mjs`: starts `program.mjs` in a worker thread with a large stack.
/// A worker's stack can be far larger than the main thread's, which is
/// limited by the operating system's.
const LAUNCHER: &str = r#"// Generated by stitchwort: runs program.mjs (`stitchwort run --js`).
import { Worker } from "node:worker_threads";
import { fstatSync, lstatSync, rmdirSync, unlinkSync, write, writeFileSync, writeSync } from "node:fs";
import { Socket } from "node:net";
import { isAbsolute, join } from "node:path";
import { isatty } from "node:tty";
import { spawnSync } from "node:child_process";

// A device or inode number of a `bigint` stat as `stitchwort` writes it: Node
// gives one from 2^63 up as a negative number, and macOS makes a pipe's of all
// 64 bits.
const unsigned = (number) => String(BigInt.asUintN(64, number));

// The error file, then the program's arguments. Before them, what
// `stitchwort` says of itself, which a run by hand leaves out.
const programArgs = process.argv.slice(2);
const option = (name) =>
  programArgs[0]?.startsWith(name) ? programArgs.shift().slice(name.length) : null;
const parentPipe = option("@PARENT_PIPE@");
const temporaryFolder = option("@TEMPORARY_FOLDER@");
const ignoredSignals = option("@IGNORED_SIGNALS@")?.split(",") ?? [];
const errorFile = programArgs.shift();

// The terminal (docs/proposals/terminal-io.md §4.7, §5). Keys mode is the
// worker's, through `stty`; this thread owns the size, and puts the terminal
// back however the run ends. [keys mode on, screen set up, columns, rows].
const terminalState = new Int32Array(new SharedArrayBuffer(16));
let savedSettings = null;
if (isatty(0)) {
  const saved = spawnSync("stty", ["-g"], { stdio: ["inherit", "pipe", "ignore"], encoding: "utf8" });
  if (saved.status === 0 && saved.stdout.trim() !== "") savedSettings = saved.stdout.trim();
}
if (isatty(1)) {
  const updateSize = () => {
    terminalState[2] = process.stdout.columns || 0;
    terminalState[3] = process.stdout.rows || 0;
  };
  updateSize();
  process.stdout.on("resize", updateSize);
}
// Leaves keys mode if it's still on. `limits` are options for `spawnSync`.
const restoreTerminal = (limits = {}) => {
  if (terminalState[0] === 0) return;
  terminalState[0] = 0;
  if (terminalState[1] === 1) {
    terminalState[1] = 0;
    try {
      writeSync(1, "\x1b[?7h\x1b[?25h\x1b[?1049l");
    } catch {}
  }
  if (savedSettings !== null) {
    // GNU stty can report failure after restoring: ignored.
    spawnSync("stty", [savedSettings], { stdio: ["inherit", "ignore", "ignore"], ...limits });
  }
};
// What the program has printed and the worker hasn't written yet (see the
// worker): [lock, length, writing], and the bytes. The worker computes
// without yielding, so only this thread can write them when a signal comes.
const held = new Int32Array(new SharedArrayBuffer(12));
const heldBytes = new Uint8Array(new SharedArrayBuffer(1 << 18));
const LAUNCHER_HOLDS = 2;
const HELD_WRITING = 2;
const WORKER_WRITES = 1, RUN_ENDS = 2;
// Takes the bytes not yet written. The worker holds the lock for a few
// operations on memory only, so the wait is bounded; a worker that died
// holding it isn't waited for.
const takeHeld = () => {
  let locked = false;
  for (let tries = 0; tries < 10_000_000 && !locked; tries++) {
    locked = Atomics.compareExchange(held, 0, 0, LAUNCHER_HOLDS) === 0;
  }
  const bytes = heldBytes.slice(0, held[1]);
  held[1] = 0;
  if (locked) Atomics.store(held, 0, 0);
  return bytes;
};
// `process.exit` would hang while the worker is blocked reading standard
// input, so a signal puts the terminal back, has what the program had
// printed written, then takes its default action. That is a write the
// worker has begun (a large text may be more than a pipe holds), which this
// waits for, then what is held; from here on the worker begins no other.
// Standard output may be a pipe that is full and that nobody reads: the
// writing gets half a second in all, and a second signal ends the run at
// once, unless it is the first one again.
// `timeout`, and a terminal that closes, signal the whole process group, and
// `stitchwort` passes on the signal it gets too, so this process gets one
// request twice or more. The copies are milliseconds apart; a second Ctrl-C
// from somebody who saw the first do nothing takes longer than this.
const SAME_REQUEST_MS = 200;
// When the run began to end: null while it isn't ending.
let endingSince = null;
const writeHeldThen = (end) => {
  Atomics.or(held, HELD_WRITING, RUN_ENDS);
  setTimeout(end, 500);
  const writeFrom = (bytes, offset) => {
    write(1, bytes, offset, bytes.length - offset, null, (e, written) => {
      if (e && e.code === "EAGAIN") setTimeout(() => writeFrom(bytes, offset), 2);
      else if (e || offset + written >= bytes.length) end();
      else writeFrom(bytes, offset + written);
    });
  };
  const afterTheWorker = () => {
    if ((Atomics.load(held, HELD_WRITING) & WORKER_WRITES) !== 0) {
      setTimeout(afterTheWorker, 2);
      return;
    }
    const bytes = takeHeld();
    if (bytes.length === 0) end();
    else writeFrom(bytes, 0);
  };
  afterTheWorker();
};
// `stitchwort` removes the folder it made for this run, which this file is
// in, when the run is over. Once it is gone this process does, as its last
// act, and nothing else: only the folder of that device and inode, by the
// whole path `stitchwort` gave, not a link or another folder found there;
// and in it only the files `stitchwort` names, so that a folder with
// anything more in it stays.
let orphaned = false;
const removeFolderIfOrphaned = () => {
  const named = /^(\d+:\d+):(.+)$/s.exec(temporaryFolder ?? "");
  if (!orphaned || named === null) return;
  const [, identity, folder] = named;
  try {
    const found = lstatSync(folder, { bigint: true });
    if (!isAbsolute(folder) || !found.isDirectory()) return;
    if (`${unsigned(found.dev)}:${unsigned(found.ino)}` !== identity) return;
    for (const name of @FILE_NAMES@) {
      try {
        unlinkSync(join(folder, name));
      } catch {}
    }
    rmdirSync(folder);
  } catch {}
};
// For a run that ends by itself just after `stitchwort` has gone.
process.on("exit", removeFolderIfOrphaned);
// Node doesn't ignore what it was started ignoring: a handler that does
// nothing does.
for (const signal of ignoredSignals) process.on(signal, () => {});
for (const signal of ["SIGINT", "SIGTERM", "SIGHUP"]) {
  if (ignoredSignals.includes(signal)) continue;
  process.on(signal, () => {
    restoreTerminal();
    const end = () => {
      removeFolderIfOrphaned();
      process.removeAllListeners(signal);
      process.kill(process.pid, signal);
    };
    if (endingSince === null) {
      endingSince = performance.now();
      writeHeldThen(end);
    } else if (performance.now() - endingSince > SAME_REQUEST_MS) {
      end();
    }
  });
}

// `stitchwort` alone holds the other end of this pipe and never writes to
// it, so its end means that `stitchwort` is gone, SIGKILL included: the run
// ends as on a signal. This thread sees it while the program computes, as
// the worker has the program. An error on the pipe ends nothing. The pipe
// is `unref`ed, so that it doesn't keep a finished run going, and is known
// by its inode too, in case a `node` that is a script closed it on the way.
if (parentPipe !== null) {
  const [fd, inode] = parentPipe.split(":");
  try {
    const found = fstatSync(Number(fd), { bigint: true });
    if (found.isFIFO() && unsigned(found.ino) === inode) {
      const pipe = new Socket({ fd: Number(fd), readable: true, writable: false });
      pipe.on("error", () => {});
      pipe.on("end", () => {
        orphaned = true;
        // A run that a signal is ending already is over in half a second.
        if (endingSince !== null) return;
        endingSince = performance.now();
        // `stty` waits for ever if it's stopped, and nobody is left to see it.
        restoreTerminal({ timeout: 1000, killSignal: "SIGKILL" });
        writeHeldThen(() => {
          removeFolderIfOrphaned();
          process.kill(process.pid, "SIGKILL");
        });
      });
      pipe.resume();
      pipe.unref();
    }
  } catch {}
}

const worker = new Worker(new URL("./program.mjs", import.meta.url), {
  workerData: { errorFile, terminalState, savedSettings, programArgs, held, heldBytes: heldBytes.buffer },
  resourceLimits: { stackSizeMb: @STACK_MB@ },
});
let failed = false;
worker.on("error", (e) => {
  failed = true;
  restoreTerminal();
  // Running out of stack while the module loads, or out of memory.
  if (e && (e.name === "RangeError" || e.code === "ERR_WORKER_OUT_OF_MEMORY")) {
    writeFileSync(errorFile, e.message);
    process.exitCode = @EXIT_RESOURCE@;
  } else if (e && e.name === "Unreachable") {
    // A constant computed from an open goal, when the module loads.
    writeFileSync(errorFile, e.at ?? "");
    process.exitCode = @EXIT_UNREACHABLE@;
  } else {
    console.error(e);
    process.exitCode = 1;
  }
});
worker.on("exit", (code) => {
  restoreTerminal();
  if (!failed) process.exitCode = code;
});
"#;
