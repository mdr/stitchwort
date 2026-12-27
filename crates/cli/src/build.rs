//! `stitchwort build TARGET [-o OUT]`: a standalone executable (stage S3 of
//! docs/proposals/standalone-executables.md, D1287–D1289).
//!
//! It checks and lowers `main` exactly as `run` does, encodes the lowered
//! program with its limits ([`stitchwort_rt::encode`]), and writes it as
//! read-only data in an object file, `program.o`: `sw_program`, with a
//! manifest, `sw_native_manifest`, that names the runtime library's
//! `sw_run_machine` to run it. Then it links that with the runtime library,
//! `libstitchwort_standalone.a` (`crates/standalone`, which has C `main`,
//! the machine and the host), using the system's C compiler as the linker.
//! The executable needs neither `stitchwort` nor the source. A
//! `stitchwort` built for musl links it statically, with musl inside the
//! runtime library, so it runs on any Linux of its architecture.
//!
//! With `--native` (stage S5), every body `main` reaches is compiled
//! instead, as `run --native` would compile it (`stitchwort_native::aot`),
//! into the object: the code, the tables and literals it reads in place of
//! the program (stage NO6 of native-only.md: `stitchwort_rt::linked`), and
//! a manifest that names `sw_run_native` and says where they are. The
//! linker drops what nothing reaches, so that executable has no machine,
//! bytecode compiler or codec.
//!
//! With `--optimize`, clang makes that machine code instead of Cranelift
//! (`stitchwort_native::clang`), and the code is linked from its objects.

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use object::write::{Object, StandardSection, Symbol, SymbolSection};
use object::{
    Architecture, BinaryFormat, Endianness, SectionKind, SymbolFlags, SymbolKind, SymbolScope,
};
use stitchwort_cli::project::{analyse, project_sources};
use stitchwort_syntax::ast::Decl;

use super::{
    CacheArgs, discard, load_main, locate_project, new_session, project_name, refuse_open_goals,
    report,
};

/// The runtime library's file name.
pub const LIBRARY: &str = "libstitchwort_standalone.a";

/// The environment variable that names the runtime library, overriding
/// where `build` looks for it.
pub const LIBRARY_VARIABLE: &str = "STITCHWORT_RUNTIME";

/// The native libraries the runtime library needs on the link line: what
/// `rustc --print native-static-libs` lists for it (on macOS, rustc 1.99:
/// `-liconv -lSystem -lc -lm`). On macOS `-liconv` is left out: nothing in
/// the library uses an `iconv` symbol, and under Nix it would resolve to a
/// `/nix/store` copy. A test checks these against rustc's list for the
/// standard library. On musl the library holds musl's C library and
/// unwinder itself (crates/standalone/build.rs), and needs only the C
/// compiler's `libgcc` (musl's `long double` arithmetic).
pub const NATIVE_LIBS: &[&str] = if cfg!(target_os = "macos") {
    &["-lSystem", "-lc", "-lm"]
} else if cfg!(target_env = "musl") {
    &["-lgcc"]
} else {
    &[
        "-lgcc_s",
        "-lutil",
        "-lrt",
        "-lpthread",
        "-lm",
        "-ldl",
        "-lc",
    ]
};

/// The linker flag that drops what nothing reaches, which is most of the
/// library (the static library holds all of `std`).
const DEAD_STRIP: &str = if cfg!(target_os = "macos") {
    "-Wl,-dead_strip"
} else {
    "-Wl,--gc-sections"
};

/// The linker flags before the inputs. On musl: a static executable, with
/// no C library or start files but the ones inside the runtime library,
/// whose `crt1.o` defines `_start`; and the table of unwind information
/// that unwinding a panic looks up, which `gcc` leaves out of static links.
const LINK_FLAGS: &[&str] = if cfg!(target_env = "musl") {
    &[
        "-static",
        "-nostdlib",
        "-Wl,-u,_start",
        "-Wl,--eh-frame-hdr",
    ]
} else {
    &[]
};

/// Whether `build` compiles to native code.
#[derive(Clone, Copy)]
pub enum NativeMode {
    /// The machine's object (`build --machine`).
    No,
    /// `--native`: native code or an error, never the machine (D3449).
    Required { verbose: bool },
    /// `--optimize`: native code by clang, at most `jobs` of it at once, or
    /// an error, never another way of building.
    Optimized { verbose: bool, jobs: usize },
    /// Native code where the program compiles to it, else the machine's
    /// object with one warning naming why (D3449; whole program).
    IfPossible { verbose: bool },
}

/// The flag's name, `--optimize`.
pub const OPTIMIZE: &str = "optimize";

/// How `--optimize` makes native code.
#[cfg(feature = "native")]
type Optimizer = stitchwort_native::clang::Build;
#[cfg(not(feature = "native"))]
type Optimizer = std::convert::Infallible;

/// `--optimize`'s clang, or why there is none (the message, then its notes).
/// The folder it keeps code in isn't known yet.
#[cfg(feature = "native")]
fn optimizer(jobs: usize) -> Result<Optimizer, Vec<String>> {
    use stitchwort_native::clang;
    let clang = clang::Clang::find().map_err(|mut why| {
        why[0] = format!("`--{OPTIMIZE}` needs clang: {}", why[0]);
        why.push(format!("without `--{OPTIMIZE}`, `build` doesn't need it"));
        why
    })?;
    if !clang::TESTED_HERE {
        eprintln!(
            "warning: `--{OPTIMIZE}` hasn't been tested on this kind of machine ({} {})",
            std::env::consts::OS,
            std::env::consts::ARCH
        );
    }
    Ok(clang::Build {
        clang,
        cache: None,
        jobs,
    })
}

#[cfg(not(feature = "native"))]
fn optimizer(_jobs: usize) -> Result<Optimizer, Vec<String>> {
    Err(vec![super::NO_NATIVE_FEATURE.to_string()])
}

/// `build TARGET [-o OUT]`: `TARGET` is a file, a project folder (whose one
/// namespace with a `main` is built), or the full name of a function in the
/// project. `OUT` is, by default, the file's or folder's name, or the
/// function's namespace's, in the current folder. `native`: with
/// `--native`, `Some(verbose)`: the bodies `main` reaches are compiled
/// into the object where they compile, and with `verbose` it says on standard
/// error what was compiled, and why anything wasn't. `profiling` (with
/// `--native`) is for `task profile:native`.
pub fn build_executable(
    target: &str,
    out: Option<&Path>,
    project: Option<&Path>,
    native: NativeMode,
    profiling: Profiling,
    cache: &CacheArgs,
    mut phases: super::phases::Phases,
) -> ExitCode {
    #[cfg(not(feature = "native"))]
    if matches!(native, NativeMode::Required { .. }) {
        eprintln!("error: {}", super::NO_NATIVE_FEATURE);
        return ExitCode::FAILURE;
    }
    // Before the program is checked, which may take a while.
    #[cfg_attr(not(feature = "native"), allow(unused_mut))]
    let mut optimizer = match native {
        NativeMode::Optimized { jobs, .. } => match optimizer(jobs) {
            Ok(optimizer) => Some(optimizer),
            Err(why) => {
                report_refusal(&why);
                return ExitCode::FAILURE;
            }
        },
        _ => None,
    };
    let (entry, project, default_name) = if Path::new(target).is_dir() {
        if project.is_some() {
            eprintln!(
                "error: `{target}` is a project folder: give the project once, as the target or \
                 with --project"
            );
            return ExitCode::FAILURE;
        }
        let dir = Path::new(target);
        let Some(entry) = project_entry(dir) else {
            return ExitCode::FAILURE;
        };
        (entry, Some(dir), project_name(dir))
    } else if super::is_file_target(target) {
        let stem = Path::new(target)
            .file_stem()
            .map_or("main".into(), |s| s.to_string_lossy().into_owned());
        (target.to_string(), None, stem)
    } else {
        (target.to_string(), project, namespace_name(target))
    };
    let out = out.map_or_else(|| PathBuf::from(default_name), Path::to_path_buf);
    if out.is_dir() {
        // Building a project folder from the folder it's in, say.
        eprintln!(
            "error: can't write the executable to {}: it's a folder\n  note: name the \
             executable with -o",
            out.display()
        );
        return ExitCode::FAILURE;
    }
    let (session, main, goals) = match load_main(&entry, project, cache) {
        Ok(loaded) => loaded,
        Err(code) => return code,
    };
    phases.mark("load and check");
    if refuse_open_goals(goals) {
        return ExitCode::FAILURE;
    }
    if let Some(line) = session.running_with_goals(&main) {
        eprintln!("warning: {line}");
    }
    super::warn_natives_off(&session);
    let lowered = session.lower_fast(&main);
    phases.mark("lowering");
    let program = match lowered {
        Ok(program) => program,
        Err(e) => {
            report(&session.sources, &[e.diagnostic(&main)]);
            return ExitCode::FAILURE;
        }
    };
    let limits = stitchwort_rt::Limits::from_core(session.elab.options.limits);
    let native_cache = super::native_code_cache(&entry, project, cache);
    #[cfg(feature = "native")]
    if let Some(optimizer) = &mut optimizer {
        // Beside Cranelift's.
        optimizer.cache = (native_cache.as_ref()).map(|path| path.with_file_name("native-clang"));
    }
    discard(session);
    let machine = || {
        (
            vec![program_object(&stitchwort_rt::encode(&program, &limits))],
            None,
        )
    };
    let (object, pc_map) = match native {
        NativeMode::Required { verbose } | NativeMode::Optimized { verbose, .. } => {
            match native_object(
                &program,
                &limits,
                verbose,
                profiling,
                native_cache.as_deref(),
                optimizer.as_ref(),
            ) {
                Ok(object) => {
                    phases.mark("native code");
                    object
                }
                Err(why) => {
                    phases.mark("native code");
                    report_refusal(&why);
                    return ExitCode::FAILURE;
                }
            }
        }
        NativeMode::IfPossible { verbose } => {
            match native_object(
                &program,
                &limits,
                verbose,
                profiling,
                native_cache.as_deref(),
                None,
            ) {
                Ok(object) => {
                    phases.mark("native code");
                    object
                }
                Err(why) => {
                    phases.mark("native code (refused)");
                    super::warn_machine_fallback(
                        "building the machine's executable, not native code",
                        &why,
                        verbose,
                    );
                    let object = machine();
                    phases.mark("machine encoding");
                    object
                }
            }
        }
        NativeMode::No => {
            let object = machine();
            phases.mark("machine encoding");
            object
        }
    };
    let linked = link(&object, &out);
    phases.mark("link");
    if let Err(message) = linked {
        eprint!("{message}");
        return ExitCode::FAILURE;
    }
    if let Some(map) = pc_map {
        let mut path = out.into_os_string();
        path.push(".pcmap.json");
        if let Err(e) = std::fs::write(&path, map) {
            eprintln!("error: can't write {}: {e}", Path::new(&path).display());
            return ExitCode::FAILURE;
        }
    }
    ExitCode::SUCCESS
}

/// What a native build adds for profiling; both off by default.
#[derive(Clone, Copy, Debug, Default)]
#[cfg_attr(not(feature = "native"), allow(dead_code))]
pub struct Profiling {
    /// Each body counts its entries, for a profiling runtime
    /// (`Options::count_bodies`).
    pub count_bodies: bool,
    /// The machine code's map to bytecode, written beside the executable
    /// as `OUT.pcmap.json` (`Options::pc_map`, [`pc_map_json`]).
    pub pc_map: bool,
}

/// The `--pc-map` file: `{"bodies": [{"symbol", "size", "instrs",
/// "stretches": [[start, end, pc, part], ...]}]}`, offsets from the
/// body's symbol, `pc` null before the first instruction, `part` a
/// `Part::name`.
#[cfg(feature = "native")]
fn pc_map_json(map: &[stitchwort_native::n1::BodyMap]) -> String {
    let bodies: Vec<serde_json::Value> = map
        .iter()
        .map(|body| {
            let stretches: Vec<serde_json::Value> = body
                .stretches
                .iter()
                .map(|s| serde_json::json!([s.start, s.end, s.pc, s.part.name()]))
                .collect();
            serde_json::json!({
                "symbol": body.symbol,
                "size": body.size,
                "instrs": body.instrs,
                "stretches": stretches,
            })
        })
        .collect();
    serde_json::json!({ "bodies": bodies }).to_string()
}

/// The function a project folder's executable runs: `main` of the one
/// namespace that declares one. `None`, having said why, if there isn't
/// exactly one.
fn project_entry(dir: &Path) -> Option<String> {
    let project = locate_project(Some(dir), "build", "build hello.sw")?;
    let mut session = new_session(false);
    let sources = match project_sources(&project.files, &project.name, &mut session.sources) {
        Ok(sources) => sources,
        Err(diagnostics) => {
            report(&session.sources, &diagnostics);
            return None;
        }
    };
    let analysis = analyse(&mut session, &project.name, sources);
    if !analysis.diagnostics.is_empty() {
        report(&session.sources, &analysis.diagnostics);
        return None;
    }
    let with_main: Vec<&str> = analysis
        .namespaces
        .iter()
        .filter(|namespace| {
            namespace.modules().iter().any(|module| {
                module
                    .decls
                    .iter()
                    .any(|decl| matches!(decl, Decl::Signature { name, .. } if name.text == "main"))
            })
        })
        .map(|namespace| namespace.name.as_str())
        .collect();
    let example = |namespace: &str| {
        format!(
            "stitchwort build {namespace}.main --project {}",
            dir.display()
        )
    };
    match with_main[..] {
        [namespace] => Some(format!("{namespace}.main")),
        [] => {
            eprintln!(
                "error: no namespace of project {}/ declares `main`",
                project.name
            );
            eprintln!(
                "  note: name the function to build, as in `{}`",
                example("Name")
            );
            None
        }
        [first, ..] => {
            eprintln!(
                "error: more than one namespace of project {}/ declares `main`: {}",
                project.name,
                with_main.join(", ")
            );
            eprintln!("  note: name the one to build, as in `{}`", example(first));
            None
        }
    }
}

/// The default name of the executable for a function of the project: its
/// namespace's last part, in lower case (`Rogue.main` gives `rogue`).
fn namespace_name(function: &str) -> String {
    let mut parts = function.rsplit('.');
    parts.next();
    parts
        .next()
        .map_or("main".to_string(), str::to_ascii_lowercase)
}

/// The object files of a native build (clang's too, under `--optimize`), and
/// the `--pc-map` file.
type NativeObjects = (Vec<Vec<u8>>, Option<String>);

/// `build --native`: the object of [`finish_object`], with the native code
/// of every body `main` reaches (`stitchwort_native::aot`), or, if any
/// can't be compiled, why (the message, then its notes): an error for
/// `--native`, a warning and the machine's object otherwise (stage NO5 of
/// docs/proposals/native-only.md, D3449). With `verbose`, says what was
/// compiled.
#[cfg(feature = "native")]
fn native_object(
    program: &stitchwort_rt::Program,
    limits: &stitchwort_rt::Limits,
    verbose: bool,
    profiling: Profiling,
    cache: Option<&Path>,
    optimizer: Option<&Optimizer>,
) -> Result<NativeObjects, Vec<String>> {
    use stitchwort_native::aot::{Backend, compile_object_with};
    let image = stitchwort_rt::code::compile(program);
    let options = stitchwort_native::n1::Options {
        trace_refcounts: false,
        count_bodies: profiling.count_bodies,
        pc_map: profiling.pc_map,
        number_words: false,
    };
    let compiled = if let Some(optimizer) = optimizer {
        let backend = Backend::Clang(optimizer);
        compile_object_with(program, &image, options, limits, backend)
    } else {
        let mut cache = super::open_native_cache(cache);
        let backend = Backend::Cranelift(cache.as_mut());
        let compiled = compile_object_with(program, &image, options, limits, backend);
        super::save_native_cache(cache.as_ref());
        compiled
    };
    match compiled {
        Ok(code) => {
            if verbose {
                for line in code.report() {
                    eprintln!("{line}");
                }
            }
            let map = code.pc_map.as_deref().map(pc_map_json);
            let mut objects = vec![finish_object(code.object)];
            objects.extend(code.c_objects);
            Ok((objects, map))
        }
        Err(why) => Err(why),
    }
}

/// `program` as a native executable at `out`, as `build --native` makes
/// one, for `run --profile`; or why it can't be (the message, then its
/// notes): the program doesn't compile to native code, or linking failed.
pub fn native_executable(
    program: &stitchwort_rt::Program,
    limits: &stitchwort_rt::Limits,
    cache: Option<&Path>,
    out: &Path,
) -> Result<(), Vec<String>> {
    let (objects, _) = native_object(program, limits, false, Profiling::default(), cache, None)?;
    link(&objects, out).map_err(|message| message_lines(&message))
}

/// An error as printed (`error: …`, then `  note: …` lines) as a refusal's
/// message and notes.
pub fn message_lines(message: &str) -> Vec<String> {
    message
        .lines()
        .map(|line| {
            let line = line.trim();
            let line = line.strip_prefix("error: ").unwrap_or(line);
            line.strip_prefix("note: ").unwrap_or(line).to_string()
        })
        .filter(|line| !line.is_empty())
        .collect()
}

/// Prints a native refusal as an error.
fn report_refusal(why: &[String]) {
    let mut lines = why.iter();
    if let Some(message) = lines.next() {
        eprintln!("error: {message}");
    }
    for note in lines {
        eprintln!("  note: {note}");
    }
}

#[cfg(not(feature = "native"))]
fn native_object(
    _program: &stitchwort_rt::Program,
    _limits: &stitchwort_rt::Limits,
    _verbose: bool,
    _profiling: Profiling,
    _cache: Option<&Path>,
    _optimizer: Option<&Optimizer>,
) -> Result<NativeObjects, Vec<String>> {
    Err(vec![
        "this `stitchwort` was built without the `native` feature".into(),
    ])
}

/// The object file of an executable built without `--native`: the encoded
/// program, `sw_program`, and a manifest (`stitchwort_rt::native_aot`)
/// that names the runtime library's `sw_run_machine` to run it on the
/// machine, with no code. See [`finish_object`].
pub fn program_object(bytes: &[u8]) -> Vec<u8> {
    use object::write::Relocation;
    use object::{RelocationEncoding, RelocationFlags, RelocationKind};
    use stitchwort_rt::native_aot::{Manifest, RUN_MACHINE};
    let format = if cfg!(target_os = "macos") {
        BinaryFormat::MachO
    } else {
        BinaryFormat::Elf
    };
    let architecture = if cfg!(target_arch = "aarch64") {
        Architecture::Aarch64
    } else {
        Architecture::X86_64
    };
    let mut object = Object::new(format, architecture, Endianness::Little);
    let data = object.section_id(StandardSection::ReadOnlyData);
    let program = add_data(&mut object, data, "sw_program", bytes, 1).0;
    // The manifest holds addresses, which the loader fills in.
    let section = object.section_id(StandardSection::ReadOnlyDataWithRel);
    let manifest = Manifest::machine_bytes(bytes.len() as u64);
    let (_, at) = add_data(&mut object, section, "sw_native_manifest", &manifest, 8);
    let run = object.add_symbol(Symbol {
        name: RUN_MACHINE.as_bytes().to_vec(),
        value: 0,
        size: 0,
        kind: SymbolKind::Text,
        scope: SymbolScope::Linkage,
        weak: false,
        section: SymbolSection::Undefined,
        flags: SymbolFlags::None,
    });
    for (offset, symbol) in [(Manifest::RUN_AT, run), (Manifest::DATA_AT, program)] {
        object
            .add_relocation(
                section,
                Relocation {
                    offset: at + offset as u64,
                    symbol,
                    addend: 0,
                    flags: RelocationFlags::Generic {
                        kind: RelocationKind::Absolute,
                        encoding: RelocationEncoding::Generic,
                        size: 64,
                    },
                },
            )
            .expect("an address in data can be relocated");
    }
    finish_object(object)
}

/// Marks `object` (one with no native code, or the native code generator's,
/// with the code, the tables and the manifest) as this platform's linker
/// expects, and writes it.
pub fn finish_object(mut object: Object<'_>) -> Vec<u8> {
    if object.format() == BinaryFormat::MachO {
        // Without it, ld64 warns that the object has no platform and assumes
        // one. The version is the oldest macOS that runs on Apple silicon.
        let mut version = object::write::MachOBuildVersion::default();
        version.platform = object::macho::PLATFORM_MACOS;
        version.minos = object::macho::Version::new(11, 0, 0);
        version.sdk = object::macho::Version::new(11, 0, 0);
        object.set_macho_build_version(version);
    } else {
        // Without it, GNU ld assumes the object needs an executable stack.
        object.add_section(Vec::new(), b".note.GNU-stack".to_vec(), SectionKind::Note);
    }
    object
        .write()
        .expect("an object of data and compiled code can be written")
}

/// Defines the global data symbol `name` as `data`, in `section`: the
/// symbol, and where in the section it is.
fn add_data(
    object: &mut Object<'_>,
    section: object::write::SectionId,
    name: &str,
    data: &[u8],
    align: u64,
) -> (object::write::SymbolId, u64) {
    let symbol = object.add_symbol(Symbol {
        name: name.as_bytes().to_vec(),
        value: 0,
        size: 0,
        kind: SymbolKind::Data,
        scope: SymbolScope::Linkage,
        weak: false,
        section: SymbolSection::Undefined,
        flags: SymbolFlags::None,
    });
    let at = object.add_symbol_data(symbol, section, data, align);
    (symbol, at)
}

/// Links `objects` with the runtime library into the executable `out`, with
/// `$CC`, or `cc`. On failure, what to print.
fn link(objects: &[Vec<u8>], out: &Path) -> Result<(), String> {
    let library = find_library()?;
    let dir = TempDir::new()?;
    let mut object_paths = Vec::new();
    for (i, object) in objects.iter().enumerate() {
        let name = match i {
            0 => "program.o".to_string(),
            _ => format!("code{i}.o"),
        };
        let path = dir.path.join(name);
        std::fs::write(&path, object)
            .map_err(|e| format!("error: can't write {}: {e}\n", path.display()))?;
        object_paths.push(path);
    }
    let cc = std::env::var_os("CC")
        .filter(|cc| !cc.is_empty())
        .unwrap_or_else(|| "cc".into());
    let mut command = Command::new(&cc);
    command
        .args(LINK_FLAGS)
        .args(&object_paths)
        .arg(&library)
        .args(NATIVE_LIBS)
        .arg(DEAD_STRIP)
        .arg("-o")
        .arg(out);
    // Held until the linker's end is dealt with.
    #[cfg(unix)]
    let _writing = stitchwort_host::interrupt::writing(out);
    #[cfg(unix)]
    let ran = stitchwort_host::interrupt::output(&mut command);
    #[cfg(not(unix))]
    let ran = command.output();
    let output = match ran {
        Ok(output) => output,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            let install = if cfg!(target_os = "macos") {
                "install Xcode's command line tools (`xcode-select --install`)"
            } else {
                "install a C compiler: `gcc` or `clang` (on Debian or Ubuntu, the \
                 `build-essential` package)"
            };
            return Err(format!(
                "error: can't find a C compiler to link with: there's no `{}` on the PATH\n  \
                 note: `build` links the executable with the system's C compiler (`$CC`, or \
                 `cc`); {install}\n",
                cc.to_string_lossy()
            ));
        }
        Err(e) => {
            return Err(format!(
                "error: can't run `{}` to link: {e}\n",
                cc.to_string_lossy()
            ));
        }
    };
    // Whatever the linker said, as it said it: warnings too.
    let said = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    if !output.status.success() {
        return Err(format!(
            "error: linking failed: `{}` ended with {}\n{said}",
            cc.to_string_lossy(),
            output.status
        ));
    }
    eprint!("{said}");
    Ok(())
}

/// Where the runtime library is: the file `STITCHWORT_RUNTIME` names, or
/// `libstitchwort_standalone.a` beside this `stitchwort`, or in
/// `../lib/stitchwort/` from it (where the Nix package installs it), or one
/// of cargo's own copies in `deps/` beside it (the CLI depends on the
/// runtime crate, so every cargo build of the CLI makes a current one). A
/// copy of the binary moved out of `target/` also tries the same places in
/// its build tree's `target/release/` (`target/debug/` for a debug build,
/// `target/<triple>/release/` for a build for an explicit target, or under
/// `CARGO_TARGET_DIR`),
/// the tree it records for finding std, if that is still on disk.
///
/// Only a library built from the same runtime sources as this `stitchwort`
/// will do (`stitchwort_rt::BUILD_MARKER`): one left over from an older
/// build makes executables that can't read their own program.
fn find_library() -> Result<PathBuf, String> {
    if let Some(path) = std::env::var_os(LIBRARY_VARIABLE) {
        let path = PathBuf::from(path);
        return if !path.is_file() {
            Err(format!(
                "error: there's no runtime library at {}, which {LIBRARY_VARIABLE} names\n",
                path.display()
            ))
        } else if is_current(&path) {
            Ok(path)
        } else {
            Err(stale_message(&[path]))
        };
    }
    let exe = std::env::current_exe().and_then(|exe| exe.canonicalize());
    let Some(dir) = exe.as_deref().ok().and_then(Path::parent) else {
        return Err(format!(
            "error: can't find the runtime library ({LIBRARY}): this program's own location \
             isn't known\n  note: set {LIBRARY_VARIABLE} to its path\n"
        ));
    };
    // The folders to look in, in order: beside this binary, where the Nix
    // package puts it, then (for a copy of the binary moved away from its
    // build) the build tree's own `target/` folder, whose `deps/` holds
    // cargo's copies.
    let mut places = vec![
        dir.to_path_buf(),
        dir.join("..").join("lib").join("stitchwort"),
    ];
    let mut cargo_folders = vec![dir.to_path_buf()];
    if let Some(tree) = stitchwort_elab::build_tree() {
        for target in tree_folders(
            tree,
            env!("STITCHWORT_PROFILE_SUBDIR"),
            std::env::var_os("CARGO_TARGET_DIR").map(PathBuf::from),
        ) {
            if target != dir && !places.contains(&target) {
                places.push(target.clone());
                cargo_folders.push(target);
            }
        }
    }
    let mut candidates: Vec<PathBuf> = places.iter().map(|place| place.join(LIBRARY)).collect();
    for folder in &cargo_folders {
        candidates.extend(cargo_copies(&folder.join("deps")));
    }
    let existing: Vec<PathBuf> = candidates
        .iter()
        .filter(|path| path.is_file())
        .cloned()
        .collect();
    if let Some(found) = existing.iter().find(|path| is_current(path)) {
        return Ok(found.clone());
    }
    if !existing.is_empty() {
        return Err(stale_message(&existing));
    }
    let tried: Vec<String> = places
        .iter()
        .map(|place| place.join(LIBRARY).display().to_string())
        .chain(cargo_folders.iter().map(|folder| {
            folder
                .join("deps")
                .join("libstitchwort_standalone-*.a")
                .display()
                .to_string()
        }))
        .collect();
    Err(format!(
        "error: can't find the runtime library ({LIBRARY}): it isn't at {}\n  \
         note: build it with `task build` (it goes beside `target/release/stitchwort`), or set {LIBRARY_VARIABLE} to its path\n",
        tried.join(", ")
    ))
}

/// The folders of a build tree where cargo may have put this binary's
/// siblings: `profile_subdir` (this build's own place under the target
/// folder, which includes the triple of an explicit `--target`) under the
/// tree's `target/` and under `CARGO_TARGET_DIR` if that is set.
fn tree_folders(tree: &Path, profile_subdir: &str, target_dir: Option<PathBuf>) -> Vec<PathBuf> {
    let mut folders = vec![tree.join("target").join(profile_subdir)];
    if let Some(target_dir) = target_dir {
        folders.push(tree.join(target_dir).join(profile_subdir));
    }
    folders.dedup();
    folders
}

/// Cargo's copies of the runtime library in `deps`, named with a hash of
/// their build settings; the newest first.
fn cargo_copies(deps: &Path) -> Vec<PathBuf> {
    let mut built: Vec<(std::time::SystemTime, PathBuf)> = std::fs::read_dir(deps)
        .into_iter()
        .flatten()
        .filter_map(Result::ok)
        .filter(|entry| {
            let name = entry.file_name();
            let name = name.to_string_lossy();
            name.starts_with("libstitchwort_standalone-") && name.ends_with(".a")
        })
        .map(|entry| {
            let modified = entry
                .metadata()
                .and_then(|m| m.modified())
                .unwrap_or(std::time::UNIX_EPOCH);
            (modified, entry.path())
        })
        .collect();
    built.sort_by_key(|(modified, _)| std::cmp::Reverse(*modified));
    built.into_iter().map(|(_, path)| path).collect()
}

/// Whether the library at `path` was built from this `stitchwort`'s runtime
/// sources: it holds their build marker.
fn is_current(path: &Path) -> bool {
    let marker = stitchwort_rt::BUILD_MARKER.as_bytes();
    std::fs::read(path).is_ok_and(|bytes| bytes.windows(marker.len()).any(|w| w == marker))
}

fn stale_message(found: &[PathBuf]) -> String {
    let list: Vec<String> = found.iter().map(|p| p.display().to_string()).collect();
    format!(
        "error: the runtime library is from a different build than this `stitchwort`: {}\n  \
         note: rebuild it with `task build` (or `cargo build --release -p stitchwort-standalone`)\n",
        list.join(", ")
    )
}

/// A fresh temporary directory, removed when dropped.
pub struct TempDir {
    pub path: PathBuf,
    /// Has a signal remove it too.
    #[cfg(unix)]
    _guard: stitchwort_host::interrupt::Guard,
}

impl TempDir {
    pub fn new() -> Result<TempDir, String> {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.subsec_nanos());
        let path =
            std::env::temp_dir().join(format!("stitchwort-build-{}-{nanos}", std::process::id()));
        let failed = |e| format!("error: can't make {}: {e}\n", path.display());
        #[cfg(unix)]
        let _guard = stitchwort_host::interrupt::create_folder(&path).map_err(failed)?;
        #[cfg(not(unix))]
        std::fs::create_dir_all(&path).map_err(failed)?;
        Ok(TempDir {
            path,
            #[cfg(unix)]
            _guard,
        })
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A copy of the binary finds the library under `target/<triple>/<profile>`
    /// when cargo built for an explicit target, and under `CARGO_TARGET_DIR`.
    #[test]
    fn a_build_tree_is_searched_under_the_triple_and_the_target_dir() {
        let tree = Path::new("/tree");
        assert_eq!(
            tree_folders(tree, "x86_64-unknown-linux-musl/release", None),
            [PathBuf::from(
                "/tree/target/x86_64-unknown-linux-musl/release"
            )]
        );
        assert_eq!(
            tree_folders(tree, "release", Some(PathBuf::from("/elsewhere"))),
            [
                PathBuf::from("/tree/target/release"),
                PathBuf::from("/elsewhere/release")
            ]
        );
    }

    #[test]
    fn a_function_builds_to_its_namespaces_name() {
        assert_eq!(namespace_name("Rogue.main"), "rogue");
        assert_eq!(namespace_name("Aoc.Year2025.Day05.main"), "day05");
        assert_eq!(namespace_name("main"), "main");
    }

    /// `NATIVE_LIBS` has every library rustc says a static library of the
    /// standard library needs (the runtime library's other dependencies
    /// need none of their own); on musl, rustc lists only the C library and
    /// unwinder, which the runtime library holds. Skipped without `rustc`.
    #[test]
    fn the_native_libraries_are_the_ones_rustc_lists() {
        let dir = TempDir::new().expect("a temporary folder");
        std::fs::write(dir.path.join("empty.rs"), "").expect("write");
        let mut rustc = Command::new("rustc");
        if cfg!(target_env = "musl") {
            rustc.arg(format!(
                "--target={}-unknown-linux-musl",
                std::env::consts::ARCH
            ));
        }
        let printed = rustc
            .args(["--crate-type", "staticlib", "--print", "native-static-libs"])
            .arg("-o")
            .arg(dir.path.join("libempty.a"))
            .arg(dir.path.join("empty.rs"))
            .output();
        let Ok(printed) = printed else {
            eprintln!("skipped: no rustc");
            return;
        };
        let said = String::from_utf8_lossy(&printed.stderr);
        let listed = said
            .lines()
            .find_map(|line| line.split_once("native-static-libs: "))
            .map(|(_, libs)| libs)
            .unwrap_or_else(|| panic!("rustc printed no list: {said}"));
        if cfg!(target_env = "musl") {
            // The two the runtime library holds itself.
            assert_eq!(listed.trim(), "-lunwind -lc");
            return;
        }
        for lib in listed.split_whitespace() {
            if cfg!(target_os = "macos") && lib == "-liconv" {
                continue;
            }
            assert!(
                NATIVE_LIBS.contains(&lib),
                "{lib} is missing from {NATIVE_LIBS:?}"
            );
        }
    }

    #[test]
    fn the_object_defines_the_program_and_a_manifest_naming_the_machine() {
        use object::{Object as _, ObjectSymbol as _};
        let bytes = program_object(b"hello");
        let file = object::File::parse(&*bytes).expect("parses");
        let prefix = if cfg!(target_os = "macos") { "_" } else { "" };
        let symbol = |name: &str| {
            file.symbols()
                .find(|s| s.name() == Ok(&format!("{prefix}{name}")))
                .unwrap_or_else(|| panic!("no {name}"))
        };
        for name in ["sw_program", "sw_native_manifest"] {
            let symbol = symbol(name);
            assert!(symbol.is_definition() && symbol.is_global(), "{name}");
        }
        // The way to run it is the library's: the machine.
        assert!(symbol("sw_run_machine").is_undefined());
        assert!(
            file.symbols()
                .all(|s| s.name() != Ok(&format!("{prefix}sw_run_native")))
        );
    }
}
