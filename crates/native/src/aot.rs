//! Native code in an object file, for a standalone executable (stage S5 of
//! docs/proposals/standalone-executables.md): `stitchwort build --native`.
//!
//! The code is [`crate::n1`]'s, made by the same generator (`n1::emit`)
//! into a `cranelift-object` module instead of the JIT, as
//! position-independent code (§1.2: macOS can't relocate absolute addresses
//! in the code): every body `main` reaches, its entry included (stage NO4
//! of native-only.md). The
//! code holds no host address (stage S4): what it needs of the runtime's
//! memory it reaches through `Context::tables`, which the runtime builds
//! from the tables and literals in the object (stage NO6 of
//! native-only.md: `stitchwort_rt::linked`), and the helpers (`sw_cell_new` and
//! the rest, with the effect runtime's leaves) are left for the linker to
//! resolve against the runtime library.
//!
//! The object describes the code to the runtime in data
//! (`stitchwort_rt::native_aot`):
//! - `sw_functions`: for each global, its code as a function value's (its
//!   adapter, `value{g}`), or null: `Context::functions`;
//! - `sw_lambdas`: for each lambda, its body, or null: `Context::lambdas`;
//! - `sw_tables`: the tables and literals, which the caller encodes;
//! - `sw_native_manifest`, the one the runtime looks up: the library's
//!   `sw_run_native`, which runs it, a pointer to `sw_tables`, the cache count, the frames' bound, the stack sized for them (stage NO5
//!   of native-only.md) and flags, the counts of the two tables and pointers
//!   to them, and the trampolines into the entry, the apply stubs and the
//!   effect runtime's loop (exported as `sw_cross_enter` and the others).
//!
//! The pointers are data relocations, which the loader fills in.

use std::time::{Duration, Instant};

use cranelift_module::{DataDescription, DataId, Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule, object};
use stitchwort_rt::code::Image;
use stitchwort_rt::ir::Program;
use stitchwort_rt::native_aot::{FLAG_RESUMES, Manifest, RUN_NATIVE};

use crate::c_backend::CModule;
use crate::clang;
use crate::code_cache::{CodeCache, Route};
use crate::n1::{self, Audit, Emitted, Options};

/// A program's bodies, compiled into an object.
pub struct ObjectCode {
    /// The object: the code, the tables and the manifest. The caller marks
    /// it for the platform and writes it.
    pub object: object::write::Object<'static>,
    /// With [`Backend::Clang`], clang's object files, which hold the code
    /// instead; to be linked with `object`.
    pub c_objects: Vec<Vec<u8>>,
    /// And what clang did.
    clang: Option<String>,
    /// How many bodies were compiled (every one `main` reaches, its entry
    /// included), and in what time.
    pub bodies: usize,
    pub compile_time: Duration,
    /// A bound on the stack the widest body uses.
    pub max_frame: usize,
    /// The stack the executable reserves for native code
    /// (`n1::stack_for`).
    pub stack_size: usize,
    /// Under `Options::pc_map`, each body's map from machine code to
    /// bytecode, for a profiler.
    pub pc_map: Option<Vec<n1::BodyMap>>,
    /// Under a code cache, how many functions were compiled and how many
    /// came from it.
    pub functions: n1::Functions,
}

impl ObjectCode {
    /// What `build --native --verbose` says: what compiled, and the stack.
    pub fn report(&self) -> Vec<String> {
        let cache = if self.functions == n1::Functions::default() {
            String::new()
        } else {
            format!(
                "; {} functions compiled, {} from the cache",
                self.functions.compiled, self.functions.cached
            )
        };
        let mut lines = vec![format!(
            "native: compiled {} of the {} bodies `main` reaches (frames of at most {} bytes, a stack of {} MiB, in {:.1} ms{cache})",
            self.bodies,
            self.bodies,
            self.max_frame,
            self.stack_size / (1024 * 1024),
            self.compile_time.as_secs_f64() * 1000.0
        )];
        lines.extend(self.clang.clone());
        lines
    }
}

/// What makes the machine code.
pub enum Backend<'a> {
    /// Cranelift, with what the cache has of it.
    Cranelift(Option<&'a mut CodeCache>),
    /// clang, from the same IR (`c_backend`).
    Clang(&'a clang::Build),
}

/// Where the functions and data are defined: in the object, or, `as_c`, the
/// functions in C.
fn target(module: &mut CModule, as_c: bool) -> &mut dyn Module {
    if as_c { module } else { module.object() }
}

/// [`compile_object_with`] Cranelift.
pub fn compile_object(
    program: &Program,
    image: &Image,
    options: Options,
    limits: &stitchwort_rt::Limits,
    cache: Option<&mut CodeCache>,
) -> Result<ObjectCode, Vec<String>> {
    compile_object_with(program, image, options, limits, Backend::Cranelift(cache))
}

/// Compiles the bodies `program`'s entry reaches (`image` is its compiled
/// image) into an object for this machine, with a stack sized for the
/// frame limit that `limits` allows its widest frame
/// ([`Limits::for_native`]), or says why it can't (stage NO5 of
/// native-only.md: there's no machine to fall back to): the message, then
/// any notes. The object's tables and literals
/// (`stitchwort_rt::linked::encode`) carry that frame limit.
pub fn compile_object_with(
    program: &Program,
    image: &Image,
    options: Options,
    limits: &stitchwort_rt::Limits,
    backend: Backend<'_>,
) -> Result<ObjectCode, Vec<String>> {
    n1::preflight()?;
    let plan = n1::plan(program, image, &[])?;
    let start = Instant::now();
    let fail = |e: String| vec![format!("compiling to native code failed: {e}")];
    let isa = n1::host_isa(true).map_err(fail)?;
    let builder = ObjectBuilder::new(isa, "program", default_libcall_names())
        .map_err(|e| fail(e.to_string()))?;
    let (mut cache, clang) = match backend {
        Backend::Cranelift(cache) => (cache, None),
        Backend::Clang(_) if options.pc_map => {
            return Err(vec![
                "clang's code has no map from machine code to bytecode".into(),
            ]);
        }
        Backend::Clang(build) => (None, Some(build)),
    };
    let mut c_module = CModule::new(ObjectModule::new(builder));
    let module = target(&mut c_module, clang.is_some());
    let dump = stitchwort_core::env_flag::env_flag("STITCHWORT_NATIVE_DUMP");
    let mut audit = Audit::new(program, image, false);
    let Emitted {
        functions,
        adapters,
        lambda_of,
        trampolines,
        n_caches,
        max_frame,
        widest,
        once_bodies,
        pc_map,
    } = n1::emit(
        &mut *module,
        program,
        image,
        &plan,
        options,
        dump,
        &mut audit,
        true,
        if clang.is_some() {
            Route::Keep
        } else {
            Route::Compile(cache.as_deref_mut())
        },
    )?;

    let n_globals = program.globals.len();
    let n_lambdas = image.lambda_code.len();
    let mut table = |name: &str,
                     len: usize,
                     entries: &mut dyn Iterator<Item = (usize, cranelift_module::FuncId)>|
     -> Result<Option<DataId>, Vec<String>> {
        if len == 0 {
            return Ok(None);
        }
        let id = module
            .declare_data(name, Linkage::Local, false, false)
            .map_err(|e| fail(e.to_string()))?;
        let mut data = DataDescription::new();
        data.define(vec![0u8; len * 8].into_boxed_slice());
        data.set_align(8);
        for (i, function) in entries {
            let function = module.declare_func_in_data(function, &mut data);
            data.write_function_addr((i * 8) as u32, function);
        }
        module
            .define_data(id, &data)
            .map_err(|e| fail(e.to_string()))?;
        Ok(Some(id))
    };
    let functions_table = table(
        "sw_functions",
        n_globals,
        &mut adapters.iter().map(|(&g, &(id, _))| (g as usize, id)),
    )?;
    let lambdas_table = table(
        "sw_lambdas",
        n_lambdas,
        &mut lambda_of
            .iter()
            .map(|(code, &l)| (l as usize, functions[code])),
    )?;

    // The C, now that the data above has said which functions' addresses it
    // holds.
    let mut c_objects = Vec::new();
    let mut clang_said = None;
    let (max_frame, widest) = match clang {
        None => (max_frame, widest),
        Some(build) => {
            let parts = c_module.parts().map_err(|e| fail(format!("as C: {e}")))?;
            if dump {
                for (i, part) in parts.iter().enumerate() {
                    eprintln!("==== C, part {i}\n{}", part.text);
                }
            }
            let compiled = build.compile(&parts).map_err(fail)?;
            let frames = compiled.frames;
            let (body, widest_body) = frames.widest_body(&once_bodies);
            if dump {
                eprintln!("frames: {frames:?}");
            }
            clang_said = Some(format!(
                "clang: {}\nclang: parts compiled: {}, from the cache: {}; at most {} at once; {:.1} s",
                build.clang.describe(),
                compiled.compiled,
                compiled.cached,
                build.jobs,
                compiled.time.as_secs_f64()
            ));
            c_objects = compiled.objects;
            let widest = functions
                .iter()
                .find(|(_, id)| Some(**id) == widest_body)
                .map_or(widest, |(code, _)| *code);
            let max_frame = n1::level_frame(
                body,
                frames.adapter,
                frames.stub,
                frames.fold,
                plan.effects.then_some(frames.runtime),
            );
            (max_frame, widest)
        }
    };
    let module = target(&mut c_module, clang.is_some());

    let limits = limits.for_native(max_frame);
    let tables = stitchwort_rt::linked::encode(program, image, &limits);
    let stack_size = n1::stack_for(
        limits.frames as u64,
        max_frame,
        &n1::body_name(program, image, widest),
    )?;

    // The tables and literals (stage NO6 of native-only.md), in place of the
    // encoded program.
    let tables_id = module
        .declare_data("sw_tables", Linkage::Local, false, false)
        .map_err(|e| fail(e.to_string()))?;
    let mut tables_data = DataDescription::new();
    tables_data.define(tables.to_vec().into_boxed_slice());
    tables_data.set_align(8);
    module
        .define_data(tables_id, &tables_data)
        .map_err(|e| fail(e.to_string()))?;
    // The library's way of running this executable: its address is all the
    // manifest needs, so any signature does.
    let run_native = module
        .declare_function(RUN_NATIVE, Linkage::Import, &module.make_signature())
        .map_err(|e| fail(e.to_string()))?;

    let manifest_id = module
        .declare_data("sw_native_manifest", Linkage::Export, false, false)
        .map_err(|e| fail(e.to_string()))?;
    let mut manifest = DataDescription::new();
    manifest.define(
        Manifest::bytes(
            n_caches as u64,
            max_frame as u64,
            stack_size as u64,
            if plan.effects { FLAG_RESUMES } else { 0 },
            if functions_table.is_some() {
                n_globals as u64
            } else {
                0
            },
            if lambdas_table.is_some() {
                n_lambdas as u64
            } else {
                0
            },
            tables.len() as u64,
        )
        .into_boxed_slice(),
    );
    manifest.set_align(8);
    for (at, data) in [
        (Manifest::DATA_AT, Some(tables_id)),
        (Manifest::FUNCTIONS_AT, functions_table),
        (Manifest::LAMBDAS_AT, lambdas_table),
    ] {
        if let Some(data) = data {
            let value = module.declare_data_in_data(data, &mut manifest);
            manifest.write_data_addr(at as u32, value, 0);
        }
    }
    for (at, function) in [
        (Manifest::RUN_AT, Some(run_native)),
        (Manifest::ENTER_AT, Some(trampolines.enter)),
        (Manifest::APPLY1_AT, Some(trampolines.apply[0])),
        (Manifest::APPLY2_AT, Some(trampolines.apply[1])),
        (Manifest::STEP_AT, trampolines.step),
    ] {
        if let Some(function) = function {
            let function = module.declare_func_in_data(function, &mut manifest);
            manifest.write_function_addr(at as u32, function);
        }
    }
    module
        .define_data(manifest_id, &manifest)
        .map_err(|e| fail(e.to_string()))?;

    let product = c_module.into_object().finish();
    Ok(ObjectCode {
        object: product.object,
        c_objects,
        clang: clang_said,
        bodies: plan.bodies.len(),
        compile_time: start.elapsed(),
        max_frame,
        stack_size,
        pc_map,
        functions: cache.map_or_else(n1::Functions::default, |cache| n1::Functions {
            compiled: cache.misses,
            cached: cache.hits,
        }),
    })
}
