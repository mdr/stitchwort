//! The native code cache (SW-5130): Cranelift's machine code for each
//! function `n1` generates, kept on disk between runs, so that `stitchwort
//! run` of an unchanged program compiles nothing.
//!
//! **The key** is a hash of the function's Cranelift IR (its derived
//! `Hash`: the stencil, which Cranelift's own incremental cache keys by,
//! with the name, the base source location and the external names), of
//! the code generator's settings (the target and every flag), and of whether
//! and by which version [`crate::prologue`] rewrote the code. The IR is a
//! function of the program alone (the code holds no host address: stage S4
//! of docs/proposals/standalone-executables.md, and [`crate::n1::listing`]'s
//! test), and the finished code is a function of the IR and the settings,
//! so equal keys give equal code. The IR names the functions it calls and
//! the data it reads by number (`u0:5`); the code reaches them only through
//! relocations, which the cache keeps by those numbers, so code from the
//! cache calls whatever the new module declares under them, as freshly
//! compiled code would. Hashing the IR rather than printing it matters: the
//! text was most of a run that found everything in the cache (tools/fmt's
//! formatter: 2.7 s of 4.4).
//!
//! **What is kept** of each function is what the module is given when it
//! is defined from bytes: the code, its alignment and its relocations; and
//! for the frame bound (`frames::frame_bound_at`), the frame layout's
//! offset. A function with a relocation the cache can't write down (a
//! kind or a target this generator doesn't make) is compiled every time.
//!
//! **Who uses it:** `run`, `build --native` (object code, whose flags differ,
//! so its entries are its own) and `test --native` share the one file of a
//! cache directory.
//!
//! **What an edit costs** (SW-5142, measured on tools/fmt): an edit that
//! doesn't change the program `main` reaches compiles nothing; one that adds a
//! function in the middle recompiles nearly every function after it, since
//! the IR holds numbers of the program's entities (function ids of callees,
//! and as immediates the body, lambda, global and table numbers) that shift
//! by the insertion. Only 15 of 4103 functions differed once those numbers
//! were masked, so keying by name would keep most of them, but the code
//! carries the numbers as immediates, which a cache hit can't patch.
//!
//! **The file** is one per cache directory, `native-code` beside the check
//! cache, read whole at the start and written whole, through a temporary
//! file and a rename, when a run compiled something new. It starts with the
//! build ([`CodeCache::open`]'s `build`: the compiler's fingerprint, which
//! covers `Cargo.lock` and so Cranelift's version, with [`crate::FINGERPRINT`]
//! for this crate's source); a file of another build
//! is ignored and replaced. The entries a run used are written first, then
//! the others (with any another run wrote meanwhile) while the file stays
//! under [`CAP`], so a cache shared by several programs keeps them all up
//! to that size, and one that outgrows it keeps the latest run's.

use std::path::PathBuf;
use stitchwort_core::collections::{HashMap, HashSet};

use cranelift_codegen::Context;
use cranelift_codegen::binemit::Reloc;
use cranelift_codegen::control::ControlPlane;
use cranelift_module::{FuncId, Module, ModuleError, ModuleReloc, ModuleRelocTarget};

use crate::{frames, prologue};

/// The file's first bytes, with its format's version.
const MAGIC: &[u8; 8] = b"SWNCODE1";

/// The size past which entries this run didn't use are left out.
pub const CAP: usize = 256 * 1024 * 1024;

/// The relocation kinds the cache writes down, by their index here: the
/// ones Cranelift's JIT and object backends make on x86-64 and aarch64.
const RELOCS: &[Reloc] = &[
    Reloc::Abs4,
    Reloc::Abs8,
    Reloc::X86PCRel4,
    Reloc::X86CallPCRel4,
    Reloc::X86CallPLTRel4,
    Reloc::X86GOTPCRel4,
    Reloc::Arm64Call,
    Reloc::Aarch64AdrGotPage21,
    Reloc::Aarch64Ld64GotLo12Nc,
    Reloc::Aarch64AdrPrelPgHi21,
    Reloc::Aarch64AddAbsLo12Nc,
];

type Key = [u8; 32];

/// One function's compiled code.
#[derive(Clone)]
struct Entry {
    alignment: u64,
    /// The frame layout's `frame_to_fp_offset`, if the code has a layout.
    frame_offset: Option<u32>,
    code: Vec<u8>,
    relocs: Vec<ModuleReloc>,
}

/// The native code cache of one cache directory, for one run.
pub struct CodeCache {
    path: PathBuf,
    build: String,
    entries: HashMap<Key, Entry>,
    /// The keys this run looked up and found or added, in order.
    used: Vec<Key>,
    used_set: HashSet<Key>,
    /// Whether this run added an entry, so the file needs writing.
    added: bool,
    /// Functions defined from the cache, and compiled, this run.
    pub hits: usize,
    pub misses: usize,
}

impl CodeCache {
    /// The cache in the file `path`, for the build `build`: empty if the
    /// file is missing, unreadable, or another build's.
    pub fn open(path: PathBuf, build: &str) -> CodeCache {
        CodeCache::open_exactly(path, &format!("{build}-{}", crate::FINGERPRINT))
    }

    fn open_exactly(path: PathBuf, build: &str) -> CodeCache {
        let entries = std::fs::read(&path)
            .ok()
            .and_then(|bytes| decode(&bytes, build))
            .unwrap_or_default();
        CodeCache {
            path,
            build: build.to_string(),
            entries,
            used: Vec::new(),
            used_set: HashSet::default(),
            added: false,
            hits: 0,
            misses: 0,
        }
    }

    /// Writes the file if this run added anything. A failure leaves the
    /// cache as it was, which only costs a later run the compiling.
    pub fn save(&self) -> std::io::Result<()> {
        if !self.added {
            return Ok(());
        }
        if let Some(dir) = self.path.parent() {
            std::fs::create_dir_all(dir)?;
        }
        // Held from the read to the rename, so two runs saving at once
        // merge in turn instead of each replacing the other's entries. A
        // file system without locks falls back to the unlocked race, which
        // only costs a later compile.
        let _lock = std::fs::OpenOptions::new()
            .create(true)
            .truncate(false)
            .write(true)
            .open(self.path.with_extension("lock"))
            .and_then(|file| file.lock().map(|()| file))
            .ok();
        // What another run wrote since this one read the file stays,
        // unless it's this run's own.
        let mut entries = std::fs::read(&self.path)
            .ok()
            .and_then(|bytes| decode(&bytes, &self.build))
            .unwrap_or_default();
        entries.retain(|key, _| !self.entries.contains_key(key));
        let entries: HashMap<&Key, &Entry> = self.entries.iter().chain(entries.iter()).collect();
        let mut keys: Vec<&Key> = self.used.iter().collect();
        let mut size: usize = keys.iter().map(|k| entries[*k].size()).sum();
        // Others' entries, in a fixed order, while they fit.
        let mut others: Vec<&Key> = entries
            .keys()
            .copied()
            .filter(|k| !self.used_set.contains(*k))
            .collect();
        others.sort_unstable();
        for key in others {
            let more = entries[key].size();
            if size + more > CAP {
                break;
            }
            size += more;
            keys.push(key);
        }
        let bytes = encode(&self.build, keys.iter().map(|k| (*k, entries[*k])));
        let temporary = self.path.with_extension(format!(
            "{}-{}.tmp",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos())
        ));
        let written = std::fs::write(&temporary, bytes)
            .and_then(|()| std::fs::rename(&temporary, &self.path));
        if written.is_err() {
            let _ = std::fs::remove_file(&temporary);
        }
        written
    }

    fn found(&mut self, key: Key) -> Option<&Entry> {
        if self.entries.contains_key(&key) && self.used_set.insert(key) {
            self.used.push(key);
        }
        self.entries.get(&key)
    }

    fn insert(&mut self, key: Key, entry: Entry) {
        if self.used_set.insert(key) {
            self.used.push(key);
        }
        self.entries.insert(key, entry);
        self.added = true;
    }
}

impl Entry {
    /// About how many bytes it takes in the file.
    fn size(&self) -> usize {
        32 + 24 + self.code.len() + self.relocs.len() * 24
    }
}

/// Where [`define`] gets a function's machine code.
pub(crate) enum Route<'a> {
    /// From Cranelift, through the cache if there is one.
    Compile(Option<&'a mut CodeCache>),
    /// From a C compiler, later: the module (`c_backend::CModule`) only
    /// keeps the IR, and the frame bounds are 0 until it has run.
    Keep,
}

impl Route<'_> {
    pub(crate) fn again(&mut self) -> Route<'_> {
        match self {
            Route::Compile(cache) => Route::Compile(cache.as_deref_mut()),
            Route::Keep => Route::Keep,
        }
    }
}

/// Defines function `id` of `module` from `context`'s IR, as
/// `Module::define_function` does, but with its code from `route`'s cache where the
/// cache has it, and kept there where it hasn't; and gives its frame bound
/// (`frames::frame_bound`). On arm64 the code is first rewritten
/// ([`prologue`]), which `context`'s compiled code doesn't show. Code from
/// the cache leaves `context` without compiled code.
pub(crate) fn define(
    module: &mut dyn Module,
    id: FuncId,
    context: &mut Context,
    route: Route<'_>,
) -> Result<usize, Box<ModuleError>> {
    let Route::Compile(mut cache) = route else {
        module.define_function(id, context)?;
        return Ok(0);
    };
    let rewrites = prologue::applies(module.isa());
    if cache.is_none() && !rewrites {
        module.define_function(id, context)?;
        let compiled = context
            .compiled_code()
            .expect("a function just defined has compiled code");
        return Ok(frames::frame_bound(&context.func, compiled));
    }
    let key = cache.is_some().then(|| key(module, context, rewrites));
    if let (Some(cache), Some(key)) = (&mut cache, key) {
        if let Some(entry) = cache.found(key) {
            let entry = entry.clone();
            cache.hits += 1;
            module.define_function_bytes(id, entry.alignment, &entry.code, &entry.relocs)?;
            return Ok(frames::frame_bound_at(&context.func, entry.frame_offset));
        }
        cache.misses += 1;
    }
    context
        .compile(module.isa(), &mut ControlPlane::default())
        .map_err(|e| Box::new(ModuleError::Compilation(e.inner)))?;
    let compiled = context
        .compiled_code()
        .expect("a function just compiled has compiled code");
    let entry = Entry {
        alignment: compiled.buffer.alignment as u64,
        frame_offset: compiled
            .buffer
            .frame_layout()
            .map(|layout| layout.frame_to_fp_offset),
        code: if rewrites {
            prologue::finished(compiled).0
        } else {
            compiled.code_buffer().to_vec()
        },
        relocs: compiled
            .buffer
            .relocs()
            .iter()
            .map(|reloc| ModuleReloc::from_mach_reloc(reloc, &context.func, id))
            .collect(),
    };
    let bound = frames::frame_bound_at(&context.func, entry.frame_offset);
    module.define_function_bytes(id, entry.alignment, &entry.code, &entry.relocs)?;
    if let (Some(cache), Some(key)) = (cache, key)
        && entry.relocs.iter().all(writable)
    {
        cache.insert(key, entry);
    }
    Ok(bound)
}

/// The cache key of `context`'s function for `module`'s code generator, its
/// code rewritten by [`prologue`] or not.
fn key(module: &dyn Module, context: &Context, rewrites: bool) -> Key {
    use std::hash::Hash;
    let isa = module.isa();
    let mut bytes = Bytes(Vec::new());
    isa.name().hash(&mut bytes);
    isa.triple().to_string().hash(&mut bytes);
    isa.flags().to_string().hash(&mut bytes);
    for value in isa.isa_flags() {
        value.to_string().hash(&mut bytes);
    }
    rewrites.then_some(prologue::VERSION).hash(&mut bytes);
    let func = &context.func;
    func.name.hash(&mut bytes);
    func.stencil.hash(&mut bytes);
    func.params.base_srcloc().hash(&mut bytes);
    for name in func.params.user_named_funcs().values() {
        name.hash(&mut bytes);
    }
    *blake3::hash(&bytes.0).as_bytes()
}

/// A `Hasher` that only collects what the derived `Hash` of Cranelift's IR
/// writes, for one BLAKE3 hash of it all: feeding BLAKE3 each of those
/// small writes was most of a run's time when everything was in the cache.
struct Bytes(Vec<u8>);

impl std::hash::Hasher for Bytes {
    fn write(&mut self, bytes: &[u8]) {
        self.0.extend_from_slice(bytes);
    }

    fn finish(&self) -> u64 {
        let hash = blake3::hash(&self.0);
        u64::from_le_bytes(hash.as_bytes()[..8].try_into().expect("8 bytes"))
    }
}

fn writable(reloc: &ModuleReloc) -> bool {
    RELOCS.contains(&reloc.kind)
        && matches!(
            reloc.name,
            ModuleRelocTarget::User { .. } | ModuleRelocTarget::FunctionOffset(..)
        )
}

fn encode<'a>(build: &str, entries: impl Iterator<Item = (&'a Key, &'a Entry)>) -> Vec<u8> {
    let mut out = MAGIC.to_vec();
    out.extend((build.len() as u32).to_le_bytes());
    out.extend(build.as_bytes());
    for (key, entry) in entries {
        out.extend(key);
        out.extend(entry.alignment.to_le_bytes());
        out.extend(entry.frame_offset.map_or(u64::MAX, u64::from).to_le_bytes());
        out.extend((entry.code.len() as u32).to_le_bytes());
        out.extend(&entry.code);
        out.extend((entry.relocs.len() as u32).to_le_bytes());
        for reloc in &entry.relocs {
            let kind = RELOCS
                .iter()
                .position(|k| *k == reloc.kind)
                .expect("only writable relocations are kept");
            let (tag, a, b) = match reloc.name {
                ModuleRelocTarget::User { namespace, index } => (0u8, namespace, index),
                ModuleRelocTarget::FunctionOffset(func, offset) => (1u8, func.as_u32(), offset),
                _ => unreachable!("only writable relocations are kept"),
            };
            out.extend(reloc.offset.to_le_bytes());
            out.push(kind as u8);
            out.push(tag);
            out.extend(a.to_le_bytes());
            out.extend(b.to_le_bytes());
            out.extend(reloc.addend.to_le_bytes());
        }
    }
    out
}

/// The entries of a file `encode` wrote for `build`, or `None` if it's
/// another build's, another format's, or cut short.
fn decode(bytes: &[u8], build: &str) -> Option<HashMap<Key, Entry>> {
    let mut at: usize = 0;
    let mut take = |n: usize| -> Option<&[u8]> {
        let slice = bytes.get(at..at.checked_add(n)?)?;
        at += n;
        Some(slice)
    };
    if take(MAGIC.len())? != MAGIC {
        return None;
    }
    let length = u32::from_le_bytes(take(4)?.try_into().ok()?) as usize;
    if take(length)? != build.as_bytes() {
        return None;
    }
    let mut entries = HashMap::default();
    let u32_of = |s: &[u8]| u32::from_le_bytes(s.try_into().expect("4 bytes"));
    let u64_of = |s: &[u8]| u64::from_le_bytes(s.try_into().expect("8 bytes"));
    while let Some(key) = take(32) {
        let key: Key = key.try_into().ok()?;
        let alignment = u64_of(take(8)?);
        let frame_offset = match u64_of(take(8)?) {
            u64::MAX => None,
            offset => Some(u32::try_from(offset).ok()?),
        };
        let length = u32_of(take(4)?) as usize;
        let code = take(length)?.to_vec();
        let count = u32_of(take(4)?) as usize;
        let mut relocs = Vec::with_capacity(count.min(1 << 16));
        for _ in 0..count {
            let offset = u32_of(take(4)?);
            let kind = *RELOCS.get(take(1)?[0] as usize)?;
            let tag = take(1)?[0];
            let a = u32_of(take(4)?);
            let b = u32_of(take(4)?);
            let addend = i64::from_le_bytes(take(8)?.try_into().ok()?);
            let name = match tag {
                0 => ModuleRelocTarget::User {
                    namespace: a,
                    index: b,
                },
                1 => ModuleRelocTarget::FunctionOffset(FuncId::from_u32(a), b),
                _ => return None,
            };
            relocs.push(ModuleReloc {
                offset,
                kind,
                name,
                addend,
            });
        }
        entries.insert(
            key,
            Entry {
                alignment,
                frame_offset,
                code,
                relocs,
            },
        );
    }
    Some(entries)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entry() -> Entry {
        Entry {
            alignment: 16,
            frame_offset: Some(48),
            code: vec![1, 2, 3, 4],
            relocs: vec![
                ModuleReloc {
                    offset: 2,
                    kind: Reloc::Arm64Call,
                    name: ModuleRelocTarget::User {
                        namespace: 0,
                        index: 7,
                    },
                    addend: -4,
                },
                ModuleReloc {
                    offset: 0,
                    kind: Reloc::Abs8,
                    name: ModuleRelocTarget::FunctionOffset(FuncId::from_u32(3), 12),
                    addend: 0,
                },
            ],
        }
    }

    #[test]
    fn a_file_reads_back_as_written_for_its_build_only() {
        let key = [9u8; 32];
        let other = Entry {
            frame_offset: None,
            relocs: Vec::new(),
            ..entry()
        };
        let bytes = encode(
            "build-a",
            [(&key, &entry()), (&[1u8; 32], &other)].into_iter(),
        );
        let read = decode(&bytes, "build-a").expect("its own build reads it");
        assert_eq!(read.len(), 2);
        let again = encode(
            "build-a",
            [(&key, &read[&key]), (&[1u8; 32], &read[&[1u8; 32]])].into_iter(),
        );
        assert!(again == bytes, "the entries read back as written");
        assert!(decode(&bytes, "build-b").is_none(), "another build's");
        assert!(
            decode(&bytes[..bytes.len() - 1], "build-a").is_none(),
            "cut short"
        );
    }

    /// The driver's fingerprint doesn't cover this crate, whose source
    /// decides the code as well (SW-7471).
    #[test]
    fn code_another_version_of_this_crate_made_is_not_used() {
        let dir = std::env::temp_dir().join(format!("sw-code-source-{}", std::process::id()));
        let path = dir.join("native-code");
        let mut other = CodeCache::open_exactly(path.clone(), "build-a-another");
        other.insert([1; 32], entry());
        other.save().expect("saves");
        assert!(CodeCache::open(path.clone(), "build-a").entries.is_empty());
        let mut own = CodeCache::open(path.clone(), "build-a");
        own.insert([2; 32], entry());
        own.save().expect("saves");
        assert_eq!(CodeCache::open(path, "build-a").entries.len(), 1);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn concurrent_saves_to_one_file_keep_every_entry() {
        let dir = std::env::temp_dir().join(format!("sw-code-cache-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let path = dir.join("cache.bin");
        let threads = 8u8;
        let rounds = 20u8;
        for round in 0..rounds {
            let _ = std::fs::remove_dir_all(&dir);
            // Every run opens the (absent) file first, as concurrent
            // processes starting together would, then all save.
            let caches: Vec<CodeCache> = (0..threads)
                .map(|t| {
                    let mut cache = CodeCache::open(path.clone(), "build-a");
                    cache.insert([t; 32], entry());
                    cache
                })
                .collect();
            let barrier = std::sync::Barrier::new(usize::from(threads));
            std::thread::scope(|scope| {
                for cache in &caches {
                    let barrier = &barrier;
                    scope.spawn(move || {
                        barrier.wait();
                        cache.save().expect("saves");
                    });
                }
            });
            let read = CodeCache::open(path.clone(), "build-a");
            assert_eq!(read.entries.len(), usize::from(threads), "round {round}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}
