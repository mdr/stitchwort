//! Running clang on a program's C ([`crate::c_backend`]), for
//! `build --optimize`: finding it, checking that it can do what the C needs,
//! compiling the parts at once, and keeping what it made.
//!
//! **Which clang** is [`VARIABLE`]'s, or `clang` on the `PATH`. Not `$CC`,
//! which `build` links with and which may be gcc: the C needs `swiftcall`,
//! `musttail` and, on arm64, registers the compiler leaves alone.
//! [`Clang::find`] compiles a small file that uses each, so any clang that
//! can do it will do, whatever its version.
//!
//! **What is kept** ([`Build::cache`]) is one file for each part: the object
//! and clang's report of the frames. Its name is a hash of the part's C, of
//! clang's identity and of this crate's source. The identity is what clang
//! says it runs (`-v`: its version, its target and every option, whatever
//! wrapper, configuration file or environment they came from) with the
//! executable's path, size and time. The C includes no header, so nothing
//! else decides the object.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use crate::c_backend::{Frames, PINNED_REGISTER, Part};

/// The environment variable that names the clang to use (one program, no
/// options).
pub const VARIABLE: &str = "STITCHWORT_CLANG";

/// `-O2` gives the same speed (docs/reviews/SW-7460-clang-spike.md).
const FLAGS: &[&str] = &[
    "-O1",
    "-std=gnu11",
    "-fno-strict-aliasing",
    "-fwrapv",
    // Each float operation rounds once, as Cranelift's do; and a square root
    // is an instruction, not also a call that sets `errno`.
    "-ffp-contract=off",
    "-fno-math-errno",
    "-fstack-usage",
    "-fno-stack-protector",
    "-fno-unwind-tables",
    "-fno-asynchronous-unwind-tables",
];

/// The step counter's register; and the one clang would save it with
/// (`c_backend`, "The step counter").
const ARM64_FLAGS: &[&str] = &["-ffixed-x21", "-ffixed-x22"];

/// Profilers walk the frame pointers; clang keeps them on arm64 anyway.
const X86_FLAGS: &[&str] = &["-fno-omit-frame-pointer"];

/// The oldest macOS on Apple silicon, as `build` marks the other object.
const MACOS_FLAGS: &[&str] = &["-mmacosx-version-min=11.0"];

/// Apple's clang moves unlikely code into functions of its own, whose frames
/// would come on top of the ones it reports for ours. This stops it; other
/// clangs don't do it, and don't know the option.
const WHOLE_FLAGS: &[&str] = &["-Xclang", "-fno-split-cold-code"];

/// The size of the kept parts past which the longest unused are removed.
const CAP: u64 = 256 * 1024 * 1024;

const MAGIC: &[u8; 8] = b"SWCLANG1";

fn flags() -> Vec<&'static str> {
    let mut flags = FLAGS.to_vec();
    if PINNED_REGISTER {
        flags.extend(ARM64_FLAGS);
    }
    if cfg!(target_arch = "x86_64") {
        flags.extend(X86_FLAGS);
    }
    if cfg!(target_os = "macos") {
        flags.extend(MACOS_FLAGS);
    }
    flags
}

/// Whether programs built this way have been run on this kind of machine.
pub const TESTED_HERE: bool = cfg!(all(target_os = "macos", target_arch = "aarch64"));

/// A clang that can compile our C.
#[derive(Debug)]
pub struct Clang {
    program: PathBuf,
    version: String,
    /// Our options, for this clang.
    flags: Vec<&'static str>,
    identity: Vec<u8>,
}

impl Clang {
    /// The clang to use; or why there is none (the message, then its notes).
    pub fn find() -> Result<Clang, Vec<String>> {
        let named = std::env::var_os(VARIABLE).filter(|name| !name.is_empty());
        Clang::check(Path::new(named.as_deref().unwrap_or("clang".as_ref())))
    }

    /// `program`, if it can compile our C.
    pub fn check(program: &Path) -> Result<Clang, Vec<String>> {
        let shown = program.display();
        let Some(path) = on_the_path(program) else {
            let missing = if program.components().count() > 1 {
                format!("there's no program `{shown}`")
            } else {
                format!("there's no `{shown}` on the PATH")
            };
            return Err(vec![
                missing,
                INSTALL.to_string(),
                format!("{VARIABLE} names another clang to use"),
            ]);
        };
        let dir = Scratch::new().map_err(|e| vec![e])?;
        std::fs::write(dir.0.join("probe.c"), PROBE).map_err(|e| vec![dir.failed(&e)])?;
        let probe = |flags: &[&str]| {
            let mut clang = command(&path, flags, &dir.0);
            clang
                .args(["-Werror=ignored-attributes", "-v"])
                .args(["-S", "probe.c", "-o", "probe.s"]);
            let output = stitchwort_host::interrupt::output(&mut clang)
                .map_err(|e| vec![format!("can't run `{}`: {e}", path.display())])?;
            let assembly = std::fs::read_to_string(dir.0.join("probe.s"));
            Ok::<_, Vec<String>>((output, assembly.unwrap_or_default()))
        };
        let mut flags = flags();
        let (mut output, mut assembly) = probe(&flags)?;
        if output.status.success() && splits_functions(&assembly) {
            flags.extend(WHOLE_FLAGS);
            (output, assembly) = probe(&flags)?;
        }
        let said = String::from_utf8_lossy(&output.stderr);
        let unfit = |missing: &str, said: &[&str]| {
            let mut why = vec![format!(
                "`{}` can't compile this code: {missing}",
                path.display()
            )];
            why.extend(said.iter().map(|line| format!("it says: {line}")));
            why.push(INSTALL.to_string());
            why.push(format!("{VARIABLE} names another clang to use"));
            why
        };
        if !output.status.success() {
            let errors: Vec<&str> = said
                .lines()
                .filter(|line| line.contains("error:"))
                .take(3)
                .collect();
            let missing = PROBED
                .iter()
                .find(|feature| errors.iter().any(|line| line.contains(*feature)));
            return Err(match missing {
                Some(feature) => unfit(&format!("it has no {feature}"), &[]),
                None => unfit("it refused a test file", &errors),
            });
        }
        if splits_functions(&assembly) {
            return Err(unfit("it moves parts of a function out of it", &[]));
        }
        if PINNED_REGISTER && !leaves_registers_alone(&assembly) {
            return Err(unfit(
                &format!(
                    "it uses registers it was told not to ({})",
                    ARM64_FLAGS.join(" ")
                ),
                &[],
            ));
        }
        let usage = std::fs::read_to_string(dir.0.join("probe.su"));
        if !usage.is_ok_and(|usage| usage.contains("probe_busy")) {
            return Err(unfit("it doesn't report stack sizes (-fstack-usage)", &[]));
        }
        let version = said
            .lines()
            .find(|line| line.contains("version"))
            .unwrap_or("an unknown version")
            .trim()
            .to_string();
        let mut identity = dir.without(&said).into_bytes();
        let real = path.canonicalize().unwrap_or_else(|_| path.clone());
        identity.extend(real.as_os_str().as_encoded_bytes());
        if let Ok(data) = std::fs::metadata(&real) {
            identity.extend(data.len().to_le_bytes());
            identity.extend(since_1970(data.modified()).to_le_bytes());
        }
        Ok(Clang {
            program: path,
            version,
            flags,
            identity,
        })
    }

    /// Which clang, its version and its options, for `--verbose`.
    pub fn describe(&self) -> String {
        format!(
            "{} ({}), with {}",
            self.program.display(),
            self.version,
            self.flags.join(" ")
        )
    }
}

const INSTALL: &str = if cfg!(target_os = "macos") {
    "install it with Xcode's command line tools (`xcode-select --install`), or with Nix \
     (`nix shell nixpkgs#clang`)"
} else {
    "install your system's `clang` package (`apt install clang` on Debian or Ubuntu), or with Nix \
     (`nix shell nixpkgs#clang`)"
};

/// What [`PROBE`] says it lacks, in its `#error` lines.
const PROBED: &[&str] = &[
    "`swiftcall` calling convention",
    "`musttail` calls",
    "checked arithmetic built in",
];

/// Uses what the C of a program does. `probe_busy` wants every register, and
/// is last, so that the assembly from its label on is its own.
const PROBE: &str = r#"
#ifndef __has_attribute
#define __has_attribute(x) 0
#endif
#ifndef __has_builtin
#define __has_builtin(x) 0
#endif
#if !__has_attribute(swiftcall)
#error no `swiftcall` calling convention
#elif !__has_attribute(musttail)
#error no `musttail` calls
#elif !__has_builtin(__builtin_umulll_overflow)
#error no checked arithmetic built in
#else
typedef __UINT64_TYPE__ u64;
typedef struct { u64 a, b, c; } R3;
#define BODY __attribute__((swiftcall))
#if defined(__aarch64__)
register u64 counter __asm__("x21");
register u64 sp __asm__("sp");
#else
extern u64 counter;
register u64 sp __asm__("rsp");
#endif
BODY R3 probe_next(u64 a, u64 b, u64 c, u64 d);
BODY R3 probe_tail(u64 a, u64 b, u64 c, u64 d) {
  if (sp < a || __builtin_mul_overflow(b, c, &b)) __builtin_trap();
  counter = counter - 1;
  __attribute__((musttail)) return probe_next(d, c, b, a);
}
void probe_rare(u64) __attribute__((cold));
u64 probe_cold(u64 a) {
  if (__builtin_expect(a == 7, 0)) {
    probe_rare(a); probe_rare(a + 1); probe_rare(a * 3); probe_rare(a ^ 5);
    __builtin_trap();
  }
  return probe_next(a, a, a, a).a + 1;
}
BODY R3 probe_busy(u64 *p) {
  u64 a = p[0], b = p[1], c = p[2], d = p[3], e = p[4], f = p[5], g = p[6];
  u64 h = p[7], i = p[8], j = p[9], k = p[10], l = p[11], m = p[12], n = p[13];
  R3 r = probe_next(a, b, c, d);
  R3 s = probe_next(r.a ^ e, f ^ a, g ^ b, h ^ c);
  return (R3){r.b + s.a * a + b * c + d * e, s.b + f * g + h * i + j * k,
              r.c + s.c + l * m + n * a + (e ^ i ^ k ^ m)};
}
#endif
"#;

/// Whether `probe_busy` keeps off the step counter's register and the one
/// beside it.
fn leaves_registers_alone(assembly: &str) -> bool {
    let Some(at) = assembly.find("probe_busy:") else {
        return false;
    };
    !assembly[at..]
        .split(|c: char| !c.is_ascii_alphanumeric())
        .any(|word| matches!(word, "x21" | "w21" | "x22" | "w22"))
}

/// Whether the rare half of `probe_cold` became a function.
fn splits_functions(assembly: &str) -> bool {
    assembly.contains("probe_cold.cold")
}

/// The file a shell would run for `program`.
fn on_the_path(program: &Path) -> Option<PathBuf> {
    if program.components().count() > 1 {
        // The compiler runs in another folder.
        return std::path::absolute(program).ok().filter(|p| p.is_file());
    }
    std::env::split_paths(&std::env::var_os("PATH")?)
        .map(|folder| folder.join(program))
        .find(|path| executable(path))
        .and_then(|path| std::path::absolute(path).ok())
}

fn executable(path: &Path) -> bool {
    use std::os::unix::fs::PermissionsExt;
    std::fs::metadata(path).is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)
}

/// `program` with `flags`, run in `dir`.
fn command(program: &Path, flags: &[&str], dir: &Path) -> Command {
    let mut command = Command::new(program);
    command
        .current_dir(dir)
        .args(flags)
        // What Nix's wrapper would add: hardening, which among other things
        // clears registers at every return, and a development shell's own
        // options.
        .env("NIX_HARDENING_ENABLE", "")
        .env_remove("NIX_CFLAGS_COMPILE");
    command
}

fn since_1970(time: std::io::Result<SystemTime>) -> u128 {
    time.ok()
        .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
        .map_or(0, |d| d.as_nanos())
}

/// A temporary folder, removed when dropped.
struct Scratch(
    PathBuf,
    #[allow(dead_code)] stitchwort_host::interrupt::Guard,
);

impl Scratch {
    fn new() -> Result<Scratch, String> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "stitchwort-clang-{}-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed),
            since_1970(Ok(SystemTime::now()))
        ));
        let guard = stitchwort_host::interrupt::create_folder(&dir)
            .map_err(|e| format!("can't make {}: {e}", dir.display()))?;
        Ok(Scratch(dir, guard))
    }

    fn failed(&self, e: &std::io::Error) -> String {
        format!("{}: {e}", self.0.display())
    }

    /// `text` without this folder's own name, which is new each time.
    fn without(&self, text: &str) -> String {
        let real = self.0.canonicalize().unwrap_or_else(|_| self.0.clone());
        text.replace(&*real.to_string_lossy(), "")
            .replace(&*self.0.to_string_lossy(), "")
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// How to compile a program's parts.
#[derive(Debug)]
pub struct Build {
    pub clang: Clang,
    /// The folder that keeps compiled parts, if any.
    pub cache: Option<PathBuf>,
    /// How many clangs may run at once.
    pub jobs: usize,
}

/// A program's parts, compiled.
pub(crate) struct Compiled {
    pub objects: Vec<Vec<u8>>,
    pub frames: Frames,
    /// How many parts clang compiled, and how many were kept from before.
    pub compiled: usize,
    pub cached: usize,
    pub time: Duration,
}

/// One part's object file and clang's report of its frames.
struct Made {
    object: Vec<u8>,
    usage: String,
}

impl Build {
    pub(crate) fn compile(&self, parts: &[Part]) -> Result<Compiled, String> {
        let start = Instant::now();
        let kept = |part: &Part| Some(self.cache.as_ref()?.join(self.key(part)));
        let mut made: Vec<Option<Made>> = parts
            .iter()
            .map(|part| kept(part).and_then(|path| read(&path)))
            .collect();
        // The longest first, so that none is left to the end alone.
        let mut wanted: Vec<usize> = (0..parts.len()).filter(|&i| made[i].is_none()).collect();
        wanted.sort_by_key(|&i| std::cmp::Reverse(parts[i].text.len()));
        if !wanted.is_empty() {
            let dir = Scratch::new()?;
            let next = AtomicUsize::new(0);
            let failed = AtomicBool::new(false);
            let results = Mutex::new(Vec::new());
            std::thread::scope(|scope| {
                for _ in 0..self.jobs.clamp(1, wanted.len()) {
                    scope.spawn(|| {
                        while !failed.load(Ordering::Relaxed)
                            && let Some(&i) = wanted.get(next.fetch_add(1, Ordering::Relaxed))
                        {
                            let result = self.one(&dir, i, &parts[i]);
                            // At once, so that it's kept whatever becomes of
                            // the others. One that can't be is only compiled
                            // again.
                            if let (Ok(made), Some(path)) = (&result, kept(&parts[i])) {
                                let _ = write(&path, made);
                            }
                            failed.fetch_or(result.is_err(), Ordering::Relaxed);
                            results.lock().expect("no panic").push((i, result));
                        }
                    });
                }
            });
            for (i, result) in results.into_inner().expect("no panic") {
                made[i] = Some(result?);
            }
            if let Some(cache) = &self.cache {
                prune(cache, CAP);
            }
        }
        let mut frames = Frames::default();
        let mut objects = Vec::with_capacity(parts.len());
        for (part, made) in parts.iter().zip(made) {
            let made = made.ok_or("a part wasn't compiled")?;
            frames.add(part, &made.usage)?;
            objects.push(made.object);
        }
        Ok(Compiled {
            objects,
            frames,
            compiled: wanted.len(),
            cached: parts.len() - wanted.len(),
            time: start.elapsed(),
        })
    }

    fn one(&self, dir: &Scratch, i: usize, part: &Part) -> Result<Made, String> {
        let [source, object, usage] = ["c", "o", "su"].map(|end| format!("code{i}.{end}"));
        let failed = |e: std::io::Error| dir.failed(&e);
        std::fs::write(dir.0.join(&source), &part.text).map_err(failed)?;
        let mut clang = command(&self.clang.program, &self.clang.flags, &dir.0);
        clang.args(["-w", "-c", &source, "-o", &object]);
        let output = stitchwort_host::interrupt::output(&mut clang)
            .map_err(|e| format!("can't run `{}`: {e}", self.clang.program.display()))?;
        if !output.status.success() {
            let said = String::from_utf8_lossy(&output.stderr);
            let said: Vec<&str> = said.lines().take(20).collect();
            return Err(format!(
                "`{}` ended with {}: {}",
                self.clang.program.display(),
                output.status,
                said.join("\n")
            ));
        }
        let made = Made {
            object: std::fs::read(dir.0.join(object)).map_err(failed)?,
            usage: std::fs::read_to_string(dir.0.join(usage)).map_err(failed)?,
        };
        // Before it is kept.
        Frames::default().add(part, &made.usage)?;
        Ok(made)
    }

    /// The name of the file that keeps `part`.
    fn key(&self, part: &Part) -> String {
        let mut hasher = blake3::Hasher::new();
        for field in [
            crate::FINGERPRINT.as_bytes(),
            &self.clang.identity,
            part.text.as_bytes(),
        ] {
            hasher.update(&(field.len() as u64).to_le_bytes());
            hasher.update(field);
        }
        hasher.finalize().to_hex().to_string()
    }
}

// ------------------------------------------------------- the kept parts

/// The part kept at `path`, if it is there and whole; it counts as used now.
fn read(path: &Path) -> Option<Made> {
    let bytes = std::fs::read(path).ok()?;
    let (hash, rest) = bytes.strip_prefix(MAGIC)?.split_at_checked(32)?;
    if hash != blake3::hash(rest).as_bytes() {
        return None;
    }
    let (length, rest) = rest.split_at_checked(8)?;
    let length = usize::try_from(u64::from_le_bytes(length.try_into().ok()?)).ok()?;
    let (usage, object) = rest.split_at_checked(length)?;
    if let Ok(file) = std::fs::File::options().append(true).open(path) {
        let _ = file.set_modified(SystemTime::now());
    }
    Some(Made {
        object: object.to_vec(),
        usage: String::from_utf8(usage.to_vec()).ok()?,
    })
}

fn write(path: &Path, made: &Made) -> std::io::Result<()> {
    if let Some(dir) = path.parent() {
        std::fs::create_dir_all(dir)?;
    }
    let mut rest = (made.usage.len() as u64).to_le_bytes().to_vec();
    rest.extend(made.usage.as_bytes());
    rest.extend(&made.object);
    let mut bytes = MAGIC.to_vec();
    bytes.extend(blake3::hash(&rest).as_bytes());
    bytes.extend(rest);
    // Through a rename, so another build never reads half of it.
    let temporary = path.with_extension(format!("{}.tmp", std::process::id()));
    let written =
        std::fs::write(&temporary, bytes).and_then(|()| std::fs::rename(&temporary, path));
    if written.is_err() {
        let _ = std::fs::remove_file(&temporary);
    }
    written
}

/// Removes the files of `dir` that were used longest ago, until the rest take
/// at most `cap` bytes.
fn prune(dir: &Path, cap: u64) {
    let mut files: Vec<(u128, u64, PathBuf)> = std::fs::read_dir(dir)
        .into_iter()
        .flatten()
        .filter_map(|entry| {
            let entry = entry.ok()?;
            let data = entry.metadata().ok().filter(std::fs::Metadata::is_file)?;
            Some((since_1970(data.modified()), data.len(), entry.path()))
        })
        .collect();
    files.sort_by_key(|(used, ..)| std::cmp::Reverse(*used));
    let mut total = 0;
    for (_, size, path) in files {
        total += size;
        if total > cap {
            let _ = std::fs::remove_file(path);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn made(object: &[u8]) -> Made {
        Made {
            object: object.to_vec(),
            usage: "code0.c:3:_main\t16\tstatic\n".to_string(),
        }
    }

    #[test]
    fn a_kept_part_reads_back_only_if_whole() {
        let dir = Scratch::new().expect("a folder");
        let path = dir.0.join("cache").join("part");
        write(&path, &made(b"object")).expect("written");
        let back = read(&path).expect("read");
        assert_eq!(
            (back.object, back.usage),
            (b"object".to_vec(), made(b"").usage)
        );
        let mut bytes = std::fs::read(&path).expect("bytes");
        *bytes.last_mut().expect("some") ^= 1;
        std::fs::write(&path, &bytes).expect("written");
        assert!(read(&path).is_none(), "changed");
        std::fs::write(&path, &bytes[..20]).expect("written");
        assert!(read(&path).is_none(), "cut short");
    }

    #[test]
    fn a_part_is_kept_though_another_fails() {
        let Ok(clang) = Clang::find() else {
            eprintln!("skipped: no clang to use");
            return;
        };
        let dir = Scratch::new().expect("a folder");
        let cache = dir.0.join("cache");
        let build = Build {
            clang,
            cache: Some(cache.clone()),
            jobs: 1,
        };
        // The longer is compiled first.
        let part = |text: &str| Part {
            text: text.to_string(),
            lines: [(1, (0, cranelift_module::FuncId::from_u32(0)))].into(),
        };
        let good = part("int longer_than_the_other(int a) { return a; }\n");
        let said = build.compile(&[part("int f( {\n"), good]).err();
        assert!(said.is_some_and(|said| said.contains("error")));
        assert_eq!(std::fs::read_dir(&cache).expect("made").count(), 1);
    }

    #[test]
    fn the_parts_used_longest_ago_go_first() {
        let dir = Scratch::new().expect("a folder");
        for (name, age) in [("old", 30), ("new", 10), ("middle", 20)] {
            let path = dir.0.join(name);
            std::fs::write(&path, [0; 100]).expect("written");
            let file = std::fs::File::options().append(true).open(&path);
            let then = SystemTime::now() - Duration::from_secs(age);
            file.and_then(|f| f.set_modified(then)).expect("dated");
        }
        prune(&dir.0, 250);
        let left = ["old", "middle", "new"].map(|name| dir.0.join(name).exists());
        assert_eq!(left, [false, true, true]);
    }

    #[test]
    fn a_saved_register_is_seen_in_the_assembly() {
        let clean = "_probe_tail:\n sub x21, x21, #1\n_probe_busy:\n stp x20, x19, [sp]\n";
        assert!(leaves_registers_alone(clean));
        let saves = format!("{clean} stp x22, x21, [sp, #16]\n");
        assert!(!leaves_registers_alone(&saves));
        assert!(!leaves_registers_alone(""), "nothing to look at");
    }

    #[test]
    fn a_missing_clang_says_how_to_get_one() {
        let why = Clang::check(Path::new("no-such-clang")).expect_err("isn't there");
        assert_eq!(why[0], "there's no `no-such-clang` on the PATH");
        assert!(why[1].contains("nix shell nixpkgs#clang"), "{why:?}");
        assert!(why[2].contains(VARIABLE), "{why:?}");
        let why = Clang::check(Path::new("/nowhere/clang")).expect_err("isn't there");
        assert_eq!(why[0], "there's no program `/nowhere/clang`");
    }
}
