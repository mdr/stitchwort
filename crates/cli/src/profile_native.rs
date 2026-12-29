//! `run --profile` on native code: the program is built to a temporary
//! native executable, as `build --native` builds it, and run under samply
//! (<https://github.com/mstange/samply>), which samples its stacks every
//! millisecond. The saved profile is then summarised by definition, as the
//! machine's profile is: each definition's self time (samples whose
//! innermost Stitchwort frame is its) and total time (samples with it
//! anywhere on the stack, once however deep the recursion).
//!
//! A native executable names each compiled body after its definition
//! (`Std.List.get#67`, a lambda `Owner/lambda12#340`; see `body_symbols`
//! in `stitchwort_native::n1`), which is how a sampled address finds its
//! row. A sample in the runtime or a system library counts as self time of
//! the definition that called into it, as the machine counts the time of
//! its built-in operations; one with no definition on its stack (start-up,
//! exit) is the row `(runtime)`. A tail call replaces its caller's frame,
//! so total time follows the stack as it is, not the source's calls.
//!
//! Only samples of a thread on the CPU count: samply records a waiting
//! thread (such as one reading the terminal) as idle samples, left out.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::time::Instant;
use stitchwort_core::collections::{HashMap, HashSet};

use serde_json::Value;

/// How [`run`] went.
pub enum Outcome {
    /// The program ran under the sampler: its exit status.
    Ran(ExitCode),
    /// Nothing ran: why native profiling can't be done (the message, then
    /// its notes), for the caller to profile on the machine instead or, under
    /// `--native`, to stop.
    Cannot(Vec<String>),
}

/// Whether a signal stopped the run.
static INTERRUPTED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Since when [`say`] has been writing the piece it is writing.
static WRITING_SINCE: Mutex<Option<Instant>> = Mutex::new(None);

fn writing_since() -> MutexGuard<'static, Option<Instant>> {
    WRITING_SINCE.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Writes `text` to standard error, a piece at a time, so that a slow reader
/// is told from none: a signal gives up on one that takes no piece
/// (`on_signal_hand_over`).
fn say(text: &[u8]) {
    use std::io::Write;
    for piece in text.chunks(4096) {
        *writing_since() = Some(Instant::now());
        let written = std::io::stderr().write_all(piece);
        *writing_since() = None;
        if written.is_err() {
            return;
        }
    }
}

/// What samply prints on standard error that isn't the program's.
const SAMPLY_CHATTER: &[&str] = &["All tasks terminated.", "Stopping profile."];

/// Builds `program` natively into a temporary folder, runs it under samply
/// with this process's standard input and output and the program's
/// arguments, and prints the by-definition profile (`top` rows, 0 for all)
/// on standard error. `cache` is the native code cache, as for `build`.
pub fn run(
    program: &stitchwort_rt::Program,
    limits: &stitchwort_rt::Limits,
    cache: Option<&Path>,
    top: usize,
) -> Outcome {
    let Some(samply) = find_on_path("samply") else {
        return Outcome::Cannot(vec![
            "`samply` isn't on the PATH, and --profile samples native code with it".into(),
            "install it (https://github.com/mstange/samply): `cargo install --locked samply`, \
             or `nix shell nixpkgs#samply`"
                .into(),
            "`--machine --profile` profiles the program on the machine, without samply".into(),
        ]);
    };
    let dir = match crate::build::TempDir::new() {
        Ok(dir) => dir,
        Err(message) => return Outcome::Cannot(crate::build::message_lines(&message)),
    };
    let exe = dir.path.join("program");
    if let Err(why) = crate::build::native_executable(program, limits, cache, &exe) {
        return Outcome::Cannot(why);
    }
    let saved = dir.path.join("profile.json");
    let mut child = match Command::new(&samply)
        .args(["record", "--save-only", "--unstable-presymbolicate", "-o"])
        .arg(&saved)
        .arg("--")
        .arg(&exe)
        .args(stitchwort_rt::host::args())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(child) => child,
        Err(e) => {
            return Outcome::Cannot(vec![format!("can't run {}: {e}", samply.display())]);
        }
    };
    // A signal that would end this process (Ctrl-C, `timeout`'s SIGTERM) is
    // passed to samply as SIGINT: it stops the program, saves what it has,
    // and ends, and the profile so far is printed below. The signal thread
    // (`catch_signals`) waits meanwhile instead of ending the process.
    #[cfg(unix)]
    {
        let samply_pid = nix::unistd::Pid::from_raw(child.id() as i32);
        stitchwort_host::terminal::on_signal_hand_over(
            move || {
                INTERRUPTED.store(true, std::sync::atomic::Ordering::SeqCst);
                let _ = nix::sys::signal::kill(samply_pid, nix::sys::signal::Signal::SIGINT);
            },
            || *writing_since(),
        );
    }
    let forward = child.stderr.take().map(|from| {
        std::thread::spawn(move || {
            use std::io::BufRead;
            let lines = std::io::BufReader::new(from).split(b'\n');
            for mut line in lines.map_while(Result::ok) {
                if SAMPLY_CHATTER.iter().any(|c| line == c.as_bytes()) {
                    continue;
                }
                line.push(b'\n');
                say(&line);
            }
        })
    });
    let status = child.wait();
    if let Some(forward) = forward {
        let _ = forward.join();
    }
    let status = match status {
        Ok(status) => status,
        Err(e) => {
            eprintln!("error: waiting for samply: {e}");
            return Outcome::Ran(ExitCode::FAILURE);
        }
    };
    // samply that couldn't record (on Linux, `perf_event_paranoid` too
    // high, say) has said why and saved nothing, and the program hasn't run.
    if !saved.exists() && !INTERRUPTED.load(std::sync::atomic::Ordering::SeqCst) {
        return Outcome::Cannot(vec![format!(
            "samply recorded nothing (it ended with {status}; its message is above; on Linux, \
             if it names `perf_event_paranoid`, set /proc/sys/kernel/perf_event_paranoid to 1 or lower)"
        )]);
    }
    match summarise(&saved) {
        Ok(profile) => {
            say(profile.report(top).as_bytes());
            #[cfg(feature = "native")]
            {
                let image = stitchwort_rt::code::compile(program);
                let large = stitchwort_native::n1::large_bodies(program, &image, false);
                say(profile.large_body_note(&large).as_bytes());
            }
        }
        Err(e) => eprintln!("error: can't read samply's profile: {e}"),
    }
    Outcome::Ran(if INTERRUPTED.load(std::sync::atomic::Ordering::SeqCst) {
        // samply ends normally when interrupted: the status a shell
        // expects of a run Ctrl-C ended.
        ExitCode::from(130)
    } else {
        match status.code() {
            Some(code) => ExitCode::from(code.clamp(0, 255) as u8),
            None => ExitCode::FAILURE,
        }
    })
}

/// `name` in a folder of `PATH`, if it's there.
fn find_on_path(name: &str) -> Option<PathBuf> {
    let path = std::env::var_os("PATH")?;
    std::env::split_paths(&path)
        .map(|dir| dir.join(name))
        .find(|candidate| candidate.is_file())
}

/// A sampled run summarised by definition.
#[derive(Debug, Default, PartialEq)]
pub struct Profile {
    /// The interval between samples, in milliseconds.
    pub interval_ms: f64,
    /// Samples on the CPU (a sample's weight is how many it stands for).
    pub samples: u64,
    /// Per row: self and total samples.
    pub rows: HashMap<String, (u64, u64)>,
}

/// The row of samples with no definition on the stack.
pub const OUTSIDE: &str = "(runtime)";

impl Profile {
    /// The rows, most self time first (then most total, then by name).
    pub fn sorted(&self) -> Vec<(&str, u64, u64)> {
        let mut rows: Vec<_> = self
            .rows
            .iter()
            .map(|(name, &(own, total))| (name.as_str(), own, total))
            .collect();
        rows.sort_by(|a, b| b.1.cmp(&a.1).then(b.2.cmp(&a.2)).then(a.0.cmp(b.0)));
        rows
    }

    /// The table `run --profile` prints, in the machine profile's columns
    /// less its calls, which sampling can't count.
    pub fn report(&self, top: usize) -> String {
        let seconds = |n: u64| format!("{:.3}", n as f64 * self.interval_ms / 1000.0);
        let percent = |n: u64| {
            if self.samples == 0 {
                0.0
            } else {
                n as f64 * 100.0 / self.samples as f64
            }
        };
        let mut out = String::new();
        let _ = writeln!(
            out,
            "profile: {} s in the program, {} samples every {} ms (native code, sampled by samply)",
            seconds(self.samples),
            stitchwort_rt::profile::grouped(self.samples),
            self.interval_ms
        );
        let _ = writeln!(out, "  self %    self s   total %   total s  definition");
        let rows = self.sorted();
        let shown = if top == 0 { rows.len() } else { top };
        for (name, own, total) in rows.iter().take(shown) {
            let _ = writeln!(
                out,
                "{:>7.1}%  {:>8}  {:>7.1}%  {:>8}  {name}",
                percent(*own),
                seconds(*own),
                percent(*total),
                seconds(*total),
            );
        }
        if rows.len() > shown {
            let _ = writeln!(
                out,
                "  ({} more; --profile-top 0 shows them all)",
                rows.len() - shown
            );
        }
        out
    }
}

#[cfg(feature = "native")]
impl Profile {
    /// A note on the sampled bodies that keep their registers in a heap
    /// array (`large`, from `stitchwort_native::n1::large_bodies`): such a
    /// body allocates, clears, walks and frees the array on every call, and
    /// runs several times slower, which nothing else in the profile shows.
    /// Up to ten, those with the most self time first; empty if none was
    /// sampled. A definition's samples are its bodies' together, so a
    /// lambda's row is `Owner.λ`.
    pub fn large_body_note(&self, large: &[stitchwort_native::n1::LargeBody]) -> String {
        let mut hot: Vec<(u64, &stitchwort_native::n1::LargeBody, String)> = large
            .iter()
            .filter_map(|body| {
                let row = definition(&body.symbol)?;
                let own = self.rows.get(&row)?.0;
                (own > 0).then_some((own, body, row))
            })
            .collect();
        if hot.is_empty() {
            return String::new();
        }
        hot.sort_by(|a, b| b.0.cmp(&a.0).then(a.2.cmp(&b.2)));
        let mut out = String::new();
        let _ = writeln!(
            out,
            "note: {} sampled bod{} keep{} registers in a heap array (over 128 registers or 512 \
             instructions), which makes each call several times slower; split the body up, or \
             avoid a long literal:",
            hot.len(),
            if hot.len() == 1 { "y" } else { "ies" },
            if hot.len() == 1 { "s" } else { "" },
        );
        let _ = writeln!(out, "  self %  registers  instructions  definition");
        let percent = |n: u64| n as f64 * 100.0 / self.samples.max(1) as f64;
        for (own, body, row) in hot.iter().take(10) {
            let _ = writeln!(
                out,
                "{:>7.1}%  {:>9}  {:>12}  {row}",
                percent(*own),
                body.regs,
                body.instrs
            );
        }
        if hot.len() > 10 {
            let _ = writeln!(out, "  ({} more)", hot.len() - 10);
        }
        out
    }
}

/// The definition a native symbol belongs to, if it is a compiled body's
/// (`Name#N`, `Name/value#G`, `Owner/lambda12#N`, `Owner/dispatch3#N`): the
/// definition's name, with `.λ` for a lambda's or a handler's step, as the
/// machine profile names them. The optimiser's copies (`Name[2]`,
/// `go[cells]`) and an elaborated `match` (`Name.%match1`) count under
/// their source definition, as there.
pub fn definition(symbol: &str) -> Option<String> {
    let body = match symbol.rsplit_once('#') {
        Some((body, n)) if !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()) => body,
        _ => symbol.strip_suffix("/value")?,
    };
    let (owner, lambda) = match body.find(['/']) {
        Some(at) => {
            let rest = &body[at + 1..];
            let inner = rest.starts_with("lambda") || rest.starts_with("dispatch");
            (&body[..at], inner)
        }
        None => (body, false),
    };
    let owner = stitchwort_rt::profile::source_name(owner);
    // A body that is neither a global's nor a lambda's is the program's
    // entry, which the machine's profile also calls `(entry)`.
    let owner: &str = if owner == "body" { "(entry)" } else { &owner };
    Some(if lambda {
        format!("{owner}.λ")
    } else {
        owner.to_string()
    })
}

/// Reads samply's profile (`PATH`, saved with `--unstable-presymbolicate`,
/// so its symbols are in `PATH` less `.json` plus `.syms.json`) and counts
/// its on-CPU samples by definition, over every thread.
pub fn summarise(path: &Path) -> Result<Profile, String> {
    let read = |path: &Path| -> Result<Value, String> {
        let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        serde_json::from_str(&text).map_err(|e| format!("{}: {e}", path.display()))
    };
    let profile = read(path)?;
    let syms = read(&path.with_extension("syms.json"))?;

    // Per library: its symbols' (start, end, name), sorted by start.
    let strings = syms["string_table"].as_array().cloned().unwrap_or_default();
    let mut tables: HashMap<String, Vec<(u64, u64, String)>> = HashMap::default();
    for lib in syms["data"].as_array().into_iter().flatten() {
        let mut entries: Vec<(u64, u64, String)> = lib["symbol_table"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|e| {
                let start = e["rva"].as_u64()?;
                let size = e["size"].as_u64().unwrap_or(1).max(1);
                let name = strings.get(e["symbol"].as_u64()? as usize)?.as_str()?;
                Some((start, start + size, name.to_string()))
            })
            .collect();
        entries.sort();
        if let Some(name) = lib["debug_name"].as_str() {
            tables.insert(name.to_string(), entries);
        }
    }
    let libs: Vec<String> = profile["libs"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|lib| lib["debugName"].as_str().unwrap_or("").to_string())
        .collect();

    let mut out = Profile {
        interval_ms: profile["meta"]["interval"].as_f64().unwrap_or(1.0),
        ..Profile::default()
    };
    for thread in profile["threads"].as_array().into_iter().flatten() {
        let column = |table: &str, name: &str| -> Vec<Option<i64>> {
            thread[table][name]
                .as_array()
                .map(|a| a.iter().map(Value::as_i64).collect())
                .unwrap_or_default()
        };
        let (frame_func, frame_address) = (
            column("frameTable", "func"),
            column("frameTable", "address"),
        );
        let func_resource = column("funcTable", "resource");
        let resource_lib = column("resourceTable", "lib");
        let (stack_prefix, stack_frame) = (
            column("stackTable", "prefix"),
            column("stackTable", "frame"),
        );
        let at = |v: &[Option<i64>], i: i64| -> Option<i64> {
            usize::try_from(i)
                .ok()
                .and_then(|i| v.get(i).copied().flatten())
        };
        // Each frame's definition, if it is in a compiled body.
        let definitions: Vec<Option<String>> = (0..frame_func.len() as i64)
            .map(|f| {
                let func = at(&frame_func, f)?;
                let lib = at(&resource_lib, at(&func_resource, func)?)?;
                let table = tables.get(libs.get(usize::try_from(lib).ok()?)?)?;
                let address = u64::try_from(at(&frame_address, f)?).ok()?;
                let i = table.partition_point(|e| e.0 <= address).checked_sub(1)?;
                let (_, end, name) = &table[i];
                if address < *end {
                    definition(name)
                } else {
                    None
                }
            })
            .collect();
        let samples = &thread["samples"];
        let stacks = column("samples", "stack");
        let weights = samples["weight"].as_array();
        let cpu = samples["threadCPUDelta"].as_array();
        // Per stack: its definitions, innermost first, each once.
        let mut seen: HashMap<i64, Vec<String>> = HashMap::default();
        for (i, stack) in stacks.iter().enumerate() {
            let Some(stack) = *stack else { continue };
            // An idle sample: the thread was waiting.
            if cpu.and_then(|c| c.get(i)).and_then(Value::as_f64) == Some(0.0) {
                continue;
            }
            let weight = weights
                .and_then(|w| w.get(i))
                .and_then(Value::as_u64)
                .unwrap_or(1);
            let names = seen.entry(stack).or_insert_with(|| {
                let mut names: Vec<String> = Vec::new();
                let mut set = HashSet::default();
                let mut at_stack = Some(stack);
                while let Some(s) = at_stack {
                    if let Some(name) = at(&stack_frame, s)
                        .and_then(|f| definitions.get(usize::try_from(f).ok()?).cloned().flatten())
                        && set.insert(name.clone())
                    {
                        names.push(name);
                    }
                    at_stack = at(&stack_prefix, s);
                }
                names
            });
            out.samples += weight;
            let own = names.first().map_or(OUTSIDE, String::as_str);
            out.rows.entry(own.to_string()).or_default().0 += weight;
            if names.is_empty() {
                out.rows.entry(OUTSIDE.to_string()).or_default().1 += weight;
            }
            for name in names.iter() {
                out.rows.entry(name.clone()).or_default().1 += weight;
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(feature = "native")]
    #[test]
    fn large_bodies_are_noted_when_sampled() {
        use stitchwort_native::n1::LargeBody;
        let large = |symbol: &str, regs, instrs| LargeBody {
            symbol: symbol.into(),
            regs,
            instrs,
        };
        let mut profile = Profile {
            interval_ms: 1.0,
            samples: 100,
            ..Profile::default()
        };
        profile.rows.insert("Big.table".into(), (60, 60));
        profile.rows.insert("Small.go".into(), (40, 40));
        let note = profile.large_body_note(&[
            large("Big.table#3", 900, 2000),
            large("Idle.big#4", 300, 700),
        ]);
        assert!(note.starts_with("note: 1 sampled body keeps registers in a heap array"));
        assert!(
            note.contains("   60.0%        900          2000  Big.table\n"),
            "{note}"
        );
        assert!(!note.contains("Idle.big"), "{note}");
        assert_eq!(
            profile.large_body_note(&[large("Idle.big#4", 300, 700)]),
            ""
        );
    }

    #[test]
    fn native_symbols_name_their_definitions() {
        assert_eq!(
            definition("Std.List.get#67").as_deref(),
            Some("Std.List.get")
        );
        assert_eq!(definition("Busy.spin/value").as_deref(), Some("Busy.spin"));
        assert_eq!(
            definition("Busy.spin/value#12").as_deref(),
            Some("Busy.spin")
        );
        assert_eq!(
            definition("Day05.main/lambda12#340").as_deref(),
            Some("Day05.main.λ")
        );
        assert_eq!(
            definition("Day05.main/dispatch7#341").as_deref(),
            Some("Day05.main.λ")
        );
        assert_eq!(
            definition("Std.Map.insertWith[2]#12").as_deref(),
            Some("Std.Map.insertWith")
        );
        assert_eq!(
            definition("Std.List.filter[empty][0][cells]#40").as_deref(),
            Some("Std.List.filter")
        );
        assert_eq!(definition("body#9").as_deref(), Some("(entry)"));
        assert_eq!(definition("sw_alloc"), None);
        assert_eq!(definition("rt_loop"), None);
        assert_eq!(definition("_ZN4core3fmt5write17h0123456789abcdefE"), None);
    }
}
