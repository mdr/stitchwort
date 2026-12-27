//! `stitchwort dev hashes`: what the hash snapshots hold for a program or for
//! the library, printed, compared with the snapshot or recorded in it, with
//! no test binary (SW-8743). The lines are the test's own:
//! `stitchwort_driver::hash_snapshot`.

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use stitchwort_driver::driver::{Session, par_map_with_at_most};
use stitchwort_driver::hash_snapshot::{
    Example, Library, STACK, Snapshot, Worker, helpers_made_twice, library_lines,
};

/// What to do with the lines.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum With {
    Print,
    Compare,
    Write,
}

/// The target that is the library, not a path.
const PRELUDE: &str = "prelude";

/// Each thread loads the library files its programs use, so more threads than
/// this repeat more than they save.
const MOST_THREADS: usize = 2;

pub(super) fn hashes(targets: &[String], with: With, cache_dir: Option<PathBuf>) -> ExitCode {
    let cache = cache_dir.unwrap_or_else(|| PathBuf::from(".stitchwort/cache"));
    // Not `check`'s own folder: see `Library::Cache`.
    let library = Library::Cache(cache.join("hashes"));
    let (mut examples, mut good) = (Vec::new(), true);
    for target in targets.iter().filter(|t| *t != PRELUDE) {
        // Absolute, since its folders say which snapshot is its own.
        match std::fs::canonicalize(target) {
            Ok(path) => examples.push((target.as_str(), Example::at(&path))),
            Err(e) => {
                eprintln!("error: can't read `{target}`: {e}");
                good = false;
            }
        }
    }
    let headed = targets.len() > 1;
    if targets.iter().any(|t| t == PRELUDE) {
        let snapshot = checkout().map(|root| Snapshot::named(&root, PRELUDE));
        good &= done(PRELUDE, from_source(), snapshot, with, headed);
    }
    let jobs = super::jobs_asked(None).min(MOST_THREADS);
    let made = par_map_with_at_most(
        STACK,
        jobs,
        &examples,
        || Worker::new(library.clone(), true),
        |worker, (_, example)| {
            worker.lines(example).map_err(|errors| {
                let first = errors.first().map_or(String::new(), |e| {
                    format!(": [{}] {}", e.code, e.message.trim_end())
                });
                format!("it doesn't check{first} (`stitchwort check` says more)")
            })
        },
    );
    for ((target, example), lines) in examples.iter().zip(made) {
        let snapshot = example.snapshot.as_ref().and_then(|name| {
            let root = checkout_of(&example.path)?;
            Some(Snapshot::named(&root, name))
        });
        good &= done(target, lines, snapshot, with, headed);
    }
    if good {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// The library's lines. Its files are all checked from source, as for the
/// test.
fn from_source() -> Result<String, String> {
    let lines = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            Session::try_eager_library_for_stack(STACK)
                .map(|session| library_lines(&session))
                .map_err(|fault| format!("the library doesn't load:\n{fault}"))
        })
        .expect("can't start a thread")
        .join();
    lines.unwrap_or_else(|panic| std::panic::resume_unwind(panic))
}

/// The folder at or above `path` that holds the hash snapshots.
fn checkout_of(path: &Path) -> Option<PathBuf> {
    path.ancestors()
        .find(|root| root.join("crates/driver/tests/library/snapshots").is_dir())
        .map(Path::to_path_buf)
}

fn checkout() -> Option<PathBuf> {
    checkout_of(&std::env::current_dir().ok()?)
}

/// Prints, compares or records one target's lines; whether all is well.
fn done(
    target: &str,
    lines: Result<String, String>,
    snapshot: Option<Snapshot>,
    with: With,
    headed: bool,
) -> bool {
    let said = lines.and_then(|lines| {
        let twice = helpers_made_twice(&lines);
        if !twice.is_empty() {
            return Err(format!("declared twice: {}", twice.join(", ")));
        }
        if with == With::Print {
            let head = if headed {
                format!("== {target} ==\n")
            } else {
                String::new()
            };
            print!("{head}{lines}");
            return Ok(true);
        }
        let snapshot = snapshot.ok_or(
            "it has no hash snapshot: only `prelude` in a checkout, and the examples in its \
             examples/accept, examples/extract and examples/projects/accept, have one",
        )?;
        let file = snapshot.path.display();
        let failed = |e: std::io::Error| format!("{file}: {e}");
        if snapshot.holds(&lines).map_err(failed)? {
            println!("{target}: as recorded");
            return Ok(true);
        }
        if with == With::Write {
            snapshot.record(&lines).map_err(failed)?;
            println!("{target}: recorded {file}");
            return Ok(true);
        }
        match snapshot.lines().map_err(failed)? {
            Some(old) => println!("{target}: not as recorded\n{}", difference(&old, &lines)),
            None => println!("{target}: no snapshot {file}"),
        }
        Ok(false)
    });
    said.unwrap_or_else(|problem| {
        eprintln!("error: {target}: {problem}");
        false
    })
}

/// The lines only the snapshot has (`-`), then those only the compiler gives
/// (`+`).
fn difference(old: &str, new: &str) -> String {
    let only = |a: &str, b: &str, sign: char| -> Vec<String> {
        let b: std::collections::BTreeSet<&str> = b.lines().collect();
        (a.lines())
            .filter(|line| !line.is_empty() && !b.contains(line))
            .map(|line| format!("  {sign} {line}"))
            .collect()
    };
    let mut all = only(old, new, '-');
    all.extend(only(new, old, '+'));
    if all.is_empty() {
        return "  the same lines in another order".to_string();
    }
    all.join("\n")
}

#[cfg(test)]
mod tests {
    use super::difference;

    #[test]
    fn a_difference_names_the_lines_of_each_side() {
        assert_eq!(difference("a 1\nb 2\n", "a 1\nb 3\n"), "  - b 2\n  + b 3");
        assert_eq!(
            difference("a 1\nb 2\n", "b 2\na 1\n"),
            "  the same lines in another order"
        );
    }
}
