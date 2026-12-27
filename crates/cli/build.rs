//! Embeds the diagnostic-code entries, one file per code in `docs/codes/`
//! (`CODE.md`), so that adding an entry is adding a file (docs/codes/README.md).

use std::fmt::Write as _;
use std::path::Path;

fn main() {
    emit_profile_subdir();
    emit_git_commit();
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/codes");
    println!("cargo:rerun-if-changed={}", dir.display());
    let mut names: Vec<String> = std::fs::read_dir(&dir)
        .expect("docs/codes")
        .filter_map(|e| {
            let name = e.ok()?.file_name().into_string().ok()?;
            name.strip_suffix(".md")
                .filter(|code| code.contains('-'))
                .map(str::to_string)
        })
        .collect();
    names.sort();
    let mut out = String::from("pub const ENTRIES: &[(&str, &str)] = &[\n");
    for code in names {
        let path = dir.join(format!("{code}.md"));
        let path = path.canonicalize().expect("an entry");
        writeln!(
            out,
            "    ({code:?}, include_str!({:?})),",
            path.display().to_string()
        )
        .unwrap();
    }
    out.push_str("];\n");
    let target = Path::new(&std::env::var("OUT_DIR").unwrap()).join("code_entries.rs");
    std::fs::write(target, out).unwrap();
}

/// Where this build's own artifacts go under cargo's target folder
/// (`release`, or `x86_64-unknown-linux-musl/release` when cargo builds for
/// an explicit target), as `STITCHWORT_PROFILE_SUBDIR`: `build` looks there
/// for the runtime library when the binary has been copied away.
fn emit_profile_subdir() {
    let out = std::env::var("OUT_DIR").expect("OUT_DIR");
    // OUT_DIR is `<target>/[<triple>/]<profile>/build/<package>-<hash>/out`.
    let profile_dir = Path::new(&out)
        .ancestors()
        .nth(3)
        .expect("a profile folder");
    let triple = std::env::var("TARGET").unwrap_or_default();
    let profile = profile_dir.file_name().expect("a profile name");
    let in_triple = profile_dir
        .parent()
        .and_then(Path::file_name)
        .is_some_and(|name| name == triple.as_str());
    let sub = if in_triple {
        Path::new(&triple).join(profile)
    } else {
        Path::new(profile).to_path_buf()
    };
    println!(
        "cargo:rustc-env=STITCHWORT_PROFILE_SUBDIR={}",
        sub.display()
    );
}

/// Which sources this build is of, for `--version` and `stitchwort version`:
/// `STITCHWORT_GIT_COMMIT`, the variable of that name when the build sets it
/// (`dev/build-base` and the flake's `stitchwort-bin` do), else the last
/// commit that touched what the CLI is compiled from, with `-dirty` if the
/// checkout had changes to it; and for such a build `STITCHWORT_BUILT`, the
/// time, since the commit alone doesn't tell two of them apart. `unknown`
/// without git.
///
/// The script asks to be run again when one of those sources changes, which
/// recompiles this crate anyway, and never for a commit: watching HEAD would
/// recompile it on every commit in every checkout. Naming the last commit of
/// the sources, not HEAD, keeps the variables, and so kache's key for this
/// crate, the same in every checkout with the same sources.
fn emit_git_commit() {
    println!("cargo:rerun-if-env-changed=STITCHWORT_GIT_COMMIT");
    let given = std::env::var("STITCHWORT_GIT_COMMIT")
        .ok()
        .map(|c| c.trim().to_string())
        .filter(|c| !c.is_empty());
    let (commit, built) = match given {
        Some(commit) => (commit, String::new()),
        None => commit_of_sources().unwrap_or(("unknown".to_string(), String::new())),
    };
    println!("cargo:rustc-env=STITCHWORT_GIT_COMMIT={commit}");
    println!("cargo:rustc-env=STITCHWORT_BUILT={built}");
}

/// The commit and the time [`emit_git_commit`] gives a build that isn't told
/// its commit, having asked cargo to watch the sources.
fn commit_of_sources() -> Option<(String, String)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut paths = vec!["Cargo.lock".to_string(), "docs/codes".to_string()];
    println!(
        "cargo:rerun-if-changed={}",
        root.join("Cargo.lock").display()
    );
    for name in linked_crates(&root) {
        let folder = format!("crates/{name}");
        for file in ["Cargo.toml", "build.rs"] {
            let file = format!("{folder}/{file}");
            if root.join(&file).is_file() {
                println!("cargo:rerun-if-changed={}", root.join(&file).display());
                paths.push(file);
            }
        }
        watch_files(&root.join(&folder).join("src"));
        paths.push(format!("{folder}/src"));
    }
    // The library is read when the compiler runs, not built into it.
    paths.push(":(exclude,glob)crates/**/*.sw".to_string());
    let git = |command: &[&str]| {
        let run = std::process::Command::new("git")
            .arg("--no-optional-locks")
            .args(command)
            .arg("--")
            .args(&paths)
            .current_dir(&root)
            .output()
            .ok()?;
        let text = String::from_utf8(run.stdout).ok()?;
        run.status.success().then(|| text.trim().to_string())
    };
    let commit = git(&["log", "-1", "--abbrev=10", "--format=%h"]).filter(|c| !c.is_empty())?;
    if git(&["status", "--porcelain"])?.is_empty() {
        return Some((commit, String::new()));
    }
    let time = std::process::Command::new("date")
        .args(["-u", "+%Y-%m-%d %H:%M UTC"])
        .output()
        .ok()
        .and_then(|run| String::from_utf8(run.stdout).ok())
        .unwrap_or_default();
    Some((format!("{commit}-dirty"), time.trim().to_string()))
}

/// The folders under `crates/` of the crates this one links, itself included:
/// every `stitchwort-…` named under a `dependencies` heading of a manifest,
/// but not under `dev-dependencies`.
fn linked_crates(root: &Path) -> std::collections::BTreeSet<String> {
    let mut found = std::collections::BTreeSet::new();
    let mut waiting = vec!["cli".to_string()];
    while let Some(name) = waiting.pop() {
        let manifest = root.join("crates").join(&name).join("Cargo.toml");
        let Ok(text) = std::fs::read_to_string(manifest) else {
            continue;
        };
        if !found.insert(name) {
            continue;
        }
        let mut dependencies = false;
        for line in text.lines() {
            if line.starts_with('[') {
                dependencies = line.ends_with("dependencies]") && !line.contains("dev-dep");
            } else if let Some(rest) = line.strip_prefix("stitchwort-")
                && dependencies
            {
                let end = rest.find(['.', ' ', '=']).unwrap_or(rest.len());
                waiting.push(rest[..end].to_string());
            }
        }
    }
    found
}

/// Asks cargo to watch each file under `dir` but the library's: one by one,
/// since a watched folder counts everything in it. A new file is noticed by
/// the edit of the file that names it.
fn watch_files(dir: &Path) {
    for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let path = entry.path();
        if path.is_dir() {
            watch_files(&path);
        } else if path.extension().is_none_or(|e| e != "sw") {
            println!("cargo:rerun-if-changed={}", path.display());
        }
    }
}
