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

/// The commit this build is of, as `STITCHWORT_GIT_COMMIT`, for `--version`
/// and `stitchwort version`: the environment variable of that name if set
/// (a build with no `.git`, such as the Nix one, can pass it), else
/// `git rev-parse` in the source folder, else `unknown`. Cargo reruns this
/// when HEAD or the branch it names moves.
fn emit_git_commit() {
    println!("cargo:rerun-if-env-changed=STITCHWORT_GIT_COMMIT");
    let from_env = std::env::var("STITCHWORT_GIT_COMMIT")
        .ok()
        .filter(|c| !c.trim().is_empty());
    let commit = from_env.unwrap_or_else(|| {
        let git = |args: &[&str]| {
            std::process::Command::new("git")
                .args(args)
                .current_dir(env!("CARGO_MANIFEST_DIR"))
                .output()
                .ok()
                .filter(|o| o.status.success())
                .and_then(|o| String::from_utf8(o.stdout).ok())
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
        };
        // `--git-path` is right in a linked worktree, where `.git` is a
        // file. A path that doesn't exist makes cargo rerun every time, so
        // only existing ones are named (a packed branch has no ref file).
        let mut watch = vec!["HEAD".to_string()];
        if let Some(head) = git(&["symbolic-ref", "-q", "HEAD"]) {
            watch.push(head);
        }
        for what in watch {
            if let Some(p) = git(&["rev-parse", "--git-path", &what]) {
                let p = Path::new(env!("CARGO_MANIFEST_DIR")).join(p);
                if p.exists() {
                    println!("cargo:rerun-if-changed={}", p.display());
                }
            }
        }
        git(&["rev-parse", "--short=10", "HEAD"]).unwrap_or_else(|| "unknown".to_string())
    });
    println!("cargo:rustc-env=STITCHWORT_GIT_COMMIT={commit}");
}
