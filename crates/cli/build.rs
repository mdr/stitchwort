//! Embeds the diagnostic-code entries, one file per code in `docs/codes/`
//! (`CODE.md`), so that adding an entry is adding a file (docs/codes/README.md).

use std::fmt::Write as _;
use std::path::Path;

fn main() {
    emit_profile_subdir();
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
