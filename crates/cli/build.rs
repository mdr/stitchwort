//! Embeds the diagnostic-code entries, one file per code in `docs/codes/`
//! (`CODE.md`), so that adding an entry is adding a file (docs/codes/README.md).

use std::fmt::Write as _;
use std::path::Path;

fn main() {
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
