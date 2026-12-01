//! `stitchwort agent-guide` and `stitchwort new [--agent]`: guidance for an
//! AI agent that writes Stitchwort outside this repository (SW-5441).
//!
//! The guide is `docs/agent-guide.md`, embedded at build time so it always
//! describes the installed compiler; `new --agent` writes a short
//! `AGENTS.md` that points at it rather than copying it.

use std::path::Path;
use std::process::ExitCode;

const GUIDE: &str = include_str!("../../../docs/agent-guide.md");

/// The guide, led by a line that names the compiler it matches.
pub fn guide_text() -> String {
    format!(
        "Stitchwort agent guide for stitchwort {} (the installed compiler)\n\n{GUIDE}",
        env!("CARGO_PKG_VERSION")
    )
}

pub fn agent_guide() -> ExitCode {
    use std::io::Write;
    // A closed pipe (`| head`) is not an error.
    let _ = std::io::stdout().write_all(guide_text().as_bytes());
    ExitCode::SUCCESS
}

const AGENTS_MD: &str = "# Working in this project (Stitchwort)

This project is written in Stitchwort, a functional language with proofs.
Before writing code, run `stitchwort agent-guide` and read it: it is the
guide for this compiler's version.

Key commands, from this folder:

- `stitchwort check NAMESPACE`: type-check and prove; read the first
  diagnostic first, and `stitchwort explain CODE` for a code you don't know.
- `stitchwort check --fix`, `stitchwort lint --fix`: apply the certain fixes.
- `stitchwort goal --at FILE:LINE`: the goal at a point of a proof.
- `stitchwort search 'PATTERN'`, `stitchwort search --at FILE:LINE`: find a
  lemma by the shape of its statement, or what closes a `?`.
- `stitchwort audit NAMESPACE`: finish a proof with this; read every line.
- `stitchwort test NAMESPACE`, `stitchwort fmt`.

Never weaken a statement to get a proof through.
";

/// The namespace for a project folder named `name`: its letters and digits,
/// each word capitalised (`my-shop` is `MyShop`).
fn namespace_for(name: &str) -> Option<String> {
    let ns: String = name
        .split(|c: char| !c.is_ascii_alphanumeric())
        .filter(|w| !w.is_empty())
        .map(|w| {
            let mut cs = w.chars();
            let first = cs.next().unwrap().to_ascii_uppercase();
            format!("{first}{}", cs.as_str())
        })
        .collect();
    ns.chars()
        .next()
        .is_some_and(|c| c.is_ascii_uppercase())
        .then_some(ns)
}

/// `stitchwort new NAME [--agent]`: a project folder `NAME` with
/// `stitchwort.yaml` and `src/<Ns>/Main.sw`, and with `agent` also `AGENTS.md`.
pub fn new_project(name: &Path, agent: bool) -> ExitCode {
    let Some(ns) = name
        .file_name()
        .and_then(|n| n.to_str())
        .and_then(namespace_for)
    else {
        eprintln!(
            "error: `{}` doesn't give a namespace name (start the folder's name with a letter)",
            name.display()
        );
        return ExitCode::from(2);
    };
    if name.exists() && name.read_dir().is_ok_and(|mut d| d.next().is_some()) {
        eprintln!("error: {} exists and isn't empty", name.display());
        return ExitCode::from(2);
    }
    let main = format!(
        "namespace {ns}.Main

--| The text `main` prints.
def greeting: Text := \"hello\"

def main(): {{IO}} () := IO.print greeting

test \"greeting\" := greeting == \"hello\"
"
    );
    let mut files = vec![
        (
            "stitchwort.yaml".to_string(),
            "sources: [src]\n".to_string(),
        ),
        (format!("src/{ns}/Main.sw"), main),
    ];
    if agent {
        files.push(("AGENTS.md".to_string(), AGENTS_MD.to_string()));
    }
    for (path, text) in &files {
        let path = name.join(path);
        let written = path
            .parent()
            .map_or(Ok(()), std::fs::create_dir_all)
            .and_then(|()| std::fs::write(&path, text));
        if let Err(e) = written {
            eprintln!("error: can't write {}: {e}", path.display());
            return ExitCode::FAILURE;
        }
    }
    println!(
        "created {} (namespace {ns}.Main); next: cd {} && stitchwort check",
        name.display(),
        name.display()
    );
    ExitCode::SUCCESS
}
