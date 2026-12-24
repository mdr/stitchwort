//! What a program trusts beyond the kernel, for `stitchwort audit`
//! (SW-7606): the answer to "what can this program touch?", and to "which
//! of its code is not what was checked?".
//!
//! Two lists, both of things the program's `main` reaches:
//! - what it can do outside itself: `IO`'s operations and the host
//!   operations behind `IO.host` (`stitchwort_rt::host::table`), each with a
//!   line on what it does;
//! - the natives: definitions the runtime runs as code of its own, each
//!   named by the definition it stands for, which is what proofs are about.
//!
//! "Reaches" is as lowering finds it ([`stitchwort_rt::lower::reached`]), so
//! it errs on the side of listing: an operation in a branch never taken is
//! listed.

use serde::Serialize;
use stitchwort_core::DefId;
use stitchwort_rt::host::table::{self, IO_OPERATIONS};
use stitchwort_syntax::Diagnostic;

use crate::driver::Session;
use crate::run::Main;

/// Something a program can do outside itself.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Operation {
    /// `net.listen` for a host operation, `IO.print` for one of `IO`'s.
    pub name: String,
    /// What it does, to follow "the program": `reads a file`.
    pub does: String,
    /// The first definition found that performs it, if it isn't `main`.
    pub by: Option<String>,
}

/// A definition the runtime runs as code of its own.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Native {
    /// The definition it stands for.
    pub name: String,
    /// The kind of thing it works on: `text`.
    pub kind: &'static str,
    /// Where the definition is, as `file:line`.
    pub at: String,
}

/// What a program trusts beyond the kernel.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct Trust {
    /// What it can do outside itself, `IO`'s own operations first.
    pub operations: Vec<Operation>,
    /// Definitions that call `IO.host` with a name worked out at run time,
    /// so that which operations they reach can't be listed.
    pub unnamed: Vec<String>,
    /// The natives it reaches, by name.
    pub natives: Vec<Native>,
}

impl Session {
    /// What the program run from `main` trusts beyond the kernel.
    pub fn trust(&self, main: &Main) -> Result<Trust, Diagnostic> {
        let g = &self.elab.ev();
        let reached = stitchwort_rt::lower::reached(g, self.elab.options.limits, main.term())?;
        let name = |id: DefId| g.def(id).name().to_string();
        let mut operations = Vec::new();
        for (ctor, by) in &reached.io {
            let short = ctor.trim_start_matches('%');
            // `host` is the door to the table's operations, listed below.
            if short == "host" {
                continue;
            }
            let does = IO_OPERATIONS
                .iter()
                .find(|(known, _)| *known == short)
                .map_or(
                    "performs an operation of `IO` that `audit` has no line for",
                    |(_, d)| d,
                );
            operations.push(Operation {
                name: format!("IO.{short}"),
                does: does.to_string(),
                by: by.map(name),
            });
        }
        operations.sort_by(|a, b| a.name.cmp(&b.name));
        operations.extend(reached.host.iter().map(|(op, by)| Operation {
            name: op.name.to_string(),
            does: op.does.to_string(),
            by: Some(name(*by)),
        }));
        let mut natives: Vec<Native> = (reached.natives.iter())
            .map(|&(id, kind)| {
                let (file, line) = crate::render::location(&self.sources, g.def(id).span());
                Native {
                    name: name(id),
                    kind,
                    at: format!("{file}:{line}"),
                }
            })
            .collect();
        natives.sort_by(|a, b| a.name.cmp(&b.name));
        natives.dedup_by(|a, b| a.name == b.name);
        Ok(Trust {
            operations,
            unnamed: reached.unnamed.iter().map(|id| name(*id)).collect(),
            natives,
        })
    }
}

/// A vital host operation that a program can reach and its runner can't
/// perform ([`Session::needs`]).
#[derive(Clone)]
pub struct Needed {
    pub operation: &'static table::Operation,
    /// The first definition found that performs it.
    pub by: String,
}

impl Session {
    /// For a runner that can't perform every host operation (the
    /// playground): the first operation the program run from `main` can
    /// reach that is vital ([`table::Operation::vital`]) and that `has`
    /// says the runner lacks, so that the program is refused before it
    /// starts and not half way. `None` too when what it reaches can't be
    /// found: the run then says why.
    pub fn needs(&self, main: &Main, has: impl Fn(&table::Operation) -> bool) -> Option<Needed> {
        let g = &self.elab.ev();
        let reached =
            stitchwort_rt::lower::reached(g, self.elab.options.limits, main.term()).ok()?;
        let (operation, by) = (reached.host.iter()).find(|(op, _)| op.vital && !has(op))?;
        Some(Needed {
            operation,
            by: g.def(*by).name().to_string(),
        })
    }
}

impl Trust {
    /// The short report: a count and the names.
    pub fn summary(&self) -> String {
        let mut out =
            String::from("What `main` trusts beyond the kernel (each explained by `--trust`):\n");
        if self.operations.is_empty() && self.unnamed.is_empty() {
            out.push_str("  outside itself, it can do nothing: it performs no operation of `IO`\n");
        } else {
            out.push_str(&format!(
                "  outside itself, it can do {}:\n",
                count(self.operations.len(), "thing")
            ));
            wrapped(&mut out, self.operations.iter().map(|op| op.name.as_str()));
        }
        if !self.unnamed.is_empty() {
            out.push_str("  and whatever host operation these name when they run:\n");
            wrapped(&mut out, self.unnamed.iter().map(String::as_str));
        }
        out.push_str(&format!(
            "  {} run as the runtime's own code, not as written:\n",
            count(self.natives.len(), "definition")
        ));
        wrapped(&mut out, self.natives.iter().map(|n| n.name.as_str()));
        out
    }

    /// The whole report, for somebody who has never seen a native.
    pub fn detail(&self) -> String {
        let mut out = String::from(
            "What `main` trusts beyond the kernel\n\n\
             The kernel checks every definition and proof. Two things about a running\n\
             program are outside what it checks.\n\n\
             1. What the program can do outside itself. A program touches the world only\n   \
             through the operations below, and these are the ones `main` can reach\n   \
             (listed even if they are in a branch it never takes):\n",
        );
        let width = (self.operations.iter())
            .map(|op| op.name.len())
            .max()
            .unwrap_or(0);
        if self.operations.is_empty() {
            out.push_str("     none: it performs no operation of `IO`\n");
        }
        for op in &self.operations {
            let by = match &op.by {
                Some(by) => format!(" (in `{by}`)"),
                None => String::new(),
            };
            out.push_str(&format!("     {:width$}  {}{by}\n", op.name, op.does));
        }
        if !self.unnamed.is_empty() {
            out.push_str(&format!(
                "   These call the host with a name worked out when the program runs, so\n   \
                 what they reach can't be listed: {}\n",
                self.unnamed.join(", ")
            ));
        }
        out.push_str(&format!(
            "\n2. Natives: {} that the runtime runs as code of its own, for\n   \
             speed, in place of the definition as written. Proofs are about the definition;\n   \
             that the runtime's code does the same is tested, not proved. Each is named\n   \
             by the definition it stands for:\n",
            count(self.natives.len(), "definition")
        ));
        let width = (self.natives.iter())
            .map(|n| n.name.len())
            .max()
            .unwrap_or(0);
        let mut kind = "";
        for native in &self.natives_by_kind() {
            if native.kind != kind {
                kind = native.kind;
                out.push_str(&format!("   {kind}\n"));
            }
            out.push_str(&format!("     {:width$}  {}\n", native.name, native.at));
        }
        out
    }

    fn natives_by_kind(&self) -> Vec<&Native> {
        let mut natives: Vec<&Native> = self.natives.iter().collect();
        natives.sort_by_key(|n| n.kind);
        natives
    }
}

/// The names, separated by commas, on lines of at most 100 columns
/// indented by four.
fn wrapped<'a>(out: &mut String, names: impl Iterator<Item = &'a str>) {
    let mut line = String::new();
    for name in names {
        if !line.is_empty() && line.len() + name.len() + 2 > 96 {
            out.push_str(&format!("    {line},\n"));
            line.clear();
        }
        if !line.is_empty() {
            line.push_str(", ");
        }
        line.push_str(name);
    }
    if !line.is_empty() {
        out.push_str(&format!("    {line}\n"));
    }
}

/// `1 thing`, `3 things`.
fn count(n: usize, noun: &str) -> String {
    format!("{n} {noun}{}", if n == 1 { "" } else { "s" })
}
