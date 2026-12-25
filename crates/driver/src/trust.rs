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
//! And whether it may not end: whether `main`'s own type says `Partial`.
//! That needs no search, since `Partial` can't be handled: whatever runs
//! code that has it says it too.
//!
//! "Reaches" is as lowering finds it ([`stitchwort_rt::lower::reached`]), so
//! it errs on the side of listing: an operation in a branch never taken is
//! listed. A handler's clause is counted only for an operation of its
//! ability that the program's code names (SW-7826), so a program that only
//! reads files is not said to write them because the disk's handler could.

use serde::Serialize;
use stitchwort_core::DefId;
use stitchwort_rt::host::table::IO_OPERATIONS;
use stitchwort_syntax::Diagnostic;

use crate::driver::Session;
use crate::meanings::{Kind, Marks, Meaning};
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
    /// Whether `main`'s type says `Partial`, so that nothing shows it ends.
    pub partial: bool,
    /// What it can do outside itself, `IO`'s own operations first.
    pub operations: Vec<Operation>,
    /// Definitions that call `IO.host` with a name worked out at run time,
    /// so that which operations they reach can't be listed.
    pub unnamed: Vec<String>,
    /// The natives it reaches, by name.
    pub natives: Vec<Native>,
    /// The meanings given to SQL text that it reaches, and what else it says
    /// of the database by its author's word ([`crate::meanings`]).
    pub meanings: Vec<Meaning>,
}

impl Session {
    /// What the program run from `main` trusts beyond the kernel.
    pub fn trust(&self, main: &Main) -> Result<Trust, Diagnostic> {
        let g = &self.elab.ev();
        let reached = stitchwort_rt::lower::reached(
            g,
            self.elab.options.limits,
            main.term(),
            &self.elab.handler_dispatchers(),
        )?;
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
        let marks = Marks::of(self);
        let meanings = marks.describe(self, g, marks.reached(g, main.term()));
        Ok(Trust {
            partial: main.partial,
            meanings,
            operations,
            unnamed: {
                // A helper lifted out of a definition (`ask.%match1`) is
                // shown as the definition its code was written in.
                let mut written: Vec<String> = (reached.unnamed.iter())
                    .map(|id| name(*id))
                    .map(|n| n.split(".%").next().unwrap_or(&n).to_string())
                    .collect();
                written.dedup();
                written
            },
            natives,
        })
    }
}

impl Trust {
    /// The short report: a count and the names.
    pub fn summary(&self) -> String {
        let mut out =
            String::from("What `main` trusts beyond the kernel (each explained by `--trust`):\n");
        if self.partial {
            out.push_str(
                "  it may not end: the type of `main` says `Partial`, so nothing shows that it does\n",
            );
        }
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
        for (kind, one, many) in [
            (
                Kind::Text,
                "meaning given to SQL text, which nothing checks against the text",
                "meanings given to SQL text, which nothing checks against the text",
            ),
            (
                Kind::Instance,
                "instance that says how the database treats a type, which nothing checks",
                "instances that say how the database treats a type, which nothing checks",
            ),
            (
                Kind::Operation,
                "definition that asks the database itself, and may tell it from the model",
                "definitions that ask the database themselves, and may tell it from the model",
            ),
        ] {
            let of_kind = self.meanings_of(kind);
            if !of_kind.is_empty() {
                let what = if of_kind.len() == 1 { one } else { many };
                out.push_str(&format!("  {} {what}:\n", of_kind.len()));
                wrapped(&mut out, of_kind.iter().map(|m| m.name.as_str()));
            }
        }
        out
    }

    fn meanings_of(&self, kind: Kind) -> Vec<&Meaning> {
        self.meanings.iter().filter(|m| m.kind == kind).collect()
    }

    /// The whole report, for somebody who has never seen a native.
    pub fn detail(&self) -> String {
        let mut out = String::from(
            "What `main` trusts beyond the kernel\n\n\
             The kernel checks every definition and proof. These things about a running\n\
             program are outside what it checks.\n\n",
        );
        if self.partial {
            out.push_str(
                "It may not end: the type of `main` says `Partial`, as the type of any code that\n\
                 runs something not shown to finish must. A server that runs until it is stopped\n\
                 is one such program; a loop that never ends by mistake would be another.\n\n",
            );
        }
        out.push_str(
            "1. What the program can do outside itself. A program touches the world only\n   \
             through the operations below. One is listed if code that `main` can reach\n   \
             performs it, even in a branch it never takes. Of what a handler does, the\n   \
             part for one operation of its ability counts only if the program's code\n   \
             names that operation:\n",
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
        let mut number = 2;
        for (kind, about) in [
            (
                Kind::Text,
                "Meanings given to SQL text. A statement written as SQL text is run by the\n   \
                 database as written. On the model, where tests and proofs are, it is answered\n   \
                 by a function its author wrote beside it. Nothing checks the function against\n   \
                 the text: a theorem about the program holds on a database only as far as they\n   \
                 agree. Each is named by the definition that gives the meaning:\n",
            ),
            (
                Kind::Instance,
                "Instances that say how the database treats a type: how it orders the type's\n   \
                 values, or what it adds up. The model goes by what they say, and the database\n   \
                 by the value its column holds. Nothing checks one against the other. Each is\n   \
                 named by the definition that makes the instance:\n",
            ),
            (
                Kind::Operation,
                "Definitions that ask the database themselves, instead of through a query. The\n   \
                 answer tells such a definition whether it is on the model or on a database, so\n   \
                 it may do on a database what no theorem about the model has looked at:\n",
            ),
        ] {
            let of_kind = self.meanings_of(kind);
            if of_kind.is_empty() {
                continue;
            }
            number += 1;
            out.push_str(&format!("\n{number}. {about}"));
            let width = (of_kind.iter()).map(|m| m.name.len()).max().unwrap_or(0);
            for meaning in of_kind {
                let what = match &meaning.text {
                    Some(text) if *text != meaning.name => format!("of the text `{text}`"),
                    Some(_) => "of its SQL text".to_string(),
                    None => format!("`{}`", meaning.by.join("`, `")),
                };
                out.push_str(&format!(
                    "     {:width$}  {}  {what}\n",
                    meaning.name, meaning.at
                ));
            }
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
