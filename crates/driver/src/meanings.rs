//! Meanings given to SQL text (SW-8064): what `stitchwort audit` lists as
//! trusted beside axioms and natives.
//!
//! A statement written as SQL text has no meaning on the model unless its
//! author gives one, a plain function beside the text
//! (`Sql.Checked.meaning`, making a `Sql.Meant`). Nothing checks that
//! function against the text, so a theorem about a program that fetches the
//! statement holds on a database only as far as the two agree. A definition
//! "gives a meaning" when its body calls `Sql.Checked.meaning` or builds a
//! `Sql.Meant` by hand.

use serde::Serialize;
use stitchwort_core::{DataId, DefId, Ev, Term};

use crate::driver::Session;

const MEANING: &str = "Std.Sql.Checked.meaning";
const MEANT: &str = "Std.Sql.Meant";
const CHECKED: &str = "Std.Sql.Checked";

/// A definition that gives a meaning to a SQL text.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Meaning {
    /// The definition that gives the meaning.
    pub name: String,
    /// Where it is, as `file:line`.
    pub at: String,
    /// The definition that holds the text (the `Sql.Checked`), or the
    /// giver's own name when the text is written inside it.
    pub text: String,
}

/// The library's declarations that mark a meaning, found by name once for
/// an environment. All `None` before the SQL library is loaded.
#[derive(Clone, Copy, Default)]
pub struct Marks {
    meaning: Option<DefId>,
    meant: Option<DataId>,
    checked: Option<DataId>,
}

impl Marks {
    pub fn of(g: &Ev) -> Self {
        let env = &g.env;
        let data = |path: &str| env.data_ids().find(|id| &**env.data(*id).path() == path);
        Marks {
            meaning: env.def_ids().find(|id| &**env.def(*id).path() == MEANING),
            meant: data(MEANT),
            checked: data(CHECKED),
        }
    }

    /// Whether the definition `id`, with these terms, gives a meaning. The
    /// library's own `Sql.Checked.meaning` builds the record for its
    /// caller, who is the giver.
    pub fn gives<'a>(&self, id: DefId, terms: impl IntoIterator<Item = &'a Term>) -> bool {
        if self.meaning.is_none() && self.meant.is_none() || Some(id) == self.meaning {
            return false;
        }
        terms.into_iter().any(|term| {
            term.subterms().any(|(sub, _)| match sub {
                Term::Def(called) => Some(*called) == self.meaning,
                Term::Ctor(data, _, _) => Some(*data) == self.meant,
                _ => false,
            })
        })
    }

    /// The giver as the report shows it.
    pub fn describe(&self, session: &Session, g: &Ev, id: DefId) -> Meaning {
        let def = g.def(id);
        let (file, line) = crate::render::location(&session.sources, def.span());
        let holds_text = |other: &DefId| matches!(g.def(*other).ty().strip_loc(), Term::Data(data, _) if Some(*data) == self.checked);
        let text = (def.body().into_iter())
            .flat_map(|body| body.subterms())
            .find_map(|(sub, _)| match sub {
                Term::Def(other) if holds_text(other) => Some(g.def(*other).name().to_string()),
                _ => None,
            })
            .unwrap_or_else(|| def.name().to_string());
        Meaning {
            name: def.name().to_string(),
            at: format!("{file}:{line}"),
            text,
        }
    }

    /// The givers a program reaches from `entry`, following the bodies it
    /// runs. It errs on the side of listing: a giver in a branch never
    /// taken is listed.
    pub fn reached(&self, g: &Ev, entry: &Term) -> Vec<DefId> {
        if self.meaning.is_none() && self.meant.is_none() {
            return Vec::new();
        }
        let mut seen = vec![false; g.env.def_count()];
        let mut found = Vec::new();
        let mut pending: Vec<DefId> = Vec::new();
        let mut push = |term: &Term, pending: &mut Vec<DefId>| {
            for (sub, _) in term.subterms() {
                if let Term::Def(id) = sub
                    && !std::mem::replace(&mut seen[id.0], true)
                {
                    pending.push(*id);
                }
            }
        };
        push(entry, &mut pending);
        while let Some(id) = pending.pop() {
            let Some(body) = g.def(id).run_body() else {
                continue;
            };
            if self.gives(id, [&**body]) {
                found.push(id);
            }
            push(body, &mut pending);
        }
        found.sort();
        found
    }
}
