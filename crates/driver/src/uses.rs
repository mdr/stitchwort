//! `stitchwort uses`: which declarations of a project refer to a given one,
//! read off the checked terms (statement, body, run body, validators), not
//! off the text, so two namespaces defining the same short name are told
//! apart.

use std::collections::BTreeSet;

use serde::Serialize;
use stitchwort_core::assumption::Decl;
use stitchwort_core::collections::HashMap;
use stitchwort_core::{DefId, Ev};

use crate::audit::Generated;
use crate::driver::Session;

/// A declaration that refers to the one asked about.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct User {
    /// The namespace the user is in: its full name without the last part.
    pub namespace: String,
    /// The user's full name.
    pub declaration: String,
    pub file: String,
    pub line: usize,
}

/// Whether the definition is a user-written one or a lifted helper of one
/// (`f.%match1`), which is credited to `f`.
fn owner(path: &str) -> &str {
    path.split_once(".%").map_or(path, |(head, _)| head)
}

/// What a program's definitions refer to, its time functions aside. A time
/// function is made when something first names it (`f.time`), in whichever
/// namespace that is, or in none when that namespace comes from the check
/// cache; and its body mentions what no source does, such as the parts of
/// an instance `f` compares by. So it is no user of anything, and naming it
/// is a use of `f`.
struct Mentions {
    time_owners: HashMap<DefId, DefId>,
}

impl Mentions {
    fn new(session: &Session) -> Self {
        Mentions {
            time_owners: session.elab.time_owners(),
        }
    }

    fn is_time(&self, id: DefId) -> bool {
        self.time_owners.contains_key(&id)
    }

    /// Calls `each` with every definition that `id` mentions.
    fn of(&self, g: &Ev, id: DefId, each: &mut dyn FnMut(DefId)) {
        stitchwort_core::assumption::mentions(g, Decl::Def(id), &mut |d| {
            if let Decl::Def(used) = d {
                each(self.time_owners.get(&used).copied().unwrap_or(used));
            }
        });
    }
}

impl Session {
    /// The definitions of `namespaces` (project namespaces as loaded) whose
    /// full name is `name` or ends in `.name`, written in source.
    pub fn defs_named(&self, namespaces: &[String], name: &str) -> Vec<DefId> {
        let made = Generated::new(&self.elab.ev());
        let g = self.elab.ev();
        let mut found = BTreeSet::new();
        for ns in namespaces {
            for i in self.elab.namespace_def_range(ns) {
                let path = g.def(DefId(i)).path();
                let matches = **path == *name
                    || path
                        .strip_suffix(name)
                        .is_some_and(|head| head.ends_with('.'));
                if matches && !path.contains('%') && !made.contains(&g, DefId(i)) {
                    found.insert(i);
                }
            }
        }
        found.into_iter().map(DefId).collect()
    }

    /// The declarations in `namespaces` whose checked terms mention
    /// `target`, sorted by namespace and place.
    pub fn users_of(&self, namespaces: &[String], target: DefId) -> Vec<User> {
        let g = self.elab.ev();
        let made = Generated::new(&g);
        let mentions = Mentions::new(self);
        let mut seen = BTreeSet::new();
        let mut users = BTreeSet::new();
        for ns in namespaces {
            for i in self.elab.namespace_def_range(ns) {
                if !seen.insert(i) || i == target.0 {
                    continue;
                }
                let id = DefId(i);
                let def = g.def(id);
                let path = def.path().to_string();
                let helper = path.contains(".%");
                if mentions.is_time(id) || (!helper && made.contains(&g, id)) {
                    continue;
                }
                let mut hit = false;
                mentions.of(&g, id, &mut |used| {
                    hit |= used == target;
                });
                if !hit {
                    continue;
                }
                let name = owner(&path).to_string();
                if *name == **g.def(target).path() {
                    continue;
                }
                users.insert(self.user_at(&g, id, name));
            }
        }
        users.into_iter().collect()
    }

    /// The written definitions in the namespaces `scope` (and under them)
    /// that no declaration of `namespaces`, the whole project, refers to
    /// besides itself. Tests, and theorems named `…Example`, are left out:
    /// nothing is meant to use them.
    pub fn unused_in(&self, namespaces: &[String], scope: &[String]) -> Vec<User> {
        let g = self.elab.ev();
        let made = Generated::new(&g);
        let mentions = Mentions::new(self);
        let mut seen = BTreeSet::new();
        let mut mentioned = BTreeSet::new();
        let mut candidates = Vec::new();
        let tests: BTreeSet<DefId> = self.elab.tests().iter().map(|t| t.def).collect();
        for ns in namespaces {
            for i in self.elab.namespace_def_range(ns) {
                let id = DefId(i);
                if !seen.insert(i) || mentions.is_time(id) {
                    continue;
                }
                mentions.of(&g, id, &mut |used| {
                    if used != id {
                        mentioned.insert(used);
                    }
                });
                let path = g.def(id).path().to_string();
                let in_scope = scope.iter().any(|s| {
                    path.strip_prefix(s.as_str())
                        .is_some_and(|rest| rest.starts_with('.'))
                });
                if in_scope
                    && !path.contains('%')
                    && !path.ends_with("Example")
                    && !tests.contains(&id)
                    && !made.contains(&g, id)
                    && !self.abandoned(id, &path)
                {
                    candidates.push(id);
                }
            }
        }
        let mut users: Vec<User> = candidates
            .into_iter()
            .filter(|id| !mentioned.contains(id))
            .map(|id| self.user_at(&g, id, g.def(id).path().to_string()))
            .collect();
        users.sort();
        users
    }

    /// The written definitions in the namespaces `scope` (and under them)
    /// that no root reaches: the roots are the tests, `…Example` theorems,
    /// declarations outside `scope`, and `roots` (the declarations named with
    /// `--root`). Unlike [`Self::unused_in`], a declaration that only an
    /// unreachable declaration refers to is itself unreachable.
    pub fn dead_in(&self, namespaces: &[String], scope: &[String], roots: &[DefId]) -> Vec<User> {
        let g = self.elab.ev();
        let made = Generated::new(&g);
        let mentions = Mentions::new(self);
        let in_scope = |path: &str| {
            scope.iter().any(|s| {
                path.strip_prefix(s.as_str())
                    .is_some_and(|rest| rest.starts_with('.'))
            })
        };
        let tests: BTreeSet<DefId> = self.elab.tests().iter().map(|t| t.def).collect();
        let mut all = BTreeSet::new();
        for ns in namespaces {
            all.extend(self.elab.namespace_def_range(ns));
        }
        all.retain(|&i| !mentions.is_time(DefId(i)));
        let mut pending: Vec<DefId> = roots.to_vec();
        for &i in &all {
            let id = DefId(i);
            let path = g.def(id).path();
            if tests.contains(&id) || path.ends_with("Example") || !in_scope(path) {
                pending.push(id);
            }
        }
        let mut reachable = BTreeSet::new();
        while let Some(id) = pending.pop() {
            if !reachable.insert(id) {
                continue;
            }
            mentions.of(&g, id, &mut |used| pending.push(used));
        }
        let mut dead: Vec<User> = all
            .into_iter()
            .filter(|&i| {
                let id = DefId(i);
                let path = g.def(id).path().to_string();
                in_scope(&path)
                    && !path.contains('%')
                    && !made.contains(&g, id)
                    && !self.abandoned(id, &path)
                    && !reachable.contains(&id)
            })
            .map(|i| self.user_at(&g, DefId(i), g.def(DefId(i)).path().to_string()))
            .collect();
        dead.sort();
        dead
    }

    /// Whether the definition `id`, with full name `path`, is one an
    /// elaboration attempt gave up (a local definition lifted again after
    /// the kernel refused it with a catch-all arm's marks dropped): the
    /// kernel keeps it, but the scope binds its name to the definition of
    /// the attempt that succeeded.
    fn abandoned(&self, id: DefId, path: &str) -> bool {
        self.elab.lookup_def(path).is_some_and(|bound| bound != id)
    }

    fn user_at(&self, g: &stitchwort_core::Ev, id: DefId, name: String) -> User {
        let span = g.def(id).span();
        let file = self.sources.get(span.file);
        let before = &file.text[..(span.start as usize).min(file.text.len())];
        User {
            namespace: name
                .rsplit_once('.')
                .map_or(String::new(), |(ns, _)| ns.to_string()),
            declaration: name,
            file: file.name.clone(),
            line: before.matches('\n').count() + 1,
        }
    }
}
