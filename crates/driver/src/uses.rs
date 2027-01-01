//! `stitchwort uses`: which declarations of a project refer to a given one,
//! read off the checked terms (statement, body, run body, validators), not
//! off the text, so two namespaces defining the same short name are told
//! apart. The text only says whether a declaration wrote a clause lambda
//! that is another's helper ([`Session::users_of`]).

use std::collections::BTreeSet;

use serde::Serialize;
use stitchwort_core::assumption::Decl;
use stitchwort_core::collections::HashMap;
use stitchwort_core::{DefId, Ev};
use stitchwort_syntax::{FileId, SourceMap, Span, decl_ranges, lex_recovering};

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

/// What a program's definitions refer to. Naming what the compiler made from
/// `f` (`f.eq2`, `f.time`) is a use of `f` too, except in `f` and what was
/// made from it.
///
/// A time function refers to nothing. It is made when something first names
/// it (`f.time`), in whichever namespace that is, or in none when that
/// namespace comes from the check cache; and its body mentions what no source
/// does, such as the parts of an instance `f` compares by.
struct Mentions {
    time_owners: HashMap<DefId, DefId>,
    made_from: HashMap<DefId, DefId>,
}

impl Mentions {
    fn new(session: &Session) -> Self {
        Mentions {
            time_owners: session.elab.time_owners(),
            made_from: session.elab.made_from(),
        }
    }

    fn is_time(&self, id: DefId) -> bool {
        self.time_owners.contains_key(&id)
    }

    /// The written definition that `id` is, or was made from.
    fn written(&self, id: DefId) -> DefId {
        self.made_from.get(&id).copied().unwrap_or(id)
    }

    /// Calls `each` with every definition that `id` mentions, time functions
    /// aside, and the one each was made from.
    fn of(&self, g: &Ev, id: DefId, each: &mut dyn FnMut(DefId)) {
        stitchwort_core::assumption::mentions(g, Decl::Def(id), &mut |d| {
            if let Decl::Def(used) = d {
                if !self.is_time(used) {
                    each(used);
                }
                each(self.written(used));
            }
        });
    }

    /// The written definitions that `id` uses: what it mentions, but for the
    /// one it is or was made from.
    fn used_by(&self, g: &Ev, id: DefId, each: &mut dyn FnMut(DefId)) {
        let own = self.written(id);
        self.of(g, id, &mut |used| {
            let used = self.written(used);
            if used != own {
                each(used);
            }
        });
    }
}

/// A word of a source file, and the byte it starts at.
type Word<'a> = (usize, &'a str);

/// The declarations of the source files read so far, as words.
struct Written<'a> {
    sources: &'a SourceMap,
    files: HashMap<FileId, Vec<Vec<Word<'a>>>>,
}

impl<'a> Written<'a> {
    /// The words of the declaration around the start of `span`.
    fn around(&mut self, span: Span) -> &[Word<'a>] {
        let sources = self.sources;
        let declarations = self.files.entry(span.file).or_insert_with(|| {
            let text = &sources.get(span.file).text;
            let tokens = lex_recovering(span.file, text).tokens;
            (decl_ranges(&tokens).unwrap_or_default().into_iter())
                .filter_map(|declaration| tokens.get(declaration))
                .map(|tokens| {
                    (tokens.iter())
                        .filter_map(|t| Some((t.span.start as usize, text.get(t.span.range())?)))
                        .filter(|(_, word)| !word.trim().is_empty())
                        .collect()
                })
                .collect()
        });
        let at = span.start as usize;
        let next = declarations
            .partition_point(|words| words.first().is_some_and(|(start, _)| *start <= at));
        next.checked_sub(1).map_or(&[], |i| &declarations[i])
    }

    /// The arms of the `match` at `span`.
    fn arms(&mut self, span: Span) -> Vec<Word<'a>> {
        (self.around(span).iter())
            .filter(|(at, _)| span.range().contains(at))
            .skip_while(|(_, word)| *word != "|")
            .copied()
            .collect()
    }
}

/// Whether `text` has `arms` in it, perhaps with other names for what they
/// bind.
fn has_arms(text: &[Word], arms: &[Word]) -> bool {
    !arms.is_empty()
        && text
            .windows(arms.len())
            .any(|part| same_but_names(part, arms))
}

/// Whether two texts of as many words are the same once one's variables, and
/// other names in lower case, are renamed to the other's.
fn same_but_names(a: &[Word], b: &[Word]) -> bool {
    let (mut to, mut from) = (HashMap::default(), HashMap::default());
    a.iter().zip(b).all(|((_, a), (_, b))| {
        let ((a, after_a), (b, after_b)) = (head(a), head(b));
        let may_differ = [a, b]
            .iter()
            .all(|word| word.starts_with(|c: char| c.is_lowercase()));
        after_a == after_b
            && (a == b || may_differ)
            && *to.entry(a).or_insert(b) == b
            && *from.entry(b).or_insert(a) == a
    })
}

/// A dotted name's first part, and the rest.
fn head(word: &str) -> (&str, &str) {
    word.split_at(word.find('.').unwrap_or(word.len()))
}

impl Session {
    /// Whether `id`, of the declaration around `at`, mentions `target` by a
    /// clause lambda that it writes, where that is the helper of another
    /// declaration that wrote it before: the helper's call is all that is left
    /// of it (SW-5213). Mentioning the helper isn't enough, since a proof about
    /// a function mentions the function's: the text says which it is, by the
    /// lambda's arms or the name of `target`, whose last part is `short`.
    fn writes_helper_of_another(
        &self,
        g: &Ev,
        mentions: &Mentions,
        lifted: &HashMap<DefId, Span>,
        written: &mut Written,
        (id, at): (DefId, Span),
        (target, short): (DefId, &str),
    ) -> bool {
        let mut helpers = BTreeSet::new();
        mentions.of(g, id, &mut |used| {
            if used != id && lifted.contains_key(&used) {
                helpers.insert(used);
            }
        });
        helpers.into_iter().any(|helper| {
            let mut seen = BTreeSet::from([helper]);
            let mut pending = vec![helper];
            let mut hit = false;
            while let Some(next) = pending.pop() {
                mentions.of(g, next, &mut |used| {
                    hit |= used == target;
                    if lifted.contains_key(&used) && seen.insert(used) {
                        pending.push(used);
                    }
                });
            }
            if !hit {
                return false;
            }
            let arms = written.arms(lifted[&helper]);
            let text = written.around(at);
            let named = |(_, word): &Word| word.rsplit('.').next() == Some(short);
            text.iter().any(named) || has_arms(text, &arms)
        })
    }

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
    /// `target`, sorted by namespace and place. A clause lambda written as
    /// in a declaration before it is that one's helper, whose mentions are
    /// this one's too ([`Self::writes_helper_of_another`]).
    pub fn users_of(&self, namespaces: &[String], target: DefId) -> Vec<User> {
        let g = self.elab.ev();
        let made = Generated::new(&g);
        let mentions = Mentions::new(self);
        let lifted: HashMap<DefId, Span> = self.elab.lifted_matches().collect();
        let target_path = g.def(target).path().to_string();
        let short = target_path.rsplit('.').next().unwrap_or_default();
        let mut written = Written {
            sources: &self.sources,
            files: HashMap::default(),
        };
        let mut seen = BTreeSet::new();
        let mut users = BTreeSet::new();
        for ns in namespaces {
            for i in self.elab.namespace_def_range(ns) {
                if !seen.insert(i) {
                    continue;
                }
                let id = DefId(i);
                let helper = g.def(id).path().contains(".%");
                if mentions.is_time(id) || (!helper && made.contains(&g, id)) {
                    continue;
                }
                // A helper (`f.%match1`) is credited to `f`.
                let user = mentions.written(id);
                if user == mentions.written(target) {
                    continue;
                }
                let mut hit = false;
                mentions.of(&g, id, &mut |used| {
                    hit |= used == target;
                });
                let by = (id, g.def(user).span());
                if !hit
                    && !self.writes_helper_of_another(
                        &g,
                        &mentions,
                        &lifted,
                        &mut written,
                        by,
                        (target, short),
                    )
                {
                    continue;
                }
                // A helper of a type has no definition to be credited to.
                let path = g.def(user).path().to_string();
                let name = path.split(".%").next().unwrap_or(&path);
                users.insert(self.user_at(&g, user, name.to_string()));
            }
        }
        users.into_iter().collect()
    }

    /// The written definitions in the namespaces `scope` (and under them)
    /// that no declaration of `namespaces`, the whole project, refers to
    /// besides itself and what the compiler made from it, so one used only
    /// by its own recursion is among them. Tests, and theorems named
    /// `…Example`, are left out: nothing is meant to use them.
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
                mentions.used_by(&g, id, &mut |used| {
                    mentioned.insert(used);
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
