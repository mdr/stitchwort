//! Where each rewrite applies in a program, and what it writes there.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use stitchwort_elab::{NavIndex, NavTarget};
use stitchwort_syntax::tree::{Element, Leaf, Node, NodeKind, SyntaxFile};
use stitchwort_syntax::{FileId, Tok};

/// A kind of rewrite. The module's doc says what each may change.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    Local,
    Shadow,
    Brackets,
    Curry,
    Pipe,
    DotPipe,
    Swap,
    Unused,
    Import,
    Let,
    Type,
    Arms,
}

impl Kind {
    pub const ALL: [Kind; 12] = [
        Kind::Local,
        Kind::Shadow,
        Kind::Brackets,
        Kind::Curry,
        Kind::Pipe,
        Kind::DotPipe,
        Kind::Swap,
        Kind::Unused,
        Kind::Import,
        Kind::Let,
        Kind::Type,
        Kind::Arms,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Kind::Local => "local",
            Kind::Shadow => "shadow",
            Kind::Brackets => "brackets",
            Kind::Curry => "curry",
            Kind::Pipe => "pipe",
            Kind::DotPipe => "dot-pipe",
            Kind::Swap => "swap",
            Kind::Unused => "unused",
            Kind::Import => "import",
            Kind::Let => "let",
            Kind::Type => "type",
            Kind::Arms => "arms",
        }
    }

    /// Whether every declaration keeps its content hash.
    pub fn keeps_hashes(self) -> bool {
        !matches!(self, Kind::Let | Kind::Type)
    }

    /// Whether the hints about style (`L-…`) stay too: they are about how the
    /// program is written, which most rewrites change.
    pub fn keeps_hints(self) -> bool {
        matches!(self, Kind::Swap | Kind::Unused | Kind::Import | Kind::Arms)
    }
}

/// One place where a rewrite applies.
#[derive(Clone, Debug)]
pub struct Site {
    /// Disjoint, in order.
    pub edits: Vec<(Range<usize>, String)>,
    /// What no other site made at the same time may touch.
    pub holds: Vec<Range<usize>>,
    pub what: String,
    /// A new name with the one it stands for, which messages have.
    pub renamed: Option<(String, String)>,
    /// Whether the terms stay the same, if they do for its [`Kind`].
    pub same_terms: bool,
}

impl Site {
    /// Edits inside `whole`, which no other site may touch.
    fn within(whole: Range<usize>, edits: Vec<(Range<usize>, String)>, what: String) -> Site {
        Site {
            edits,
            holds: vec![whole],
            what,
            renamed: None,
            same_terms: true,
        }
    }

    pub fn meets(&self, other: &Site) -> bool {
        (self.holds.iter())
            .any(|a| (other.holds.iter()).any(|b| a.start <= b.end && b.start <= a.end))
    }
}

/// A program that was accepted, with what the rewrites read of it.
pub struct Program<'a> {
    pub text: &'a str,
    pub file: FileId,
    pub tree: &'a SyntaxFile,
    pub nav: &'a NavIndex,
}

/// Functions of the prelude whose names the editor's index takes for variables
/// where a statement begins with `∀ [x: T] =>`: `not` in
/// `theorem t: ∀ [b: Bool] => not (not b) = b`.
const TAKEN_FOR_VARIABLES: [&str; 1] = ["not"];

/// The nodes of the file, each with its parent, in the order of the source.
struct Placed<'f> {
    node: Node<'f>,
    parent: Option<usize>,
    /// The declaration it is in.
    decl: usize,
}

fn place<'f>(node: Node<'f>, parent: Option<usize>, decl: usize, out: &mut Vec<Placed<'f>>) {
    let at = out.len();
    out.push(Placed { node, parent, decl });
    for child in node.children() {
        if let Element::Node(child) = child {
            place(child, Some(at), decl, out);
        }
    }
}

fn first_leaf(node: Node<'_>) -> Option<Leaf<'_>> {
    let mut first = None;
    node.for_each_leaf(&mut |leaf| {
        first.get_or_insert(leaf);
    });
    first
}

impl Program<'_> {
    fn range(&self, node: Node<'_>) -> Range<usize> {
        let tokens = &self.tree.tokens()[node.token_range()];
        match (tokens.first(), tokens.last()) {
            (Some(a), Some(b)) => a.span.start as usize..b.span.end as usize,
            _ => 0..0,
        }
    }

    fn element(&self, element: &Element<'_>) -> Range<usize> {
        match element {
            Element::Node(node) => self.range(*node),
            Element::Leaf(leaf) => leaf.text_range(),
        }
    }

    fn one_line(&self, at: &Range<usize>) -> bool {
        !self.text[at.clone()].contains('\n')
    }

    /// Where `at` is, as `line:column`.
    fn at(&self, at: usize) -> String {
        let before = &self.text[..at];
        let line = before.matches('\n').count() + 1;
        let column = before.rsplit('\n').next().unwrap_or("").chars().count() + 1;
        format!("{line}:{column}")
    }

    fn placed(&self) -> Vec<Placed<'_>> {
        let mut out = Vec::new();
        for (i, decl) in self.tree.decls().enumerate() {
            place(decl, None, i, &mut out);
        }
        out
    }

    /// The names written in `at`.
    fn names(&self, at: &Range<usize>) -> BTreeSet<&str> {
        (self.tree.tokens().iter())
            .filter(|t| at.start <= t.span.start as usize && t.span.end as usize <= at.end)
            .filter(|t| matches!(t.tok, Tok::Lower(_) | Tok::Upper(_)))
            .flat_map(|t| self.text[t.span.range()].split('.'))
            .collect()
    }

    pub fn sites(&self, kind: Kind) -> Vec<Site> {
        match kind {
            Kind::Local => self.locals(false),
            Kind::Shadow => self.locals(true),
            Kind::Brackets => self.brackets(),
            Kind::Curry => self.curried(),
            Kind::Pipe => self.piped(false),
            Kind::DotPipe => self.piped(true),
            Kind::Swap => self.swapped(),
            Kind::Unused => self.unused(),
            Kind::Import => self.imports(),
            Kind::Let => self.lets(),
            Kind::Type => self.types(),
            Kind::Arms => self.arms(),
        }
    }

    /// The text of each declaration with the comments above it, from the end
    /// of the line that the one before ends on to the end of its own.
    fn chunks(&self) -> Vec<(Node<'_>, Range<usize>)> {
        let mut from = 0;
        let mut out = Vec::new();
        for decl in self.tree.decls() {
            let end = self.range(decl).end;
            let to = (self.text[end..].find('\n')).map_or(self.text.len(), |n| end + n + 1);
            out.push((decl, from..to));
            from = to;
        }
        out
    }

    fn locals(&self, shadow: bool) -> Vec<Site> {
        let nodes = self.placed();
        // A name that a call, a type's size or a message gives an argument by
        // is part of what the declaration says to others.
        let mut said: BTreeSet<&str> = BTreeSet::new();
        for p in &nodes {
            if matches!(p.node.kind(), NodeKind::NamedArg | NodeKind::Sizes) {
                said.extend(self.names(&self.range(p.node)));
            }
        }
        // The index doesn't have the variables that `cases` is given.
        for (at, word) in self.text.match_indices("cases ") {
            let given = self.text[at + word.len()..].split_whitespace();
            said.extend(given.map_while(|name| {
                let name = name.trim_end_matches([',', ')']);
                (name != "then" && name.chars().all(char::is_alphanumeric)).then_some(name)
            }));
        }
        let own: Vec<&str> = (self.nav.symbols.iter())
            .filter(|s| s.span.file == self.file)
            .map(|s| &self.text[s.span.range()])
            // A test's or an instance's is all of it.
            .filter(|name| {
                name.starts_with(|c: char| c.is_lowercase())
                    && name.chars().all(char::is_alphanumeric)
            })
            .collect();
        // By where a variable is bound and its name: where that is written, and
        // whether as a pun, `{ name }`.
        let mut uses: BTreeMap<_, Vec<(Range<usize>, bool)>> = BTreeMap::new();
        let mut unsure: BTreeSet<usize> = BTreeSet::new();
        for r in &self.nav.refs {
            let NavTarget::Binder { name, span } = &r.target else {
                continue;
            };
            if span.file != self.file || r.span.file != self.file {
                continue;
            }
            let at = r.span.range();
            // `[decreasing := …]` is written like a name.
            let keyword = (self.tree.tokens().iter())
                .any(|t| t.span.range() == at && !matches!(t.tok, Tok::Lower(_)));
            // A header generalises over a name in a type that means nothing
            // else, so there the name of a definition is the definition.
            let of_types =
                (r.ty.as_ref()).is_some_and(|ty| ty.starts_with("Type") || ty.ends_with("Effects"));
            if self.text.get(at.clone()) != Some(name)
                || r.dot.is_some()
                || keyword
                || shadow && of_types
            {
                unsure.insert(span.range().start);
            }
            let held = uses.entry((span.range().start, name)).or_default();
            held.push((span.range(), false));
            held.push((at, r.pun));
        }
        let mut out = Vec::new();
        for ((start, name), mut held) in uses {
            // A pun is there twice: as the field, and as the variable.
            held.sort_by_key(|(at, pun)| (at.start, !pun));
            held.dedup_by_key(|(at, _)| at.start);
            let written = held
                .iter()
                .all(|(at, _)| self.text.get(at.clone()) == Some(name));
            if !written
                || unsure.contains(&start)
                || said.contains(name.as_str())
                || !name.starts_with(|c: char| c.is_lowercase())
                || TAKEN_FOR_VARIABLES.contains(&name.as_str())
            {
                continue;
            }
            // The names in a type's declaration are its fields'.
            let Some(decl) = (self.tree.decls())
                .filter(|d| matches!(d.kind(), NodeKind::Def | NodeKind::Theorem | NodeKind::Test))
                .map(|d| self.range(d))
                .find(|d| d.contains(&start))
            else {
                continue;
            };
            // The parameters of a function that performs `Partial` are the
            // fields of the type made for its requests.
            let here = self.names(&decl);
            if here.contains("Partial") {
                continue;
            }
            // Bound by being used: a header generalises over a name that means
            // nothing else, which the name of a definition does.
            let around = (nodes.iter())
                .rfind(|p| self.range(p.node).contains(&start))
                .map(|p| p.node.kind());
            let used = matches!(
                around,
                Some(NodeKind::App | NodeKind::Binary | NodeKind::Chain | NodeKind::Arrow)
            );
            // The index has a row's variable in one of its places only.
            if around == Some(NodeKind::Row) || shadow && used {
                continue;
            }
            let fresh = if shadow {
                match own.iter().find(|n| !here.contains(*n)) {
                    Some(name) => name.to_string(),
                    None => continue,
                }
            } else {
                format!("renamed{start}")
            };
            let edits: Vec<_> = (held.iter())
                .map(|(at, pun)| match pun {
                    true => (at.clone(), format!("{name} = {fresh}")),
                    false => (at.clone(), fresh.clone()),
                })
                .collect();
            // Two that take one name in one declaration could meet.
            let holds = match shadow {
                true => vec![decl],
                false => held.into_iter().map(|(at, _)| at).collect(),
            };
            out.push(Site {
                edits,
                holds,
                what: format!("`{name}` at {} renamed to `{fresh}`", self.at(start)),
                renamed: Some((fresh, name.to_string())),
                same_terms: true,
            });
        }
        out
    }

    /// Whether `element` is an expression that can stand in brackets: not an
    /// argument given by name, and nothing that reads its own layout.
    fn expression(&self, element: &Element<'_>) -> bool {
        self.one_line(&self.element(element))
            && match element {
                Element::Leaf(leaf) => matches!(
                    leaf.token().tok,
                    Tok::Lower(_) | Tok::Upper(_) | Tok::Num(_) | Tok::Str(_) | Tok::Char(_)
                ),
                Element::Node(node) => matches!(
                    node.kind(),
                    NodeKind::Paren
                        | NodeKind::Tuple
                        | NodeKind::List
                        | NodeKind::Record
                        | NodeKind::CtorFields
                        | NodeKind::App
                        | NodeKind::FieldAccess
                        | NodeKind::Section
                        | NodeKind::OperatorSection
                        | NodeKind::Binary
                        | NodeKind::Chain
                        | NodeKind::Prefix
                        | NodeKind::Pipe
                        | NodeKind::Lambda
                        | NodeKind::Interpolated
                ),
            }
    }

    fn brackets(&self) -> Vec<Site> {
        let mut out = Vec::new();
        for p in self.placed() {
            let children: Vec<_> = p.node.children().collect();
            let inside: &[Element] = match p.node.kind() {
                NodeKind::App if children.len() > 1 => &children[1..],
                NodeKind::Binary => &children,
                NodeKind::Body => &children,
                _ => continue,
            };
            for element in inside {
                if !self.expression(element) {
                    continue;
                }
                let at = self.element(element);
                let what = format!(
                    "brackets round `{}` at {}",
                    &self.text[at.clone()],
                    self.at(at.start)
                );
                let edits = vec![
                    (at.start..at.start, "(".into()),
                    (at.end..at.end, ")".into()),
                ];
                out.push(Site::within(at, edits, what));
            }
        }
        out
    }

    /// Whether `p` is given its first argument by a pipe, `x |> f y`.
    fn piped_into(&self, p: &Placed<'_>) -> bool {
        self.text[..self.range(p.node).start]
            .trim_end()
            .ends_with("|>")
    }

    /// The declarations that perform something, by the row of their types. A
    /// call in one has terms that follow how it is written: when an argument
    /// that performs is run, and which row is found for a function given or
    /// for the call itself, of those that fit.
    fn performing(nodes: &[Placed<'_>]) -> BTreeSet<usize> {
        (nodes.iter())
            .filter(|p| p.node.kind() == NodeKind::Row)
            .map(|p| p.decl)
            .collect()
    }

    /// Whether the call at `at` is what a `match induct` is on, which is
    /// written `f a b`.
    fn inducted(&self, at: &Range<usize>) -> bool {
        let line = self.text[..at.start].rfind('\n').map_or(0, |n| n + 1);
        self.text[line..at.start].contains("match induct")
    }

    /// Whether `node` is a constructor, or one of `Quot`'s functions, which are
    /// written with their arguments as one is.
    fn constructs(&self, node: &Element<'_>) -> bool {
        let name = &self.text[self.element(node)];
        name.starts_with("Quot.")
            || (name.rsplit('.').next()).is_some_and(|last| last.starts_with(char::is_uppercase))
    }

    /// The last parts of the names of functions with a parameter that has a
    /// default. Given some of its arguments, such a function is a lambda over
    /// the rest.
    fn defaulted(&self, nodes: &[Placed<'_>]) -> BTreeSet<&str> {
        (nodes.iter())
            .filter(|p| p.node.kind() == NodeKind::Default)
            .filter_map(|p| {
                let before = &self.text[..self.range(p.node).start];
                let named = &before[before.rfind("def ")? + "def ".len()..];
                let end = named.find(|c: char| !c.is_alphanumeric() && c != '.' && c != '_')?;
                named[..end].rsplit('.').next()
            })
            .collect()
    }

    /// The parts of an application of positional arguments on one line.
    fn application<'f>(&self, node: Node<'f>) -> Option<Vec<Element<'f>>> {
        let parts: Vec<_> = node.children().collect();
        (node.kind() == NodeKind::App
            && parts.len() > 1
            && parts[1..].iter().all(|e| self.expression(e))
            && self.one_line(&self.range(node)))
        .then_some(parts)
    }

    fn curried(&self) -> Vec<Site> {
        let nodes = self.placed();
        let performing = Self::performing(&nodes);
        let defaulted = self.defaulted(&nodes);
        let mut out = Vec::new();
        for p in &nodes {
            let Some(parts) = self.application(p.node).filter(|parts| parts.len() > 2) else {
                continue;
            };
            if self.piped_into(p)
                || self.inducted(&self.range(p.node))
                || self.constructs(&parts[0])
            {
                continue;
            }
            let whole = self.range(p.node);
            let first = self.element(&parts[1]).end;
            let what = format!(
                "`{}` at {}, its first argument given alone",
                &self.text[whole.clone()],
                self.at(whole.start)
            );
            let edits = vec![
                (whole.start..whole.start, "(".into()),
                (first..first, ")".into()),
            ];
            let name = self.text[self.element(&parts[0])].rsplit('.').next();
            let mut site = Site::within(whole, edits, what);
            site.same_terms =
                !performing.contains(&p.decl) && !name.is_some_and(|name| defaulted.contains(name));
            out.push(site);
        }
        out
    }

    /// Whether `node` holds a lambda, a section or a literal that a type
    /// decides, whose type its place says.
    fn needs_type(&self, node: Node<'_>) -> bool {
        let mut nodes = Vec::new();
        place(node, None, 0, &mut nodes);
        nodes.iter().any(|p| {
            matches!(
                p.node.kind(),
                NodeKind::Lambda | NodeKind::Section | NodeKind::OperatorSection | NodeKind::List
            )
        })
    }

    /// `f a b` as `a |> f b`, or with `dots` `a.f b` as `a |> .f b`.
    fn piped(&self, dots: bool) -> Vec<Site> {
        // A reading is found by the function its statement is written with.
        if self.text.contains("@[reading]") {
            return Vec::new();
        }
        let functions: BTreeMap<usize, bool> = (self.nav.refs.iter())
            .filter(|r| r.span.file == self.file)
            .filter_map(|r| match r.target {
                NavTarget::Symbol(i) if self.nav.symbols[i].kind == "def" => {
                    Some((r.span.range().end, r.dot.is_some()))
                }
                _ => None,
            })
            .collect();
        let nodes = self.placed();
        let performing = Self::performing(&nodes);
        let mut out = Vec::new();
        for p in &nodes {
            let Some(parts) = self.application(p.node) else {
                continue;
            };
            if self.piped_into(p)
                || self.inducted(&self.range(p.node))
                || self.constructs(&parts[0])
            {
                continue;
            }
            let head = self.element(&parts[0]);
            let whole = self.range(p.node);
            let Some(method) = functions.get(&head.end) else {
                continue;
            };
            let (first, rest, call) = if dots {
                let Element::Node(access) = &parts[0] else {
                    continue;
                };
                let Some(receiver) = access.children().next().filter(|e| self.expression(e)) else {
                    continue;
                };
                if access.kind() != NodeKind::FieldAccess || !method {
                    continue;
                }
                let receiver = self.element(&receiver);
                let call = &self.text[receiver.end..head.end];
                // `.Name` is no section, and `.a.f b` is one, whole.
                if call[1..].starts_with(char::is_uppercase)
                    || self.text[receiver.clone()].starts_with('.')
                {
                    continue;
                }
                (receiver, head.end..whole.end, call)
            } else {
                // A name, perhaps qualified: `List.map`.
                let name = &self.text[head.clone()];
                if *method
                    || !name
                        .chars()
                        .all(|c| c.is_alphanumeric() || c == '.' || c == '_')
                {
                    continue;
                }
                // What is piped in is read before the function, so with no
                // type known for it: these need one.
                if matches!(
                    parts[1],
                    Element::Node(n) if self.needs_type(n)
                ) {
                    continue;
                }
                let first = self.element(&parts[1]);
                let given = &self.text[first.clone()];
                // A type without its arguments is no expression by itself.
                let data = (self.nav.refs.iter())
                    .filter(|r| r.span.file == self.file && r.span.range() == first)
                    .any(|r| {
                        matches!(r.target, NavTarget::Symbol(i)
                            if self.nav.symbols[i].kind == "data")
                    });
                if data || given.starts_with("by") || given.starts_with("arithmetic") {
                    continue;
                }
                // What a function given after it may perform, and the nickname
                // of the result's type that a `.f` after the call looks in,
                // aren't found through a pipe.
                let function = (parts[2..].iter()).any(|e| {
                    functions.contains_key(&self.element(e).end)
                        || matches!(e, Element::Node(n) if self.needs_type(*n))
                });
                let looked_in = (p.parent.and_then(|at| nodes[at].parent))
                    .is_some_and(|at| nodes[at].node.kind() == NodeKind::FieldAccess);
                if function && performing.contains(&p.decl) || looked_in {
                    continue;
                }
                // A function given as an argument may perform less than the
                // parameter's type says; one piped in may not.
                let performs = (self.nav.refs.iter())
                    .filter(|r| r.span.file == self.file && r.span.range() == first)
                    .filter_map(|r| r.ty.as_ref())
                    .any(|ty| ty.contains('→') && ty.contains('{'));
                if performs {
                    continue;
                }
                (first.clone(), first.end..whole.end, name)
            };
            let constructing = self.text[first.clone()].contains(char::is_uppercase);
            let new = format!("(({}) |> {call}{})", &self.text[first], &self.text[rest]);
            let what = format!(
                "`{}` at {} written `{new}`",
                &self.text[whole.clone()],
                self.at(whole.start)
            );
            // The term of a constructor's value keeps the type found for it if
            // its place says none yet: `(Some 3: Option Nat)`.
            let typed = !dots && constructing;
            let mut site = Site::within(whole.clone(), vec![(whole, new)], what);
            site.same_terms = !performing.contains(&p.decl) && !typed;
            out.push(site);
        }
        out
    }

    fn swapped(&self) -> Vec<Site> {
        let chunks = self.chunks();
        let moves = |node: Node| {
            !matches!(
                node.kind(),
                NodeKind::Namespace | NodeKind::Import | NodeKind::Error
            )
        };
        (chunks.windows(2))
            .filter(|pair| moves(pair[0].0) && moves(pair[1].0))
            .filter(|pair| self.text[pair[1].1.clone()].ends_with('\n'))
            .map(|pair| {
                let (a, b) = (pair[0].1.clone(), pair[1].1.clone());
                let new = format!("\n{}\n{}", &self.text[b.clone()], &self.text[a.clone()]);
                let what = format!(
                    "the declarations at {} and {} swapped",
                    self.at(self.range(pair[0].0).start),
                    self.at(self.range(pair[1].0).start)
                );
                Site::within(a.start..b.end, vec![(a.start..b.end, new)], what)
            })
            .collect()
    }

    fn unused(&self) -> Vec<Site> {
        (self.chunks().into_iter())
            .filter(|(node, chunk)| {
                !matches!(node.kind(), NodeKind::Namespace | NodeKind::Import)
                    && self.text[chunk.clone()].ends_with('\n')
            })
            .map(|(_, chunk)| {
                let at = chunk.end;
                // It uses no name, which would be a use of an import.
                let new = format!("\ndef unused{at}: () := ()\n\n");
                let what = format!("a definition nothing uses added at {}", self.at(at));
                Site::within(at..at, vec![(at..at, new)], what)
            })
            .collect()
    }

    fn imports(&self) -> Vec<Site> {
        let mut out = Vec::new();
        for decl in self.tree.decls() {
            let at = self.range(decl);
            if decl.kind() != NodeKind::Import || !self.one_line(&at) {
                continue;
            }
            let text = &self.text[at.clone()];
            let Some((path, items)) = (text.strip_suffix(')')).and_then(|t| t.split_once('('))
            else {
                continue;
            };
            let Some((first, rest)) = items.split_once(',').filter(|_| !items.contains(".."))
            else {
                continue;
            };
            let new = format!("{path}({first})\n{path}({})", rest.trim());
            let what = format!("`{text}` written as two");
            out.push(Site::within(at.clone(), vec![(at, new)], what));
        }
        out
    }

    fn lets(&self) -> Vec<Site> {
        let mut proved: BTreeSet<&str> = BTreeSet::new();
        for decl in self.tree.decls() {
            if decl.kind() == NodeKind::Theorem {
                proved.extend(self.names(&self.range(decl)));
            }
        }
        let nodes = self.placed();
        let mut out = Vec::new();
        for (decl, node) in self.tree.decls().enumerate() {
            let within = || nodes.iter().filter(move |p| p.decl == decl);
            let whole = self.range(node);
            let declared = (self.nav.symbols.iter())
                .find(|s| s.span.file == self.file && whole.contains(&s.span.range().start));
            if node.kind() != NodeKind::Def
                || within().any(|p| matches!(p.node.kind(), NodeKind::Row | NodeKind::Decreasing))
                || declared.is_none_or(|s| {
                    let name = &self.text[s.span.range()];
                    proved.contains(name.rsplit('.').next().unwrap_or(name))
                })
            {
                continue;
            }
            for p in within().filter(|p| p.node.kind() == NodeKind::Body) {
                let body = p.node.children().find_map(|e| match e {
                    Element::Node(node) => Some(node),
                    Element::Leaf(_) => None,
                });
                let Some((body, parts)) =
                    body.and_then(|body| Some((body, self.application(body)?)))
                else {
                    continue;
                };
                let body = self.range(body);
                for part in &parts[1..] {
                    // Nothing whose type only its place says.
                    let Element::Node(argument) = part else {
                        continue;
                    };
                    let call = match argument.kind() {
                        NodeKind::App => Some(*argument),
                        NodeKind::Paren => argument.children().find_map(|e| match e {
                            Element::Node(n) if n.kind() == NodeKind::App => Some(n),
                            _ => None,
                        }),
                        _ => None,
                    };
                    if !(call.and_then(|call| call.children().next()))
                        .is_some_and(|head| !self.constructs(&head))
                        || self.needs_type(*argument)
                    {
                        continue;
                    }
                    let at = self.element(part);
                    let name = format!("bound{}", at.start);
                    let argument = self.text[at.clone()].to_string();
                    let what = format!("`{argument}` at {} bound first", self.at(at.start));
                    let edits = vec![
                        (
                            body.start..body.start,
                            format!("(let {name} := {argument}; "),
                        ),
                        (at, name),
                        (body.end..body.end, ")".to_string()),
                    ];
                    out.push(Site::within(body.clone(), edits, what));
                }
            }
        }
        out
    }

    fn types(&self) -> Vec<Site> {
        let nodes = self.placed();
        let named = (nodes.iter()).any(|p| p.node.kind() == NodeKind::NamedArg);
        let mut out = Vec::new();
        for p in &nodes {
            if p.node.kind() != NodeKind::Let {
                continue;
            }
            let parts: Vec<_> = p.node.children().collect();
            let Some(name) = parts.iter().position(|e| match e {
                Element::Leaf(leaf) => matches!(leaf.token().tok, Tok::Lower(_)),
                Element::Node(_) => false,
            }) else {
                continue;
            };
            let after = parts.get(name + 1);
            if !matches!(after, Some(Element::Leaf(l)) if l.token().tok == Tok::ColonEq) {
                continue;
            }
            let at = self.element(&parts[name]);
            let ty = (self.nav.refs.iter())
                .filter(|r| r.span.file == self.file && r.span.range() == at)
                .find_map(|r| r.ty.as_ref());
            // What the compiler can't write is no type to write. The type of
            // something performed isn't the variable's; `!=` in a type is the
            // proposition; a lambda or section may have lost the type its
            // parameter was given; a helper that performs `Partial` may call
            // its definition only without a type; and a function's type
            // doesn't name its parameters, which a call by name needs.
            let Some(ty) = ty.filter(|ty| {
                !ty.contains(['_', '…', '%', '\n', '?'])
                    && !ty.contains("(.")
                    && !ty.contains("=>")
                    && !ty.contains("Partial")
                    && !ty.starts_with('{')
                    && !ty.contains("!=")
                    && !(named && ty.contains('→'))
            }) else {
                continue;
            };
            let what = format!(
                "`{}` at {} given its type, `{ty}`",
                &self.text[at.clone()],
                self.at(at.start)
            );
            out.push(Site::within(
                at.clone(),
                vec![(at.end..at.end, format!(": {ty}"))],
                what,
            ));
        }
        out
    }

    /// The constructor that an arm's first pattern is of, if it has no
    /// condition.
    fn constructor(&self, arm: Node<'_>) -> Option<&str> {
        let parts: Vec<_> = arm.children().collect();
        if parts
            .iter()
            .any(|e| matches!(e, Element::Node(n) if n.kind() == NodeKind::Guard))
        {
            return None;
        }
        let first = parts.iter().find(|e| match e {
            Element::Leaf(leaf) => leaf.token().tok != Tok::Pipe,
            Element::Node(_) => true,
        })?;
        let leaf = match first {
            Element::Leaf(leaf) => *leaf,
            Element::Node(node)
                if matches!(
                    node.kind(),
                    NodeKind::PatternCtor | NodeKind::PatternCtorFields
                ) =>
            {
                first_leaf(*node)?
            }
            Element::Node(_) => return None,
        };
        let name = &self.text[leaf.text_range()];
        matches!(leaf.token().tok, Tok::Upper(_)).then(|| name.rsplit('.').next().unwrap_or(name))
    }

    fn arms(&self) -> Vec<Site> {
        let nodes = self.placed();
        // An arm's equation is called by its number, and `f.induct` takes the
        // cases in the order of the arms.
        let numbered = (self.text.match_indices(".eq"))
            .any(|(i, _)| self.text[i + 3..].starts_with(|c: char| c.is_ascii_digit()));
        if numbered || self.text.contains("induct") {
            return Vec::new();
        }
        let mut out = Vec::new();
        let column = |at: usize| at - self.text[..at].rfind('\n').map_or(0, |n| n + 1);
        for pair in nodes_by_parent(&nodes, NodeKind::Arm).windows(2) {
            let ((pa, a), (pb, b)) = (pair[0], pair[1]);
            if pa != pb {
                continue;
            }
            let (Some(ca), Some(cb)) = (self.constructor(a), self.constructor(b)) else {
                continue;
            };
            let (at, bt) = (self.range(a), self.range(b));
            let between = &self.text[at.end..bt.start];
            if ca == cb || column(at.start) != column(bt.start) || !between.trim().is_empty() {
                continue;
            }
            let what = format!(
                "the arms `{ca}` and `{cb}` at {} swapped",
                self.at(at.start)
            );
            let edits = vec![
                (at.clone(), self.text[bt.clone()].to_string()),
                (bt.clone(), self.text[at.clone()].to_string()),
            ];
            out.push(Site::within(at.start..bt.end, edits, what));
        }
        out
    }
}

/// The nodes of `kind`, those of one parent together, in order.
fn nodes_by_parent<'f>(nodes: &[Placed<'f>], kind: NodeKind) -> Vec<(Option<usize>, Node<'f>)> {
    let mut out: Vec<_> = (nodes.iter())
        .filter(|p| p.node.kind() == kind)
        .map(|p| (p.parent, p.node))
        .collect();
    out.sort_by_key(|(parent, _)| *parent);
    out
}
