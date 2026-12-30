//! The cases a `match` leaves out, as arms to paste (SW-1027).
//!
//! The case tree has a `Tree::Missing` node for each constructor no arm
//! matches. [`annotate`] writes into each the pattern row it stands for,
//! from the splits above it; the checker, which alone knows whether the
//! constructor can be there (docs/proposals/indexed-families.md §7.3),
//! reports the ones that can as `E-NONEXHAUSTIVE` errors of one case each,
//! and [`merge`] folds the errors of one `match` into one that lists every
//! case.

use stitchwort_core::collections::{HashMap, HashSet};

use num_bigint::BigUint;
use stitchwort_core::globals::Data;
use stitchwort_core::pretty::{Declaration, NameScope};
use stitchwort_core::registry::{Builtin, Registry};
use stitchwort_core::value::{Head, Value, force, proof_field};
use stitchwort_core::{DataId, Term};
use stitchwort_syntax::{Diagnostic, MissingCases, Span};

use std::rc::Rc;

use crate::{Elaborator, Result, Tree};

/// One case no arm matches, in a `Tree::Missing`.
#[derive(Clone, Debug, Default)]
pub(crate) struct Arm {
    /// The patterns of the arm that would cover it, one per scrutinee.
    pub pattern: String,
    /// The constructor taken at each split above it.
    pub order: Vec<usize>,
    /// Whether it is certainly missing: no index or other column can make
    /// it impossible, so the compiler reports it without checking.
    pub definite: bool,
    /// The condition of a guarded arm this case is reached through when it
    /// fails, if any: that arm covers nothing.
    pub guard: Option<GuardAt>,
    /// For the numbers or texts no arm matches: what the message says after
    /// `no arm matches `, which says more than a pattern `_`.
    pub other_words: Option<String>,
    /// For a case of texts no arm matches: what kind of values they are,
    /// `"text"` or `"character list"`, which the note names.
    pub texts: Option<&'static str>,
    /// For a case of numbers or texts: the level of the column, shown as `_`
    /// in the row (what a split looked at there is what the arms list, not
    /// what is missing).
    pub gap_level: Option<usize>,
    /// For the characters of a number case that are the elements of a
    /// list: how many elements come before them, so that the message
    /// speaks of the list.
    pub char_in_list: Option<usize>,
    /// Where every arm still matching here has a part of a text pattern
    /// (docs/proposals/text-patterns.md §4.4): those text patterns' spans. A
    /// case missing among them is a text no arm lists, which
    /// [`Elaborator::compile`] reports as one once it knows them all.
    pub text_gap: Vec<Span>,
}

impl Arm {
    /// The case of the numbers a number case has no arm for, which `what`
    /// describes (the words after `no arm matches `).
    pub(crate) fn other_numbers(what: String, level: usize) -> Arm {
        Arm {
            definite: true,
            gap_level: Some(level),
            other_words: Some(what),
            ..Arm::default()
        }
    }

    /// The case of the texts (or character lists) no arm matches, which
    /// `what` describes.
    pub(crate) fn other_texts(what: String, kind: &'static str, level: usize) -> Arm {
        Arm {
            definite: true,
            other_words: Some(what),
            texts: Some(kind),
            gap_level: Some(level),
            ..Arm::default()
        }
    }

    /// The error for this case alone, at the `match` at `span`.
    pub(crate) fn diagnostic(&self, span: Span) -> Diagnostic {
        let message = self.other_words.as_ref().map(|what| {
            // In a row of several patterns (or inside a constructor) the
            // gap is only in the case that row stands for.
            let row = unmarked(&self.pattern);
            let what = self.in_list_terms(what);
            if row == "_" || row.is_empty() {
                what
            } else {
                format!("{what}, in the case `{row}`")
            }
        });
        let mut d = match &message {
            Some(what) if let Some(kind) = self.texts => {
                in_words(span, what.clone()).with_note(format!(
                    "text patterns can't list every {kind}: add an arm with a variable or \
                     `_` in that position, such as a last arm `| _ => …`"
                ))
            }
            Some(what) => number_diagnostic(span, what.clone()),
            None => return diagnostic(span, vec![(self.order.clone(), self.pattern.clone())]),
        };
        // The case as an arm, so that [`fold`] lists it with the constructors
        // a `match` leaves out beside it; alone, the message above stays.
        d.detail_mut().missing = Some(MissingCases {
            order: vec![self.order.clone()],
            patterns: vec![unmarked(&self.pattern)],
            fills: vec![self.pattern.clone()],
        });
        d
    }

    /// `what`, which lists the characters no arm matches, said of a list
    /// whose element they are.
    fn in_list_terms(&self, what: &str) -> String {
        const WHAT: &str = "characters other than";
        let (Some(before), Some(listed)) = (self.char_in_list, what.strip_prefix(WHAT)) else {
            return what.to_string();
        };
        match before {
            0 => format!("lists starting with a character other than{listed}"),
            n => format!(
                "lists whose character number {} is other than{listed}",
                n + 1
            ),
        }
    }

    /// The case left when the guarded arm whose condition is at `guard`
    /// fails and no row follows it.
    pub(crate) fn through_guard(guard: &stitchwort_syntax::ast::Guard) -> Arm {
        // With an `if` of the user's own as well, the label is at the `if`.
        let at = match guard.repeats.first() {
            Some(repeat) if guard.span == repeat.later.span => GuardAt {
                span: repeat.later.span,
                repeated: Some(repeat.later.text.clone()),
            },
            _ => GuardAt {
                span: guard.span,
                repeated: None,
            },
        };
        Arm {
            definite: true,
            guard: Some(at),
            ..Arm::default()
        }
    }
}

/// Where a guarded arm's condition is, for the label saying the arm covers
/// nothing: the user's `if`, or the name written again that made the
/// condition (docs/proposals/equality-patterns.md §4.4).
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct GuardAt {
    pub span: Span,
    /// The name an arm with no `if` of its own repeats.
    pub repeated: Option<String>,
}

impl GuardAt {
    pub(crate) fn label(&self, d: Diagnostic) -> Diagnostic {
        match &self.repeated {
            None => d.with_label(self.span, "this arm has a condition, so it covers nothing"),
            Some(x) => d.with_label(
                self.span,
                format!("this arm repeats `{x}`, which compares, so it covers nothing"),
            ),
        }
    }

    /// The note after the labels of `guards`.
    pub(crate) fn note(guards: &[GuardAt]) -> &'static str {
        if guards.iter().all(|g| g.repeated.is_some()) {
            "an arm that writes a name twice covers no case for sure: add an arm with each name \
             written once for these values"
        } else if guards.iter().any(|g| g.repeated.is_some()) {
            "an arm with `if`, or that writes a name twice, covers no case for sure: add an arm \
             without either for these values"
        } else {
            "an arm with `if` covers no case for sure: add an arm without `if` for these values"
        }
    }
}

impl Arm {
    pub(crate) fn definite() -> Arm {
        Arm {
            definite: true,
            ..Arm::default()
        }
    }
}

/// What a column holds in a branch of the tree.
enum Shape {
    /// Constructor `c` of `d`, its fields bound at levels from `base`.
    Ctor {
        d: DataId,
        c: usize,
        base: usize,
    },
    Num(BigUint),
    /// A `Fin` above the numbers written: constructor `c` of `d`, `FSucc`,
    /// `count` times around `_`.
    Above {
        d: DataId,
        c: usize,
        count: usize,
    },
}

/// The error for a missing case that isn't a pattern to list, such as
/// "numbers other than 0 and 1", in the words `what`.
pub(crate) fn in_words(span: Span, what: String) -> Diagnostic {
    let message = format!("missing case: no arm matches {what}");
    Diagnostic::error("E-NONEXHAUSTIVE", message)
        .with_label(span, ONE_ARM_MISSING)
        .with_missing_words(what, true)
}

/// The label where one arm is missing: the message says which.
const ONE_ARM_MISSING: &str = "an arm is missing here";

fn number_diagnostic(span: Span, what: String) -> Diagnostic {
    in_words(span, what).with_note("add an arm with a variable or `_` in that position")
}

/// The error for the cases `cases` (each with its place in the tree): one
/// message for all, and the `missing` data for the index.
pub(crate) fn diagnostic(span: Span, cases: Vec<(Vec<usize>, String)>) -> Diagnostic {
    let mut d = Diagnostic::error("E-NONEXHAUSTIVE", "").with_label(span, "");
    d.detail_mut().missing = Some(MissingCases::default());
    describe(&mut d, cases);
    d
}

/// Sets `d`'s message, label and `missing` to list `cases`: sorted in tree
/// order, each once. A few are named in the message, whose `try:` line has
/// the arms to paste; more ([`MissingCases::NAMED`]) are arms in a note, the
/// first [`MissingCases::CAP`] of them. `d` has no such note yet. A case's
/// text is its [`MissingCases::fills`] form, with the field names marked.
fn describe(d: &mut Diagnostic, mut cases: Vec<(Vec<usize>, String)>) {
    cases.sort();
    let mut seen = HashSet::default();
    cases.retain(|(_, p)| seen.insert(p.clone()));
    let missing = MissingCases {
        order: cases.iter().map(|(o, _)| o.clone()).collect(),
        patterns: cases.iter().map(|(_, p)| unmarked(p)).collect(),
        fills: cases.into_iter().map(|(_, p)| p).collect(),
    };
    let count = missing.patterns.len();
    let what = if count <= MissingCases::NAMED {
        let named: Vec<String> = missing.patterns.iter().map(|p| format!("`{p}`")).collect();
        crate::scope::or_list(&named)
    } else {
        format!("{count} patterns")
    };
    let (cases, label) = match count {
        1 => ("missing case", ONE_ARM_MISSING),
        _ => ("missing cases", "arms are missing here"),
    };
    d.message = format!("{cases}: no arm matches {what}");
    if let Some(first) = d.labels.first_mut() {
        first.message = label.to_string();
    }
    if count > MissingCases::NAMED {
        let mut note = "the missing arms:".to_string();
        for p in missing.shown() {
            note.push_str(&format!("\n| {p} => ?"));
        }
        if missing.more() > 0 {
            note.push_str(&format!("\nand {} more", missing.more()));
        }
        d.add_note_at(0, note);
    }
    d.detail_mut().missing = Some(missing);
    d.detail_mut().missing_words = Some(stitchwort_syntax::MissingWords {
        what,
        own_words: false,
    });
}

/// Folds the `E-NONEXHAUSTIVE` errors that list missing cases and are for
/// the same `match` (the same span) into one, the first's, listing them
/// all. They are the failed branches of one case: the error `f` returned
/// and the ones it left in `branch_errors` from index `start`.
pub(crate) fn merge<T>(cx: &crate::check::Ctx, start: usize, result: Result<T>) -> Result<T> {
    match result {
        Err(first) => Err(merge_errors(cx, start, first)),
        ok => ok,
    }
}

/// [`merge`] of an error: out of line, as a `match`'s arms stand on the
/// frame of its caller.
#[inline(never)]
fn merge_errors(cx: &crate::check::Ctx, start: usize, first: Diagnostic) -> Diagnostic {
    let mut all = vec![first];
    {
        let mut extra = cx.e.attempt.branch_errors.borrow_mut();
        let at = start.min(extra.len());
        all.extend(extra.drain(at..));
    }
    let mut kept = fold(all).into_iter();
    let first = kept.next().expect("the error returned");
    cx.e.attempt.branch_errors.borrow_mut().extend(kept);
    first
}

/// Whether `d` is `∧` or `∃`, whose proofs patterns write as tuples.
fn proof_pair(reg: &Registry, d: DataId) -> bool {
    reg.is_data(Builtin::And, d) || reg.is_data(Builtin::Exists, d)
}

/// The hole for a field called `name`: `‹name›` when that is a name the
/// editor can bind a variable to (not a generated one), else `_`.
fn hole(name: &str) -> String {
    let usable = name.starts_with(|c: char| c.is_lowercase())
        && name.chars().all(|c| c.is_alphanumeric() || c == '_');
    if usable {
        format!("‹{name}›")
    } else {
        "_".to_string()
    }
}

/// `text` with each field name marker (`‹name›`) written as `_`.
fn unmarked(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut skipping = false;
    for c in text.chars() {
        match c {
            '‹' => {
                skipping = true;
                out.push('_');
            }
            '›' => skipping = false,
            _ if !skipping => out.push(c),
            _ => {}
        }
    }
    out
}

/// Whether `d` lists missing cases.
pub(crate) fn listed(d: &Diagnostic) -> bool {
    d.code == "E-NONEXHAUSTIVE" && d.missing_data().is_some()
}

/// `all`, with the errors that list missing cases and are for the same
/// `match` (the same span) made one, at the first's place, listing them
/// all.
pub(crate) fn fold(all: Vec<Diagnostic>) -> Vec<Diagnostic> {
    let mut kept: Vec<Diagnostic> = Vec::new();
    let mut cases: Vec<Vec<(Vec<usize>, String)>> = Vec::new();
    let mut joined: Vec<bool> = Vec::new();
    for d in all {
        let own = |d: &Diagnostic| -> Vec<(Vec<usize>, String)> {
            let m = d.missing_data().expect("listed");
            m.order
                .iter()
                .cloned()
                .zip(m.fills.iter().cloned())
                .collect()
        };
        let slot = if listed(&d) {
            kept.iter()
                .position(|k| listed(k) && k.primary_span() == d.primary_span())
        } else {
            None
        };
        match slot {
            Some(i) => {
                cases[i].extend(own(&d));
                joined[i] = true;
            }
            None => {
                joined.push(false);
                cases.push(if listed(&d) { own(&d) } else { Vec::new() });
                kept.push(d);
            }
        }
    }
    for ((d, cs), joined) in kept.iter_mut().zip(cases).zip(joined) {
        // One that took none in is left as it is: it may have been worded
        // for the construct it is in (`in_context`).
        if joined {
            if cs.len() > 1 {
                // The note names one constructor.
                d.notes.clear();
            }
            describe(d, cs);
        }
    }
    kept
}

/// Whether each constructor of `data` is a case of any value of it.
fn has_patterns(data: &Data) -> bool {
    data.indices().is_empty()
        && !data.ctors().is_empty()
        && data.sort() != stitchwort_core::Sort::Prop
}

impl Elaborator {
    /// The patterns that split a value of data type `d`, one per
    /// constructor, in the form of [`MissingCases::fills`]: a list as `[]`
    /// and `[_, .._]`, a pair as `(_, _)`, a field with a declared name as
    /// `‹name›`. Constructors are written as they resolve at the current
    /// spot ([`Elaborator::ctor_written`]). `None` for an indexed family
    /// (some constructors may not fit) and for a proposition.
    pub fn constructor_patterns(&self, d: DataId) -> Option<Vec<String>> {
        let g = &self.ev();
        let reg = g.env.registry();
        let data = g.data(d);
        if !has_patterns(data) {
            return None;
        }
        let non_empty = reg.loaded_data(Builtin::NonEmptyList) == Some(d);
        let mut out = Vec::new();
        for (c, ctor) in data.ctors().iter().enumerate() {
            let here = Some((d, c));
            let fields: Vec<usize> = (0..ctor.fields.len())
                .filter(|&i| !ctor.implicit.get(i).copied().unwrap_or(false))
                .collect();
            out.push(if reg.ctor(Builtin::Nil) == here {
                "[]".to_string()
            } else if (non_empty || reg.ctor(Builtin::Cons) == here) && fields.len() == 2 {
                "[_, .._]".to_string()
            } else if reg.ctor(Builtin::MkPair) == here && fields.len() == 2 {
                "(_, _)".to_string()
            } else if reg.ctor(Builtin::UnitValue) == here {
                "()".to_string()
            } else {
                let mut text = self.ctor_written(d, c);
                for i in fields {
                    text.push(' ');
                    text.push_str(&hole(&ctor.fields[i].0));
                }
                text
            });
        }
        Some(out)
    }

    /// How many cases a split of a variable of type `ty` has, for the
    /// editor's menu: 0 where a split has no use. That is a type with no
    /// [`Elaborator::constructor_patterns`], a computation, whose
    /// constructors programs don't write, and a number of the library's in
    /// one constructor with proofs about it (`Char`, `Float`, `Byte`).
    /// `None` if the type isn't known, or takes too much to work out.
    pub(crate) fn split_cases(&self, ty: &Value) -> Option<u32> {
        let g = &self.ev();
        let d = match force(g, ty.clone()).ok()? {
            Value::Data(d, _) => d,
            Value::Neutral(Head::Meta(_), _) => return None,
            _ => return Some(0),
        };
        let data = g.data(d);
        let computation = g.env.registry().loaded_data(Builtin::Comp) == Some(d);
        if !has_patterns(data) || computation || self.is_library_number(d) {
            return Some(0);
        }
        u32::try_from(data.ctors().len()).ok()
    }

    fn is_library_number(&self, d: DataId) -> bool {
        let g = &self.ev();
        let data = g.data(d);
        let reg = g.env.registry();
        let [ctor] = data.ctors() else {
            return false;
        };
        let [(_, number), proofs @ ..] = &ctor.fields[..] else {
            return false;
        };
        let Term::Data(number, _) = number.strip_loc() else {
            return false;
        };
        !proofs.is_empty()
            && [Builtin::Nat, Builtin::Int]
                .map(|n| reg.loaded_data(n))
                .contains(&Some(*number))
            && (1..ctor.fields.len()).all(|k| proof_field(g, d, 0, k))
            && data.span().file.index() < self.std_file_count()
    }

    /// Constructor `c` of `d` written with its type, if its short name
    /// resolves here to something else (a second constructor of that name,
    /// or one of this file's own hiding it): the spelling that means it.
    /// `None` where the short name means it, or means nothing yet (a type
    /// not in scope is printed as before).
    pub(crate) fn ctor_qualified(&self, d: DataId, c: usize) -> Option<String> {
        self.scope
            .while_printing(|| self.ctor_qualified_lookup(d, c))
    }

    fn ctor_qualified_lookup(&self, d: DataId, c: usize) -> Option<String> {
        let short = self.ev().data(d).ctors()[c].name.to_string();
        match self.resolve_any(&short) {
            crate::scope::Resolved::Missing => self.new_type_renamed(d),
            crate::scope::Resolved::Found {
                global: crate::Global::Ctor(d2, c2),
                rest,
                ..
            } if (d2, c2) == (d, c) && rest.is_empty() => None,
            // A `new` type's name, which means its constructor in a value.
            crate::scope::Resolved::Ambiguous(keys, _) if self.new_type_pair(&keys) => None,
            _ => Some(self.ctor_written(d, c)).filter(|w| *w != short),
        }
    }

    /// Constructor `c` of `d` as a pattern here can write it: its short
    /// name when that means it (`S` after `import Sf.Nat (Nat, S)`, or the
    /// prelude's own), else qualified by its type (`Nat.Succ`, or the type's
    /// full key), so that a program's own type that shares a name with
    /// another one is not confused with it.
    pub(crate) fn ctor_written(&self, d: DataId, c: usize) -> String {
        self.scope.while_printing(|| self.ctor_written_lookup(d, c))
    }

    /// The name this file imports the `new` type `d` under, if that isn't its
    /// own (`import Counts (Voter as Elector)`): its constructor's too.
    fn new_type_renamed(&self, d: DataId) -> Option<String> {
        if !self.ev().data(d).new_type() {
            return None;
        }
        self.aliases(&self.data_key(d)).into_iter().find(|alias| {
            matches!(self.resolve_any(alias), crate::scope::Resolved::Found {
                global: crate::Global::Data(found), rest, ..
            } if found == d && rest.is_empty())
        })
    }

    /// Constructor `c` of `d` in a message about it: the name this file has for
    /// a `new` type (its own still finds the constructor), else its short name,
    /// with its type where that means something else here.
    pub(crate) fn ctor_told(&self, d: DataId, c: usize) -> String {
        (self.scope.while_printing(|| self.new_type_renamed(d)))
            .or_else(|| self.ctor_qualified(d, c))
            .unwrap_or_else(|| self.ev().data(d).ctors()[c].name.to_string())
    }

    /// The type `d` or the definition `id` in a message about it: by the name
    /// this file imports it under, if that is another one (`import Counts
    /// (double as twice)`), else its declared name.
    pub(crate) fn declared_told(&self, declaration: Declaration) -> String {
        let declared = match declaration {
            Declaration::Data(d) => self.ev().data(d).name().to_string(),
            Declaration::Def(id) => self.ev().def(id).name().to_string(),
        };
        self.renamed_here(declaration).unwrap_or(declared)
    }

    /// The other name this file imports `declaration` under, if it has one.
    pub(crate) fn renamed_here(&self, declaration: Declaration) -> Option<String> {
        let full = NameScope::full_name(self, declaration);
        self.scope.while_printing(|| {
            (self.aliases(&full).into_iter())
                .find(|alias| NameScope::names(self, alias, declaration))
        })
    }

    fn ctor_written_lookup(&self, d: DataId, c: usize) -> String {
        if let Some(renamed) = self.new_type_renamed(d) {
            return renamed;
        }
        let g = &self.ev();
        let short = g.data(d).ctors()[c].name.to_string();
        let data_short = g.data(d).name().to_string();
        let full = format!(
            "{}.{short}",
            NameScope::full_name(self, Declaration::Data(d))
        );
        for candidate in [short.clone(), format!("{data_short}.{short}"), full] {
            if let crate::scope::Resolved::Found {
                global: crate::Global::Ctor(d2, c2),
                rest,
                ..
            } = self.resolve_any(&candidate)
                && (d2, c2) == (d, c)
                && rest.is_empty()
            {
                return candidate;
            }
        }
        short
    }

    /// Writes into each `Tree::Missing` the pattern row it stands for.
    /// `root` is the levels of the columns the tree splits.
    pub(crate) fn annotate(&self, tree: &mut Tree, root: &[usize]) {
        let mut shapes = HashMap::default();
        self.annotate_in(tree, root, &mut shapes, &mut Vec::new());
    }

    fn annotate_in(
        &self,
        tree: &mut Tree,
        root: &[usize],
        shapes: &mut HashMap<usize, Shape>,
        path: &mut Vec<usize>,
    ) {
        match tree {
            Tree::Leaf { .. } | Tree::Absurd { .. } => {}
            Tree::Guard { otherwise, .. } => self.annotate_in(otherwise, root, shapes, path),
            Tree::Missing { arm, .. } => {
                arm.char_in_list = self.char_list_position(arm.gap_level, shapes);
                let hidden = self.hide_gap(arm.gap_level, shapes);
                arm.pattern = (root.iter())
                    .map(|&level| self.show_column(level, shapes, false))
                    .collect::<Vec<_>>()
                    .join(", ");
                arm.order = path.clone();
                shapes.extend(hidden);
            }
            Tree::Case {
                level,
                data,
                branches,
                depth,
                ..
            } => {
                for (c, (_, subtree)) in branches.iter_mut().enumerate() {
                    // What the siblings bound at these levels is gone.
                    shapes.retain(|l, _| *l < *depth);
                    shapes.insert(
                        *level,
                        Shape::Ctor {
                            d: *data,
                            c,
                            base: *depth,
                        },
                    );
                    path.push(c);
                    self.annotate_in(subtree, root, shapes, path);
                    path.pop();
                }
                shapes.retain(|l, _| *l < *depth);
                shapes.remove(level);
            }
            Tree::NumCase {
                level,
                arms,
                default,
                ..
            } => {
                // The numbers' arms come in order and the default last, so
                // that the row for the numbers no arm lists is listed after
                // the rows it would otherwise cover.
                let defaulted = arms.len();
                for (i, (n, subtree)) in arms.iter_mut().enumerate() {
                    shapes.insert(*level, Shape::Num(n.clone()));
                    path.push(i);
                    self.annotate_in(subtree, root, shapes, path);
                    path.pop();
                }
                shapes.remove(level);
                path.push(defaulted);
                self.annotate_in(default, root, shapes, path);
                path.pop();
            }
            // A number is shown as one, as for a `Nat`.
            Tree::FinNumbers { numbers, .. } => {
                let numbers = Rc::make_mut(numbers);
                let (level, depth) = (numbers.level, numbers.depth);
                for (n, subtree) in numbers.arms.iter_mut() {
                    shapes.retain(|l, _| *l < depth);
                    shapes.insert(level, Shape::Num(n.clone()));
                    self.annotate_in(subtree, root, shapes, path);
                }
                // The rows with a variable: at the first number no arm has,
                // and above the largest.
                let gap = (0u32..)
                    .map(BigUint::from)
                    .find(|n| !numbers.arms.contains_key(n))
                    .expect("some number has no arm");
                let largest = numbers.arms.keys().next_back().expect("a number pattern");
                let above = Shape::Above {
                    d: numbers.fin,
                    c: numbers.succ_ctor,
                    count: usize::try_from(largest + 1u32).unwrap_or(usize::MAX),
                };
                for (subtree, shape) in [
                    (numbers.zero.as_mut(), Shape::Num(gap)),
                    (numbers.rest.as_mut(), above),
                ] {
                    if let Some(subtree) = subtree {
                        shapes.retain(|l, _| *l < depth);
                        shapes.insert(level, shape);
                        self.annotate_in(subtree, root, shapes, path);
                    }
                }
                shapes.retain(|l, _| *l < depth);
                shapes.remove(&level);
            }
        }
    }

    /// If the number column at `level` is the code of a character that is an
    /// element of a list, how many elements come before it.
    fn char_list_position(
        &self,
        level: Option<usize>,
        shapes: &HashMap<usize, Shape>,
    ) -> Option<usize> {
        let reg = self.ev().env.registry();
        let level = level?;
        let cons = |wanted: &dyn Fn(usize) -> bool| {
            shapes.iter().find_map(|(l, shape)| match shape {
                Shape::Ctor { d, c, base }
                    if reg.ctor(Builtin::Cons) == Some((*d, *c)) && wanted(*base) =>
                {
                    Some((*l, *base))
                }
                _ => None,
            })
        };
        let wrapper = shapes.iter().find_map(|(l, shape)| match shape {
            Shape::Ctor { d, c, base }
                if *base == level && reg.ctor(Builtin::MkChar) == Some((*d, *c)) =>
            {
                Some(*l)
            }
            _ => None,
        })?;
        let (mut at, _) = cons(&|base| base == wrapper)?;
        let mut before = 0;
        while let Some((above, _)) = cons(&|base| base + 1 == at) {
            before += 1;
            at = above;
        }
        Some(before)
    }

    /// Takes out of `shapes` what the column at `level` has been split into,
    /// so that it shows as `_`: its own shape, and a `Char` or a `Byte`
    /// around it (its code, or value, is the column a character's or a
    /// byte's numbers are in). Returns them.
    fn hide_gap(
        &self,
        level: Option<usize>,
        shapes: &mut HashMap<usize, Shape>,
    ) -> Vec<(usize, Shape)> {
        let Some(level) = level else {
            return Vec::new();
        };
        let mk_char = self.ev().env.registry().ctor(Builtin::MkChar);
        let byte = self.ev().env.registry().loaded_data(Builtin::Byte);
        let wrapper = shapes.iter().find_map(|(l, shape)| match shape {
            Shape::Ctor { d, c, base }
                if *base == level && (mk_char == Some((*d, *c)) || byte == Some(*d)) =>
            {
                Some(*l)
            }
            _ => None,
        });
        [Some(level), wrapper]
            .into_iter()
            .flatten()
            .filter_map(|l| shapes.remove(&l).map(|shape| (l, shape)))
            .collect()
    }

    /// The pattern for the value at `level`: `_` where no split looked at
    /// it. `atom` when it is an argument, so a constructor with arguments
    /// is in parentheses.
    fn show_column(&self, level: usize, shapes: &HashMap<usize, Shape>, atom: bool) -> String {
        let g = &self.ev();
        let reg = &g.env.registry();
        let (d, c, base) = match shapes.get(&level) {
            None => return "_".to_string(),
            Some(Shape::Num(n)) => return n.to_string(),
            Some(Shape::Above { d, c, count }) => {
                let succ = &g.data(*d).ctors()[*c].name;
                let mut text = "_".to_string();
                for i in 0..*count {
                    text = match i {
                        0 => format!("{succ} {text}"),
                        _ => format!("{succ} ({text})"),
                    };
                }
                return if atom && *count > 0 {
                    format!("({text})")
                } else {
                    text
                };
            }
            Some(Shape::Ctor { d, c, base }) => (*d, *c, *base),
        };
        let ctor = &g.data(d).ctors()[c];
        // The fields a pattern writes: the explicit ones.
        let fields: Vec<usize> = (0..ctor.fields.len())
            .filter(|&i| !ctor.implicit.get(i).copied().unwrap_or(false))
            .map(|i| base + i)
            .collect();
        let shown = |l: usize| self.show_column(l, shapes, true);
        let here = Some((d, c));
        // A `Vec` is matched with list patterns too (`[]`, `[x, ..rest]`).
        let vec = reg.loaded_data(Builtin::Vec);
        let is_nil = |d: DataId, c: usize| {
            reg.ctor(Builtin::Nil) == Some((d, c)) || (vec == Some(d) && c == 0)
        };
        let is_cons = |d: DataId, c: usize| {
            reg.ctor(Builtin::Cons) == Some((d, c)) || (vec == Some(d) && c == 1)
        };
        if is_nil(d, c) {
            return "[]".to_string();
        }
        // A `Char` is a character pattern or `_`, never its `MkChar` cell.
        if reg.ctor(Builtin::MkChar) == here && !fields.is_empty() {
            return match shapes.get(&fields[0]) {
                Some(Shape::Num(n)) => (u32::try_from(n).ok().and_then(char::from_u32))
                    .map_or_else(
                        || "_".to_string(),
                        |ch| format!("'{}'", crate::escape_char(ch)),
                    ),
                _ => "_".to_string(),
            };
        }
        // A `Byte` is a number pattern or `_`, never its record's cell,
        // wherever it sits (a list, a tuple, a field, an argument). Only
        // one whose value was split by constructor patterns and isn't a
        // whole number (`{ value = Succ (Succ _), .. }`) is shown as the
        // record pattern that says so, below.
        if reg.loaded_data(Builtin::Byte) == Some(d) {
            match fields.first().map(|value| (shapes.get(value), value)) {
                Some((Some(Shape::Num(n)), _)) => return n.to_string(),
                Some((Some(Shape::Ctor { .. }), value)) => {
                    if let Some(n) = self.known_nat(*value, shapes) {
                        return n.to_string();
                    }
                }
                _ => return "_".to_string(),
            }
        }
        // A text is shown as a literal when every character is known, and
        // as `_` when not: a case a text pattern's characters leave out is
        // still a text to the reader, not a list cell.
        if reg.ctor(Builtin::MkText) == here && fields.len() == 1 {
            return match self.known_text(fields[0], shapes) {
                Some(text) => crate::quoted_text(&text),
                None => "_".to_string(),
            };
        }
        // A `NonEmptyList` is matched with list patterns (`[x, ..rest]`), so
        // it's shown as one: its head, then its tail's elements.
        let non_empty = reg.loaded_data(Builtin::NonEmptyList) == Some(d);
        if (non_empty || is_cons(d, c)) && fields.len() == 2 {
            // `[a, b, ..]`: the elements down to the end, which is `[]`, or
            // a tail nothing looked at.
            let mut items = vec![self.show_column(fields[0], shapes, false)];
            let mut tail = fields[1];
            loop {
                match shapes.get(&tail) {
                    Some(Shape::Ctor { d, c, base }) if is_cons(*d, *c) => {
                        let ctor = &g.data(*d).ctors()[*c];
                        let explicit: Vec<usize> = (0..ctor.fields.len())
                            .filter(|&i| !ctor.implicit.get(i).copied().unwrap_or(false))
                            .map(|i| base + i)
                            .collect();
                        if explicit.len() != 2 {
                            break;
                        }
                        items.push(self.show_column(explicit[0], shapes, false));
                        tail = explicit[1];
                    }
                    Some(Shape::Ctor { d, c, .. }) if is_nil(*d, *c) => {
                        return format!("[{}]", items.join(", "));
                    }
                    _ => break,
                }
            }
            return format!("[{}, .._]", items.join(", "));
        }
        if reg.ctor(Builtin::MkPair) == here && fields.len() == 2 {
            // Three or more nest to the right: `(a, b, c)`.
            let mut items = vec![self.show_column(fields[0], shapes, false)];
            let mut rest = fields[1];
            loop {
                match shapes.get(&rest) {
                    Some(Shape::Ctor { d, c, base })
                        if reg.ctor(Builtin::MkPair) == Some((*d, *c)) =>
                    {
                        let ctor = &g.data(*d).ctors()[*c];
                        let explicit: Vec<usize> = (0..ctor.fields.len())
                            .filter(|&i| !ctor.implicit.get(i).copied().unwrap_or(false))
                            .map(|i| base + i)
                            .collect();
                        if explicit.len() != 2 {
                            break;
                        }
                        items.push(self.show_column(explicit[0], shapes, false));
                        rest = explicit[1];
                    }
                    _ => break,
                }
            }
            items.push(self.show_column(rest, shapes, false));
            return format!("({})", items.join(", "));
        }
        // A proof of `∧` or `∃` is a tuple, as a pattern writes it: `Both a
        // (Witness x p)` is `(a, x, p)`, the chain running down the last
        // part (docs/proposals/proof-tuples.md).
        if proof_pair(reg, d) && fields.len() == 2 {
            let mut items = vec![self.show_column(fields[0], shapes, false)];
            let mut rest = fields[1];
            while let Some(Shape::Ctor { d, c, base }) = shapes.get(&rest)
                && proof_pair(reg, *d)
            {
                let ctor = &g.data(*d).ctors()[*c];
                let explicit: Vec<usize> = (0..ctor.fields.len())
                    .filter(|&i| !ctor.implicit.get(i).copied().unwrap_or(false))
                    .map(|i| base + i)
                    .collect();
                if explicit.len() != 2 {
                    break;
                }
                items.push(self.show_column(explicit[0], shapes, false));
                rest = explicit[1];
            }
            items.push(self.show_column(rest, shapes, false));
            return format!("({})", items.join(", "));
        }
        if reg.ctor(Builtin::UnitValue) == here {
            return "()".to_string();
        }
        // A record is the record pattern that names the fields a split
        // looked at, `{ kind = 2, .. }`, and `_` when none was: its
        // constructor has no name a pattern can write. (A `new` type's has:
        // it is written as a constructor, below.)
        let data = g.data(d);
        if data.record() && !data.new_type() {
            let named: Vec<String> = (0..ctor.fields.len())
                .filter(|&i| !ctor.implicit.get(i).copied().unwrap_or(false))
                .filter_map(|i| {
                    let field = self.show_column(base + i, shapes, false);
                    (field != "_").then(|| format!("{} = {field}", ctor.fields[i].0))
                })
                .collect();
            if named.is_empty() {
                return "_".to_string();
            }
            let rest = if named.len() == fields.len() {
                ""
            } else {
                ", .."
            };
            let text = format!("{{ {}{rest} }}", named.join(", "));
            // As an argument it is in brackets: braces straight after a
            // constructor declared with braces would name that one's fields.
            return if atom { format!("({text})") } else { text };
        }
        let args: Vec<String> = (0..ctor.fields.len())
            .filter(|&i| !ctor.implicit.get(i).copied().unwrap_or(false))
            .map(|i| {
                let arg = shown(base + i);
                if arg == "_" {
                    hole(&ctor.fields[i].0)
                } else {
                    arg
                }
            })
            .collect();
        let written = self.ctor_written(d, c);
        if args.is_empty() {
            return written;
        }
        let text = format!("{written} {}", args.join(" "));
        if atom { format!("({text})") } else { text }
    }

    /// The number at `level`, if the splits above fixed all of it by `Zero`
    /// and `Succ` patterns.
    fn known_nat(&self, mut level: usize, shapes: &HashMap<usize, Shape>) -> Option<BigUint> {
        let reg = self.ev().env.registry();
        let mut n = BigUint::from(0u32);
        loop {
            match shapes.get(&level)? {
                Shape::Num(m) => return Some(n + m),
                Shape::Ctor { d, c, .. } if reg.ctor(Builtin::Zero) == Some((*d, *c)) => {
                    return Some(n);
                }
                Shape::Ctor { d, c, base } if reg.ctor(Builtin::Succ) == Some((*d, *c)) => {
                    n += 1u32;
                    level = *base;
                }
                _ => return None,
            }
        }
    }

    /// The characters of the list at `level`, if the splits above fixed
    /// each of them and its end.
    fn known_text(&self, mut level: usize, shapes: &HashMap<usize, Shape>) -> Option<String> {
        let reg = self.ev().env.registry();
        let mut text = String::new();
        loop {
            match shapes.get(&level)? {
                Shape::Ctor { d, c, .. } if reg.ctor(Builtin::Nil) == Some((*d, *c)) => {
                    return Some(text);
                }
                Shape::Ctor { d, c, base } if reg.ctor(Builtin::Cons) == Some((*d, *c)) => {
                    let Shape::Ctor { d, c, base: code } = shapes.get(base)? else {
                        return None;
                    };
                    if reg.ctor(Builtin::MkChar) != Some((*d, *c)) {
                        return None;
                    }
                    let Shape::Num(n) = shapes.get(code)? else {
                        return None;
                    };
                    text.push(char::from_u32(u32::try_from(n).ok()?)?);
                    level = base + 1;
                }
                _ => return None,
            }
        }
    }
}

/// The error for the cases of `tree` that are certainly missing, if any.
pub(crate) fn definite(tree: &Tree, span: Span) -> Option<Diagnostic> {
    /// The first number case in the tree: it is reported alone, as it was
    /// when coverage met it.
    fn numbers<'t>(tree: &'t Tree<'_>) -> Option<&'t Arm> {
        match tree {
            Tree::Leaf { .. } | Tree::Absurd { .. } => None,
            Tree::Guard { otherwise, .. } => numbers(otherwise),
            Tree::Missing { arm, .. } => arm.other_words.as_ref().map(|_| arm),
            Tree::Case { branches, .. } => branches.iter().find_map(|(_, t)| numbers(t)),
            // A default that is itself missing names every number the arms
            // leave out ("other than 0 and 1"); an arm's own nested gap
            // ("other than 5") would hide that.
            Tree::NumCase { arms, default, .. } => match &**default {
                Tree::Missing { arm, .. } if arm.other_words.is_some() => Some(arm),
                _ => (arms.iter())
                    .find_map(|(_, t)| numbers(t))
                    .or_else(|| numbers(default)),
            },
            Tree::FinNumbers { numbers: fin, .. } => fin.subtrees().find_map(numbers),
        }
    }
    /// The certainly missing cases, with whether any is not a gap among
    /// numbers.
    fn collect(
        tree: &Tree,
        out: &mut Vec<(Vec<usize>, String)>,
        guards: &mut Vec<GuardAt>,
        other: &mut bool,
    ) {
        match tree {
            Tree::Leaf { .. } | Tree::Absurd { .. } => {}
            Tree::Guard { otherwise, .. } => collect(otherwise, out, guards, other),
            Tree::Missing { arm, .. } => {
                if arm.definite {
                    out.push((arm.order.clone(), arm.pattern.clone()));
                    guards.extend(arm.guard.clone());
                    *other |= arm.other_words.is_none();
                }
            }
            Tree::Case { branches, .. } => branches
                .iter()
                .for_each(|(_, t)| collect(t, out, guards, other)),
            Tree::NumCase { arms, default, .. } => {
                arms.iter()
                    .for_each(|(_, t)| collect(t, out, guards, other));
                collect(default, out, guards, other);
            }
            Tree::FinNumbers { numbers, .. } => numbers
                .subtrees()
                .for_each(|t| collect(t, out, guards, other)),
        }
    }
    let mut cases = Vec::new();
    let mut guards = Vec::new();
    let mut other = false;
    collect(tree, &mut cases, &mut guards, &mut other);
    // Gaps among numbers alone are reported in their own words; beside a
    // constructor left out they are listed with it, so neither hides the
    // other.
    if !other && let Some(arm) = numbers(tree) {
        return Some(arm.diagnostic(span));
    }
    if cases.is_empty() {
        return None;
    }
    let mut d = diagnostic(span, cases);
    guards.dedup();
    if !guards.is_empty() {
        for guard in &guards {
            d = guard.label(d);
        }
        d = d.with_note(GuardAt::note(&guards));
    }
    Some(d)
}
