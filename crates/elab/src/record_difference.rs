//! For a type mismatch: the fields in which two records differ, where the
//! two sides name them by the functions that make them.
//!
//! `newJob after` and `other => Jobs.table.add (meant other)` are two names
//! for a reader to look up. Applied to the same arguments and unfolded, call
//! by call, until the two are calls of one function or both records, they
//! are `{ id, done = False, after }` and `{ id, done = False, after =
//! other.id }`, and the note says that they differ in `after`, and how.
//!
//! It only words an error: it solves nothing, its steps are not the
//! declaration's, and running out of them says nothing.

use stitchwort_core::globals::Data;
use stitchwort_core::pretty;
use stitchwort_core::value::{
    Elim, Head, Spine, apply_icit, conv, force_solved, is_call_field, is_folded, next_parameter,
    unfold_folded, unfold_once,
};
use stitchwort_core::{Ev, Icit, Limits, Name, ProofMark, ResourceError, Sort, Value};

use crate::Elaborator;
use crate::check::Ctx;

/// The most evaluation steps looking for the fields may take.
const STEPS: u64 = 1_000_000;

/// The most steps comparing one pair may take. Two calls that differ are
/// compared by all that they compute to, which can be far more than the
/// records in them: past this they are taken to differ, and looked into.
const PAIR_STEPS: u64 = 20_000;

/// The most pairs of values looked at.
const PAIRS: usize = 200;

/// How deep the pairs may nest.
const DEPTH: usize = 40;

/// The most calls unfolded, one after another, on each side of a pair.
const UNFOLDED: usize = 8;

/// The most fields named, and the most characters of a field's value shown.
const FIELDS: usize = 3;
const FIELD_SHOWN: usize = 80;

/// The note, if what first differs in `expected` and `found` is two records
/// that at least one side doesn't show.
pub(crate) fn note(cx: &Ctx, expected: &Value, found: &Value) -> Option<String> {
    if cx.e.only_tested() || cx.e.decl.known_arms.failure_undone() {
        return None;
    }
    let g = cx.g();
    let limits = Limits {
        work: STEPS,
        ..cx.e.options.limits
    };
    let budget = &g.machine.budget;
    let words = stitchwort_core::budget::read_words();
    let look = || {
        let mut search = Search {
            e: cx.e,
            g: &g,
            names: cx.shown_names(false),
            given: cx.level(),
            pairs: PAIRS,
        };
        let differ = budget.limited_words(words, || search.differ(expected, found, false, 0));
        let differ = differ.ok()???;
        Some(search.said(&differ))
    };
    crate::known_arms::uncounted_note(cx.e, || {
        let said = budget.aside(limits, look);
        if said.is_none() {
            crate::undo::recovered(cx);
        }
        said
    })
}

/// Two records of one type that differ.
struct Differ {
    record: Name,
    /// Each field that differs, `at.hour` for a field of a field, with its
    /// expected and found values.
    fields: Vec<(String, Value, Value)>,
}

struct Search<'g> {
    e: &'g Elaborator,
    g: &'g Ev<'g>,
    /// What is in scope, by level, then the arguments the functions
    /// compared were given, from level `given` on.
    names: Vec<Name>,
    given: usize,
    pairs: usize,
}

type Found = Result<Option<Differ>, ResourceError>;

impl Search<'_> {
    /// The records in which `x` and `y` first differ, from the outside in
    /// and left to right. `unfolded` says whether a call was unfolded on
    /// the way here: until then the message shows the records themselves.
    ///
    /// Depth: at most [`DEPTH`].
    fn differ(&mut self, x: &Value, y: &Value, unfolded: bool, depth: usize) -> Found {
        if self.pairs == 0 || depth == DEPTH {
            return Ok(None);
        }
        self.pairs -= 1;
        if self.same(x, y)? {
            return Ok(None);
        }
        let xs = self.unfoldings(x)?;
        let ys = self.unfoldings(y)?;
        // The fewest unfoldings first: two calls of one function say more
        // than what they come to.
        for total in 0..xs.len() + ys.len() - 1 {
            for (i, x) in xs.iter().enumerate().take(total + 1) {
                let Some(y) = ys.get(total - i) else { continue };
                let unfolded = unfolded || total > 0;
                if let Some(found) = self.differ_as_they_are(x, y, unfolded, depth)? {
                    return Ok(Some(found));
                }
                // Two calls of one function that the message shows: it
                // shows their arguments, which is where they differ.
                if !unfolded && parts(x, y).is_some() {
                    return Ok(None);
                }
            }
        }
        Ok(None)
    }

    /// Whether `x` and `y` are equal, as far as [`PAIR_STEPS`] can tell.
    fn same(&self, x: &Value, y: &Value) -> Result<bool, ResourceError> {
        let mut steps = PAIR_STEPS;
        let level = self.names.len();
        let same = (self.g.machine.budget).limited(&mut steps, || conv(self.g, level, x, y))?;
        Ok(same.unwrap_or(false))
    }

    /// Whether either is an unknown not worked out: no mistake to name, as
    /// it would have been solved had the rest agreed.
    fn unknown(&self, x: &Value, y: &Value) -> Result<bool, ResourceError> {
        let open = |v: &Value| {
            Ok(matches!(
                force_solved(self.g, v.clone())?,
                Value::Neutral(Head::Meta(_), _)
            ))
        };
        Ok(open(x)? || open(y)?)
    }

    /// `value`, then what each call in turn unfolds to.
    fn unfoldings(&self, value: &Value) -> Result<Vec<Value>, ResourceError> {
        let mut all = vec![force_solved(self.g, value.clone())?];
        while all.len() <= UNFOLDED {
            let last = &all[all.len() - 1];
            let next = match last {
                Value::Call(id, spine, _) => unfold_once(self.g, *id, spine.clone())?,
                _ if is_folded(self.g, last) => match unfold_folded(self.g, last)? {
                    Some(next) => next,
                    None => break,
                },
                _ => break,
            };
            all.push(force_solved(self.g, next)?);
        }
        Ok(all)
    }

    /// [`Search::differ`] for two values as they are, neither unfolded.
    fn differ_as_they_are(&mut self, x: &Value, y: &Value, unfolded: bool, depth: usize) -> Found {
        // An interface's dictionary is not a value the reader made: a type
        // that differs in one has a note of its own (`data_auto.rs`).
        if matches!(x, Value::Ctor(d, ..) if self.e.is_interface(*d)) {
            return Ok(None);
        }
        if let (Value::Ctor(d, c, xs), Value::Ctor(e, k, ys)) = (x, y)
            && d == e
            && c == k
            && xs.len() == ys.len()
            && unfolded
            && has_named_fields(self.g.data(*d))
        {
            let record = self.g.data(*d).name().clone();
            let mut fields = Vec::new();
            self.fields("", x, y, &mut fields, depth)?;
            return Ok((!fields.is_empty()).then_some(Differ { record, fields }));
        }
        if let Some(parts) = parts(x, y) {
            for (p, q, icit) in parts {
                if !self.unknown(&p, &q)? && !self.same(&p, &q)? {
                    // What follows an argument the compiler filled in, a
                    // type, is of another type on each side.
                    return match icit {
                        Icit::Explicit => self.differ(&p, &q, unfolded, depth + 1),
                        _ => Ok(None),
                    };
                }
            }
            return Ok(None);
        }
        match (x, y) {
            (Value::Pi(name, i, a, b, mark), Value::Pi(_, j, c, d, _)) if i == j => {
                if !self.same(a, c)? {
                    return self.differ(a, c, unfolded, depth + 1);
                }
                let argument = self.give(name, *mark);
                let (b, d) = (
                    b.apply(self.g, argument.clone())?,
                    d.apply(self.g, argument)?,
                );
                let found = self.differ(&b, &d, unfolded, depth + 1)?;
                self.take_back(found)
            }
            _ => {
                let (Some(p), Some(q)) = (parameter(self.g, x), parameter(self.g, y)) else {
                    return Ok(None);
                };
                let named = |p: &Parameter| p.written && &*p.name != "_";
                let name = if named(&p) || !named(&q) { &p } else { &q };
                let argument = self.give(&name.name, p.mark);
                let fx = apply_icit(self.g, x.clone(), argument.clone(), p.icit)?;
                let fy = apply_icit(self.g, y.clone(), argument, q.icit)?;
                let unfolded = unfolded || !p.written || !q.written;
                let found = self.differ(&fx, &fy, unfolded, depth + 1)?;
                self.take_back(found)
            }
        }
    }

    /// A new variable, named `name` or like it.
    fn give(&mut self, name: &Name, mark: ProofMark) -> Value {
        let base: &str = match &**name {
            name if name.starts_with(['_', '%']) => "x",
            name => name,
        };
        let taken = |name: &str| self.names.iter().any(|n| &**n == name);
        let fresh = std::iter::once(base.to_string())
            .chain((2..).map(|k| format!("{base}{k}")))
            .find(|name| !taken(name))
            .expect("one of endlessly many names is free");
        self.names.push(fresh.as_str().into());
        Value::var_marked(self.names.len() - 1, mark)
    }

    /// Forgets the last variable given, unless `found` may mention it.
    fn take_back(&mut self, found: Option<Differ>) -> Found {
        if found.is_none() {
            self.names.pop();
        }
        Ok(found)
    }

    /// The fields in which the records `x` and `y` differ, into `out`, each
    /// under `path`. A field that holds a record on both sides is said by
    /// the fields of that.
    ///
    /// Depth: at most [`DEPTH`].
    fn fields(
        &mut self,
        path: &str,
        x: &Value,
        y: &Value,
        out: &mut Vec<(String, Value, Value)>,
        depth: usize,
    ) -> Result<(), ResourceError> {
        let (Value::Ctor(d, c, xs), Value::Ctor(_, _, ys)) = (x, y) else {
            return Ok(());
        };
        let ctor = &self.g.data(*d).ctors()[*c];
        for (i, (p, q)) in xs.iter().zip(ys.iter()).enumerate() {
            if ctor.field_erased.get(i) == Some(&true) || self.unknown(p, q)? || self.same(p, q)? {
                continue;
            }
            let path = match path {
                "" => ctor.fields[i].0.to_string(),
                path => format!("{path}.{}", ctor.fields[i].0),
            };
            let last = |all: Vec<Value>| all.into_iter().next_back();
            let inside = match (last(self.unfoldings(p)?), last(self.unfoldings(q)?)) {
                (Some(p @ Value::Ctor(a, m, _)), Some(q @ Value::Ctor(b, n, _)))
                    if a == b && m == n && depth < DEPTH && has_named_fields(self.g.data(a)) =>
                {
                    let before = out.len();
                    self.fields(&path, &p, &q, out, depth + 1)?;
                    out.len() > before
                }
                _ => false,
            };
            if !inside {
                out.push((path, p.clone(), q.clone()));
            }
        }
        Ok(())
    }

    /// The note for `differ`.
    fn said(&self, differ: &Differ) -> String {
        let show = |value: &Value| pretty::value_for_message_in(self.g, self.e, &self.names, value);
        let mut shown = Vec::new();
        for (path, expected, found) in differ.fields.iter().take(FIELDS) {
            let (expected, found) = (show(expected), show(found));
            let short = [&expected, &found]
                .iter()
                .all(|s| s.chars().count() <= FIELD_SHOWN && **s != "…");
            shown.push((
                path,
                (short && expected != found).then_some((expected, found)),
            ));
        }
        let record = &differ.record;
        let mut said = match shown.as_slice() {
            [(path, None)] => format!("these make two `{record}`s that differ in `{path}`"),
            [(path, Some((expected, found)))] => format!(
                "these make two `{record}`s that differ in `{path}`: `{found}` here, but \
                 `{expected}` is expected"
            ),
            several => {
                let mut said = format!("these make two `{record}`s that differ in:");
                for (path, values) in several {
                    said.push_str(&match values {
                        Some((expected, found)) => {
                            format!("\n  `{path}`: `{found}` here, but `{expected}` is expected")
                        }
                        None => format!("\n  `{path}`"),
                    });
                }
                if differ.fields.len() > several.len() {
                    let more = differ.fields.len() - several.len();
                    let s = if more == 1 { "" } else { "s" };
                    said.push_str(&format!("\n  and {more} more field{s}"));
                }
                said
            }
        };
        // A name the reader's code may not have where the error is.
        let level = self.names.len();
        let shown =
            || (differ.fields.iter().zip(&shown)).filter(|(_, (_, values))| values.is_some());
        let mentions = |at: usize| {
            shown().any(|((_, expected, found), _)| {
                [expected, found].iter().any(|value| {
                    stitchwort_core::value::quote_as_written_shown(self.g, level, value)
                        .is_ok_and(|term| term.mentions(level - 1 - at))
                })
            })
        };
        let given: Vec<String> = (self.given..level)
            .filter(|&at| mentions(at))
            .map(|at| format!("`{}`", self.names[at]))
            .collect();
        match given.as_slice() {
            [] => {}
            [one] => said.push_str(&format!(" ({one} is the function's argument)")),
            [firsts @ .., last] => said.push_str(&format!(
                " ({} and {last} are the functions' arguments)",
                firsts.join(", ")
            )),
        }
        said
    }
}

/// Whether a value of `data` is read by its fields' names: a record of data,
/// not a pair or a `new` type.
fn has_named_fields(data: &Data) -> bool {
    data.record() && !data.new_type() && data.sort() != Sort::Prop
}

/// The parts of `x` and `y` in turn, if they are the same but for those: two
/// calls of one function, two types, two equations, two constructors.
fn parts(x: &Value, y: &Value) -> Option<Vec<(Value, Value, Icit)>> {
    let explicit = |xs: &[Value], ys: &[Value]| {
        (xs.iter().zip(ys))
            .map(|(p, q)| (p.clone(), q.clone(), Icit::Explicit))
            .collect()
    };
    match (x, y) {
        (Value::Call(f, xs, _), Value::Call(h, ys, _)) if f == h => arguments(xs, ys),
        (Value::Neutral(f, xs), Value::Neutral(h, ys)) if f == h && !matches!(f, Head::Meta(_)) => {
            arguments(xs, ys)
        }
        (Value::Data(d, xs), Value::Data(e, ys)) if d == e && xs.len() == ys.len() => {
            Some(explicit(xs, ys))
        }
        (Value::Ctor(d, c, xs), Value::Ctor(e, k, ys))
            if d == e && c == k && xs.len() == ys.len() =>
        {
            Some(explicit(xs, ys))
        }
        (Value::Eq(t, a, b), Value::Eq(u, c, d)) => Some(vec![
            ((**t).clone(), (**u).clone(), Icit::Implicit),
            ((**a).clone(), (**c).clone(), Icit::Explicit),
            ((**b).clone(), (**d).clone(), Icit::Explicit),
        ]),
        _ => None,
    }
}

/// The arguments of two calls of one function, in pairs, if they have the
/// same number and nothing but arguments.
fn arguments(xs: &Spine, ys: &Spine) -> Option<Vec<(Value, Value, Icit)>> {
    if xs.len() != ys.len() || is_call_field(xs) || is_call_field(ys) {
        return None;
    }
    (xs.iter().zip(ys.iter()))
        .map(|pair| match pair {
            (Elim::App(p, i), Elim::App(q, _)) => Some((p.clone(), q.clone(), *i)),
            _ => None,
        })
        .collect()
}

/// The next parameter of a function.
struct Parameter {
    name: Name,
    icit: Icit,
    mark: ProofMark,
    /// Whether the function is a lambda, whose body a message shows, not a
    /// definition given too few arguments.
    written: bool,
}

fn parameter(g: &Ev, value: &Value) -> Option<Parameter> {
    if let Value::Lam(name, icit, _, mark) = value {
        return Some(Parameter {
            name: name.clone(),
            icit: *icit,
            mark: *mark,
            written: true,
        });
    }
    let (icit, mark) = next_parameter(g, value)?;
    let Value::Neutral(Head::Def(id), spine) = value else {
        return None;
    };
    let name = match g.def(*id).body()?.peel_lams(spine.len()) {
        stitchwort_core::Term::Lam(name, ..) => name.clone(),
        _ => "x".into(),
    };
    Some(Parameter {
        name,
        icit,
        mark,
        written: false,
    })
}
