//! Readings (docs/proposals/bool-as-proposition.md §5, §6, §6.8): what
//! proposition a test (a `Bool` expression) decides, so a fact about it,
//! `e = True` or `e = False`, can be taken apart, built and used as that
//! proposition.
//!
//! A reading is an ordinary theorem `e = True ↔ P` or `e = False ↔ P`,
//! marked `@[reading]`, where `e` is a function applied to the theorem's
//! parameters, each once. It is filed under its polarity and the test's
//! head (the function; `&&` and `||`, which are two shapes of
//! `Bool.ifThenElse`, count as heads of their own), at most one per key,
//! and only in the module that declares the head: the library loads files
//! by the names a program mentions and a pattern mentions no reading, so a
//! reading anywhere else could be missing from a run that needs it, and the
//! check cache, which keys a unit on the units it uses, could miss a change
//! to it.
//!
//! The reader works one layer at a time: a constructor pattern, a
//! constructor or `.read` asks for the reading of the one test under it,
//! and the reading's parts are test facts again, read when something asks.
//! A test whose head has no reading is unfolded a step at a time (never
//! through `opaque`, which doesn't unfold), up to [`UNFOLD_LIMIT`] steps.
//!
//! A test is read by its function as written, so the reader evaluates with
//! calls kept folded ([`folded`]) and, with gluing off, where a fact's type
//! value has its calls unfolded already, starts from the type as written
//! ([`as_written`]): a variable's declared type, an annotation, a
//! parameter's type, the definition's own type. The same reading is found
//! either way.
//!
//! Nothing here is trusted: what the elaborator writes is
//! `Iff.forward (r args) h` or `Iff.backward (r args) p`, which the kernel
//! checks.

use std::rc::Rc;
use stitchwort_core::ProofMark;

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Elim, Head, Spine, apply, conv, force, force_solved, unfold_once};
use stitchwort_core::{DataId, DefId, Ev, Icit, Sort, Term, Value};
use stitchwort_syntax::ast::{self, BinOp, Decl, Expr};
use stitchwort_syntax::{Diagnostic, Span};

use crate::check::{Ctx, Result};
use crate::{Elaborator, error};

/// How many times the reader unfolds a test whose head has no reading
/// before calling it a leaf.
const UNFOLD_LIMIT: usize = 8;

/// The head of a reading's test.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TestHead {
    Def(DefId),
    /// `a && b`: `Bool.ifThenElse a (_ => b) (_ => False)`.
    And,
    /// `a || b`: `Bool.ifThenElse a (_ => True) (_ => b)`.
    Or,
}

/// A `@[reading]` theorem, filed by the theorem.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ReadingInfo {
    /// `true` for `e = True ↔ P`, `false` for `e = False ↔ P`.
    pub polarity: bool,
    pub head: TestHead,
    /// For each of the theorem's parameters, in order, which of the test's
    /// arguments it is (for `&&` and `||`: 0 the left side, 1 the right).
    pub slots: Rc<[usize]>,
    /// The test's arguments, in order, that are a bare row `{e}` fixed to
    /// pure rather than a parameter: the empty row and its divergence,
    /// `Total`. A test fact's test is a `Bool`, so a function whose result
    /// is `{e} Bool` is only ever read there. A test with a row that isn't
    /// pure doesn't fit.
    pub pure_rows: Rc<[usize]>,
}

impl ReadingInfo {
    /// How many arguments the reading's test passes its function.
    fn arity(&self) -> usize {
        self.slots.len() + self.pure_rows.len()
    }

    /// Whether a test of this reading's head with `args` fits it.
    fn fits(&self, g: &Ev, args: &[Value]) -> Result<bool> {
        if args.len() != self.arity() {
            return Ok(false);
        }
        for &k in self.pure_rows.iter() {
            let arg = force(g, args[k].clone())?;
            if !matches!(arg, Value::Ctor(d, c, ref fields) if fields.is_empty() && is_pure_row(g, d, c))
            {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// A reading found for a test, in the caller's context: one reading, or
/// for a pattern or a constructor, the readings of what each reads as in
/// turn while that is a test fact again (§6.4).
#[derive(Clone)]
pub(crate) struct Found {
    /// Each reading applied, outermost first.
    steps: Vec<Step>,
    /// What the last one reads as.
    pub prop: Value,
}

/// One reading applied to a test.
#[derive(Clone)]
struct Step {
    via: Via,
    /// What it reads as.
    prop: Value,
}

/// What a step reads a test fact through.
#[derive(Clone)]
enum Via {
    /// A `@[reading]` theorem.
    Reading {
        theorem: DefId,
        /// `r args`.
        proof: Term,
        /// The test fact, as the reading states it.
        fact: Value,
    },
    /// A decision `d: Decidable p` that doesn't compute, whose test fact
    /// `d.holds = True` reads as `p` and `d.holds = False` as `¬p` (§5.4,
    /// step 2).
    Decision {
        polarity: bool,
        /// `p`.
        prop: Term,
        /// `d`.
        decision: Term,
    },
}

/// What the reader found for a test.
pub(crate) enum Read {
    Found(Found),
    /// The test's function has a reading in this module that failed to
    /// check, with no stand-in to file.
    Pending(Pending),
    /// No reading, after unfolding what could be: the test's head when it
    /// is a function (for the note on `@[reading]`).
    Leaf(Option<DefId>),
}

/// `f` with calls kept folded (glued evaluation,
/// docs/proposals/folded-calls.md), whatever the session's switch says: a
/// test's reading is picked by its function as written, which a call
/// unfolded at once has lost (`inRange lo x hi` would be `lo <= x && x <=
/// hi`, read as `∧`). Values made here may hold calls; an unglued reader
/// unfolds them as it meets them.
fn folded<T>(g: &Ev, f: impl FnOnce() -> Result<T>) -> Result<T> {
    let was = g.machine.glue.replace(true);
    let out = f();
    g.machine.glue.set(was);
    out
}

/// The type of a fact to read, from its type `ty` and its type as written,
/// where known (a term with the values of its free variables): with gluing
/// on, `ty` keeps its calls folded already; with it off, the written type
/// evaluated with calls folded, where that is a test fact and the same type
/// as `ty` (a written type picked from the wrong place reads nothing).
pub(crate) fn as_written(
    cx: &Ctx,
    ty: &Value,
    written: Option<(Rc<Term>, Vec<Value>)>,
) -> Result<Value> {
    let g = cx.g();
    if g.machine.glue.get() {
        return Ok(ty.clone());
    }
    let Some((term, env)) = written else {
        return Ok(ty.clone());
    };
    // A variable among the written type's values may have been refined
    // since (a case branch's constructor), as `ty` is: read it from the
    // context.
    let env: Vec<Value> = env
        .into_iter()
        .map(|v| match &v {
            Value::Neutral(Head::Var(l, _, _), spine) if spine.is_empty() && *l < cx.level() => {
                cx.env[*l].clone()
            }
            _ => v,
        })
        .collect();
    let value = folded(&g, || Ok(stitchwort_core::value::eval(&g, &env, &term)?))?;
    if test_fact_in(&g, &value)?.is_none() {
        return Ok(ty.clone());
    }
    // Running out of resources here stops the declaration, as anywhere.
    let same = stitchwort_core::value::conv(&g, cx.level(), &value, ty)?;
    Ok(if same { value } else { ty.clone() })
}

/// [`as_written`] for the variable at `level`.
pub(crate) fn variable_as_written(cx: &Ctx, level: usize, ty: &Value) -> Result<Value> {
    as_written(cx, ty, crate::dot::written_at(cx, level))
}

/// [`as_written`] for a fact `term` of type `ty`: an annotation, a
/// variable's declared type or a function's declared result.
pub(crate) fn term_as_written(cx: &Ctx, term: &Term, ty: &Value) -> Result<Value> {
    if cx.g().machine.glue.get() {
        return Ok(ty.clone());
    }
    as_written(cx, ty, crate::dot::written_type_term(cx, term)?)
}

/// [`as_written`] for a type written here, `term`, whose value is `ty`.
pub(crate) fn here_as_written(cx: &Ctx, term: &Term, ty: &Value) -> Result<Value> {
    if cx.g().machine.glue.get() {
        return Ok(ty.clone());
    }
    as_written(cx, ty, Some((Rc::new(term.clone()), cx.env.clone())))
}

/// [`as_written`] for the type `dom` of the next explicit argument of
/// `head`: the parameter's type as `head`'s type writes it.
pub(crate) fn domain_as_written(cx: &Ctx, head: &Term, dom: &Value) -> Result<Value> {
    if cx.g().machine.glue.get() || !matches!(dom, Value::Eq(..)) {
        return Ok(dom.clone());
    }
    let written =
        crate::dot::written_type_term(cx, head)?.and_then(|(ty, env)| match ty.strip_loc() {
            Term::Pi(_, Icit::Explicit, d, _, _) => Some((d.clone(), env)),
            _ => None,
        });
    as_written(cx, dom, written)
}

/// [`as_written`] for an expected type: the definition's type as written,
/// where `expected` is that ([`Ctx::goal`]).
fn expected_as_written(cx: &Ctx, expected: &Value) -> Result<Value> {
    let g = cx.g();
    if g.machine.glue.get() {
        return Ok(expected.clone());
    }
    let Some((n, goal)) = &cx.goal else {
        return Ok(expected.clone());
    };
    if *n > cx.level() {
        return Ok(expected.clone());
    }
    as_written(cx, expected, Some((goal.clone(), cx.env[..*n].to_vec())))
}

/// The test and polarity of a test fact type `e = True` or `e = False`.
pub(crate) fn test_fact(cx: &Ctx, ty: &Value) -> Result<Option<(Value, bool)>> {
    test_fact_in(&cx.g(), ty)
}

/// The test is returned with a solved unknown at its head replaced by its
/// solution (calls stay folded): a fact built by applying a function
/// (`Bool.andRight h`) has the unknown its parameter was instantiated with
/// there, which no reading's key matches.
fn test_fact_in(g: &Ev, ty: &Value) -> Result<Option<(Value, bool)>> {
    let Value::Eq(a, lhs, rhs) = force(g, ty.clone())? else {
        return Ok(None);
    };
    let reg = g.env.registry();
    let Some(bool_data) = reg.data(Builtin::Bool) else {
        return Ok(None);
    };
    if !matches!(force(g, (**a.rc()).clone())?, Value::Data(d, _) if d == bool_data) {
        return Ok(None);
    }
    let polarity = match force(g, (**rhs.rc()).clone())? {
        Value::Ctor(d, c, _) if d == bool_data => Some((d, c)) == reg.ctor(Builtin::True),
        _ => return Ok(None),
    };
    Ok(Some((force_solved(g, (**lhs.rc()).clone())?, polarity)))
}

/// A test's head and arguments, without unfolding it: a call kept folded,
/// or a definition stuck on its arguments. `&&` and `||` are recognised
/// in `Bool.ifThenElse`, with their two sides as the arguments.
fn head_args(g: &Ev, test: &Value) -> Result<Option<(TestHead, Vec<Value>)>> {
    let (f, spine) = match test {
        Value::Call(f, spine, _) | Value::Neutral(Head::Def(f), spine) => (*f, spine),
        _ => return Ok(None),
    };
    let mut args = Vec::new();
    for e in spine.iter() {
        match e {
            Elim::App(v, _) => args.push(v.clone()),
            _ => return Ok(None),
        }
    }
    let reg = g.env.registry();
    if Some(f) == reg.def(Builtin::IfThenElse)
        && let [_, cond, then, otherwise] = &args[..]
        && let Some(trivial) = reg.ctor(Builtin::Trivial)
    {
        let unit = Value::Ctor(trivial.0, trivial.1, Vec::new().into());
        let then = apply(g, then.clone(), unit.clone())?;
        let otherwise = apply(g, otherwise.clone(), unit)?;
        let is = |v: &Value, b: Builtin| -> Result<bool> {
            Ok(matches!(force(g, v.clone())?, Value::Ctor(d, c, _) if Some((d, c)) == reg.ctor(b)))
        };
        if is(&otherwise, Builtin::False)? {
            return Ok(Some((TestHead::And, vec![cond.clone(), then])));
        }
        if is(&then, Builtin::True)? {
            return Ok(Some((TestHead::Or, vec![cond.clone(), otherwise])));
        }
    }
    Ok(Some((TestHead::Def(f), args)))
}

/// [`head_args`] for a test as written, a term: each argument with the
/// number of binders it is under (a side of `&&` or `||` is under its
/// branch's lambda).
fn written_head_args(g: &Ev, test: &Term) -> Option<(TestHead, Vec<(Term, usize)>)> {
    let mut args = Vec::new();
    let mut f = test.strip_loc();
    while let Term::App(fun, arg, _) = f {
        args.push(arg.strip_loc().clone());
        f = fun.strip_loc();
    }
    args.reverse();
    let Term::Def(f) = f else { return None };
    let reg = g.env.registry();
    if Some(*f) == reg.def(Builtin::IfThenElse)
        && let [
            _,
            cond,
            Term::Lam(_, _, then, _),
            Term::Lam(_, _, otherwise, _),
        ] = &args[..]
    {
        let is = |t: &Term, b: Builtin| matches!(t, Term::Ctor(d, c, fs) if fs.is_empty() && Some((*d, *c)) == reg.ctor(b));
        let (then, otherwise) = (then.strip_loc(), otherwise.strip_loc());
        if is(otherwise, Builtin::False) {
            return Some((TestHead::And, vec![(cond.clone(), 0), (then.clone(), 1)]));
        }
        if is(then, Builtin::True) {
            return Some((
                TestHead::Or,
                vec![(cond.clone(), 0), (otherwise.clone(), 1)],
            ));
        }
    }
    Some((
        TestHead::Def(*f),
        args.into_iter().map(|a| (a, 0)).collect(),
    ))
}

impl Elaborator {
    /// The reading filed under `polarity` and `head`, if any.
    /// To the read recorder, [`crate::reads::Ask::Reading`] of the key:
    /// the theorems filed under it, then a read of the one found.
    fn reading_for(&self, polarity: bool, head: TestHead) -> Option<(DefId, Rc<ReadingInfo>)> {
        if crate::reads::on() {
            let key = self.reading_head_key(head);
            crate::reads::note(|| crate::reads::Ask::Reading(polarity, key), || [0; 32]);
        }
        let (id, _) = (self.tables.readings.rows_unrecorded().iter())
            .find(|(_, r)| r.polarity == polarity && r.head == head)?;
        let id = *id;
        Some((id, Rc::clone(self.tables.readings.get(&id)?)))
    }

    /// `head` as [`crate::reads::Ask::Reading`] names it: a definition by
    /// path, not a read of it.
    pub(crate) fn reading_head_key(&self, head: TestHead) -> String {
        match head {
            TestHead::Def(f) => {
                let paused = self.kernel.env.pause_reads();
                let path = self.kernel.def(f).path().to_string();
                self.kernel.env.resume_reads(paused);
                path
            }
            TestHead::And => "&&".into(),
            TestHead::Or => "||".into(),
        }
    }

    /// The paths of the readings filed under `polarity` and the head
    /// [`Self::reading_head_key`] gives `head`, among the theorems before
    /// `below`, sorted: [`crate::reads::Ask::Reading`]'s answer.
    pub(crate) fn readings_before(&self, polarity: bool, head: &str, below: usize) -> Vec<String> {
        let mut found: Vec<String> = (self.tables.readings.rows_unrecorded().iter())
            .filter(|(id, r)| {
                id.0 < below && r.polarity == polarity && self.reading_head_key(r.head) == head
            })
            .map(|(id, _)| self.ev().def(*id).path().to_string())
            .collect();
        found.sort();
        found
    }

    /// Files theorem `id`, written `@[reading]` at `at`, as a reading,
    /// after checking its statement (`E-READING-SHAPE`), that it is the
    /// only one for its key (`E-READING-OVERLAP`) and that it is declared
    /// with its test (`E-READING-PLACE`).
    pub(crate) fn register_reading(&mut self, id: DefId, at: Span) -> Result<()> {
        let info = self.reading_info(id, at)?;
        self.tables
            .readings
            .insert(&self.session.owners, id, Rc::new(info));
        Ok(())
    }

    /// [`Self::register_reading`]'s checks, and what is filed.
    fn reading_info(&self, id: DefId, at: Span) -> Result<ReadingInfo> {
        let g = &self.ev();
        let def = g.def(id);
        let name = def.name().to_string();
        let shape = |what: String| {
            error(
                "E-READING-SHAPE",
                at,
                format!("`{name}` can't be a reading: {what}"),
            )
            .with_note(
                "a reading is a theorem `test = True ↔ P` or `test = False ↔ P`, whose test is \
                 a function applied to the theorem's parameters, each once: `@[reading] theorem \
                 List.anyReads (xs: List a) (p: a → Bool): xs.any p ↔ ∃ (x: a) => x ∈ xs ∧ p x`",
            )
        };
        let mut params = 0;
        let mut ty = def.ty_value().clone();
        while let Value::Pi(_, _, _, cod, binder) = force(g, ty.clone())? {
            ty = cod.open(g, params, binder)?;
            params += 1;
        }
        // The test as the statement writes it: evaluated, a call may already
        // be unfolded (always, with gluing off), and its function lost.
        let mut names = Vec::new();
        let mut written = def.ty().strip_loc();
        while let Term::Pi(n, _, _, cod, _) = written {
            names.push(n.clone());
            written = cod.strip_loc();
        }
        let reg = g.env.registry();
        let Some(iff) = reg.data(Builtin::Iff) else {
            return Err(shape("`Iff` isn't loaded".to_string()));
        };
        let Value::Data(d, sides) = force(g, ty)? else {
            return Err(shape("its statement isn't an `↔`".to_string()));
        };
        if d != iff {
            return Err(shape("its statement isn't an `↔`".to_string()));
        }
        let Some((_, polarity)) = test_fact_in(g, &sides[0])? else {
            return Err(shape(
                "the left side of its `↔` isn't a test fact, `e = True` or `e = False` for a \
                 `Bool` `e`"
                    .to_string(),
            ));
        };
        let written_test = match written {
            Term::Data(d, sides) if *d == iff && sides.len() == 2 => match sides[0].strip_loc() {
                Term::Eq(_, test, _) => Some(test.strip_loc()),
                _ => None,
            },
            _ => None,
        };
        let Some((head, args)) = written_test.and_then(|t| written_head_args(g, t)) else {
            return Err(shape(
                "its test must be a function applied to the theorem's parameters, each exactly \
                 once"
                    .to_string(),
            ));
        };
        // Each argument a different parameter, and every parameter one,
        // except that a row argument may be the empty row: a pure `p` given
        // to a function over `{e}` (`xs.any p`) fixes its row there, and
        // every test fact with that head is at the empty row anyway (a row
        // `{e}` is passed as the row and its divergence, `Empty` and
        // `Total` when pure).
        let mut slots = vec![usize::MAX; params];
        let mut pure_rows = Vec::new();
        for (k, (arg, _)) in args.iter().enumerate() {
            if let Term::Ctor(d, c, fields) = arg
                && fields.is_empty()
                && is_pure_row(g, *d, *c)
            {
                pure_rows.push(k);
            }
        }
        let mut distinct = args.len() == params + pure_rows.len() && names.len() == params;
        for (k, (arg, under)) in args.iter().enumerate() {
            if pure_rows.contains(&k) {
                continue;
            }
            match arg {
                Term::Var(i) if *i >= *under && i - under < params => {
                    let l = params - 1 - (i - under);
                    if slots[l] == usize::MAX {
                        slots[l] = k;
                    } else {
                        distinct = false;
                    }
                }
                _ => distinct = false,
            }
        }
        if !distinct || slots.contains(&usize::MAX) {
            let shown = written_test.map_or_else(
                || "…".to_string(),
                |t| stitchwort_core::pretty::term_for_message_in(g, self, &names, t),
            );
            return Err(shape(format!(
                "its test `{shown}` must be a function applied to the theorem's parameters, \
                 each exactly once, so that any test with that head fits it"
            )));
        }
        let home = match head {
            TestHead::Def(f) => {
                if Some(f) == reg.def(Builtin::IfThenElse) {
                    return Err(shape(
                        "an `if` other than `&&` and `||` can't have a reading".to_string(),
                    ));
                }
                // A call of a function given fewer parameters than the test
                // passes it (`def tiny: Nat → Bool := small`) unfolds to
                // what it stands for before anything reads it, so a reading
                // filed under it could never be found.
                let def = g.def(f);
                if !def.opaque() && def.arity() < args.len() {
                    let f = def.name().to_string();
                    let takes = match def.arity() {
                        0 => "no parameters".to_string(),
                        1 => "1 parameter".to_string(),
                        k => format!("{k} parameters"),
                    };
                    let passes = match args.len() {
                        1 => "1 argument".to_string(),
                        k => format!("{k} arguments"),
                    };
                    return Err(shape(format!(
                        "its test passes `{f}` {passes}, but `{f}` takes {takes}, so a call of \
                         it is unfolded to what it stands for before it can be read"
                    ))
                    .with_note(format!(
                        "declare the reading on the function `{f}` stands for, or give `{f}` its \
                         parameters: `def {f} (x: …): Bool := …`"
                    )));
                }
                f
            }
            TestHead::And | TestHead::Or => reg
                .def(Builtin::IfThenElse)
                .expect("`&&` and `||` are made of it"),
        };
        let shown_head = match head {
            TestHead::Def(f) => format!("`{}`", g.def(f).name()),
            TestHead::And => "`&&`".to_string(),
            TestHead::Or => "`||`".to_string(),
        };
        // A derived test (`T.%same`) is made with its type, so it is there
        // whenever the type is, though it is no item of the module.
        if !self.unit.module.def_items.contains_key(&home) && !g.def(home).name().contains('%') {
            return Err(error(
                "E-READING-PLACE",
                at,
                format!("`{name}` must be declared with {shown_head}"),
            )
            .with_note(format!(
                "a reading is declared where its test's function is (the same namespace in a \
                 project, the same file in the library), so that it is there whenever the test \
                 is; {shown_head} is declared elsewhere"
            ))
            .with_note(
                "the theorem itself can still be used by name, without `@[reading]`".to_string(),
            ));
        }
        if let Some((other, _)) = self.reading_for(polarity, head) {
            let fact = if polarity { "True" } else { "False" };
            return Err(error(
                "E-READING-OVERLAP",
                at,
                format!(
                    "{shown_head} already has a reading for `= {fact}`: `{}`",
                    g.def(other).name()
                ),
            )
            .with_note(
                "each test reads as one proposition (and one more for `= False`), so a pattern, \
                 an error and a hover can always say which",
            ));
        }
        Ok(ReadingInfo {
            polarity,
            head,
            slots: slots.into(),
            pure_rows: pure_rows.into(),
        })
    }
}

/// Whether constructor `c` of `d` is what a pure bare row `{e}` is passed
/// as: the empty row, or the divergence `Total`.
fn is_pure_row(g: &Ev, d: DataId, c: usize) -> bool {
    let reg = g.env.registry();
    [Builtin::RowEmpty, Builtin::DivTotal]
        .into_iter()
        .any(|b| reg.ctor(b) == Some((d, c)))
}

/// What the reader finds for a test before any term is built: the
/// reading and the arguments its theorem is applied to.
enum Lookup {
    Found(DefId, Rc<ReadingInfo>, Vec<Value>),
    /// A decision that doesn't compute, `d: Decidable p`: `p` and `d`.
    Decision(Value, Value),
    Pending(Pending),
    Leaf(Option<DefId>),
}

/// A reading of this module's that failed, with no stand-in filed.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Pending {
    /// The test's function.
    test: DefId,
    /// The reading's item in the module.
    item: usize,
}

/// How a `@[reading]` theorem's statement names its test's function.
#[derive(Clone, Debug)]
pub(crate) enum WrittenHead {
    /// `f x…`, `Ns.f x…`: the name as written.
    Name(String),
    /// `x.f y…`: the function's last name, and the head of `x`'s written
    /// type where `x` is a parameter of the statement with one. Which
    /// namespace the function is in depends on `x`'s type, so without it
    /// every function with that last name is a candidate.
    Method(String, Option<String>),
}

/// For a `@[reading]` theorem: how its statement names its test's function,
/// and the polarity (`f x… ↔ P` true, `f x… = False ↔ P` false), if the
/// statement has that shape, written with `↔` or as `Iff (…) (…)`. Read
/// from the syntax, so it is known before the theorem is checked.
pub(crate) fn written_reading(decl: &Decl) -> Option<(WrittenHead, bool)> {
    let Decl::Signature {
        ty,
        theorem: true,
        attrs,
        ..
    } = decl
    else {
        return None;
    };
    if !attrs
        .iter()
        .any(|a| a.name.text == crate::attributes::READING)
    {
        return None;
    }
    let mut ty = ty;
    let mut params: Vec<(&str, &Expr)> = Vec::new();
    let lhs = loop {
        match ty {
            Expr::Pi { name, dom, cod, .. } => {
                params.push((name.text.as_str(), &**dom));
                ty = cod;
            }
            Expr::Bracketed(inner, _) => ty = inner,
            Expr::App(f, _) => match unbracket(f) {
                Expr::App(iff, lhs) if matches!(unbracket(iff), Expr::Var(n) if last_name(&n.text) == "Iff") =>
                {
                    break &**lhs;
                }
                _ => return None,
            },
            _ => return None,
        }
    };
    let (mut test, polarity) = match unbracket(lhs) {
        Expr::Binary(BinOp::Eq, test, b, _) => match unbracket(b) {
            Expr::Var(n) if n.text == "False" => (&**test, false),
            Expr::Var(n) if n.text == "True" => (&**test, true),
            _ => return None,
        },
        test => (test, true),
    };
    while let Expr::App(f, _) = unbracket(test) {
        test = f;
    }
    match unbracket(test) {
        Expr::Var(ast::Name { text, .. }) => Some((WrittenHead::Name(text.clone()), polarity)),
        Expr::Field(receiver, ast::Name { text, .. }, _) => {
            let receiver_type = match unbracket(receiver) {
                Expr::Var(x) => (params.iter().rev().find(|(n, _)| *n == x.text))
                    .and_then(|(_, ty)| crate::module::type_head(ty))
                    .map(|n| n.text.clone()),
                _ => None,
            };
            Some((WrittenHead::Method(text.clone(), receiver_type), polarity))
        }
        _ => None,
    }
}

/// Whether `head`, written in this module, names function `f`.
fn names(e: &Elaborator, head: &WrittenHead, f: DefId) -> bool {
    let name = e.kernel.def(f).name().to_string();
    match head {
        WrittenHead::Method(m, _) => last_name(&name) == m,
        WrittenHead::Name(text) => match e.named(text) {
            Some((crate::Global::Def(id), _)) => *id == f,
            _ => name == *text || name.ends_with(&format!(".{text}")),
        },
    }
}

fn unbracket(mut e: &Expr) -> &Expr {
    while let Expr::Bracketed(inner, _) = e {
        e = inner;
    }
    e
}

fn last_name(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

/// The item of this module's reading of `f` at `polarity` whose status
/// `keep` accepts.
fn module_reading(
    e: &Elaborator,
    f: DefId,
    polarity: bool,
    keep: impl Fn(crate::module::Status) -> bool,
) -> Option<usize> {
    let module = &e.unit.module;
    if !module.def_items.contains_key(&f) {
        return None;
    }
    module.items.iter().position(|info| {
        info.reading
            .as_ref()
            .is_some_and(|(head, p)| *p == polarity && keep(info.status) && names(e, head, f))
    })
}

/// A reading of `f` at `polarity` declared in this module that failed, so
/// isn't filed: what reads through it fails with it, quietly.
fn pending(e: &Elaborator, f: DefId, polarity: bool) -> Option<Pending> {
    module_reading(e, f, polarity, crate::module::Status::failed)
        .map(|item| Pending { test: f, item })
}

/// Why a fact of type `ty` isn't read by its test's own reading, where
/// that is because the reading isn't checked yet: checking order puts every
/// use of a test after its reading (D3537), except the reading's own
/// dependencies, which read the test as what it unfolds to.
pub(crate) fn waiting_note(g: &Ev, e: &Elaborator, ty: &Value) -> Result<Option<String>> {
    let Some((test, polarity)) = test_fact_in(g, ty)? else {
        return Ok(None);
    };
    waiting_note_for(g, e, &test, polarity)
}

fn waiting_note_for(
    g: &Ev,
    e: &Elaborator,
    test: &Value,
    polarity: bool,
) -> Result<Option<String>> {
    folded(g, || {
        let mut test = test.clone();
        for _ in 0..=UNFOLD_LIMIT {
            let Some((TestHead::Def(f), _)) = head_args(g, &test)? else {
                return Ok(None);
            };
            let waiting = |s| s == crate::module::Status::Waiting;
            // In the reading's own proof it goes without saying.
            if let Some(item) = module_reading(e, f, polarity, waiting)
                && e.unit.module.item != Some(item)
            {
                let f = g.def(f).name();
                let reading = &e.unit.module.items[item].name;
                return Ok(Some(format!(
                    "`{f}`'s reading, `{reading}`, isn't available here: `{reading}` depends on \
                     this declaration, so here `{f}` reads as what it unfolds to"
                )));
            }
            match &test {
                Value::Call(f, spine, _) if !g.def(*f).opaque() => {
                    test = unfold_once(g, *f, spine.clone())?;
                }
                _ => return Ok(None),
            }
        }
        Ok(None)
    })
}

/// Whether `theorem`, the reading found for a test with arguments `args`,
/// is one of `List.all`'s and `List.any`'s quantifier readings and the list
/// is a cons (`[x, ..xs]`, written or from a case tree's unfolding): the
/// test's unfolding is then one conjunction or disjunction, and reads as
/// that instead.
fn unfolds_on_cons(g: &Ev, theorem: DefId, args: &[Value]) -> Result<bool> {
    let reg = g.env.registry();
    let quantifier = [
        Builtin::ListAllReads,
        Builtin::ListAllReadsFalse,
        Builtin::ListAnyReads,
        Builtin::ListAnyReadsFalse,
    ];
    if !quantifier
        .iter()
        .any(|&b| reg.loaded_def(b) == Some(theorem))
    {
        return Ok(false);
    }
    let Some((list, cons)) = reg.ctor(Builtin::Cons) else {
        return Ok(false);
    };
    for arg in args {
        // Only a solved meta is followed: a call that computes to a cons
        // (`image.edges`) is a list the program names, and reads as one.
        if let Value::Ctor(d, c, _) = force_solved(g, arg.clone())?
            && (d, c) == (list, cons)
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// A note for applying a fact as a function where its type `ty` is an `∧` or
/// `∨` whose second side is `all` or `any` of a list: a cons list's `all`
/// and `any` read as one step (§5.4, step 2c), not as the `∀` or `∃` over
/// the list that the program may have meant.
pub(crate) fn cons_step_note(cx: &Ctx, ty: &Value) -> Result<Option<String>> {
    let g = cx.g();
    let reg = g.env.registry();
    let Value::Data(d, sides) = force(&g, ty.clone())? else {
        return Ok(None);
    };
    let (conjunction, disjunction) = (reg.is_data(Builtin::And, d), reg.is_data(Builtin::Or, d));
    if !(conjunction || disjunction) || sides.len() != 2 {
        return Ok(None);
    }
    let Some((test, polarity)) = test_fact(cx, &sides[1])? else {
        return Ok(None);
    };
    let Some((TestHead::Def(f), _)) = head_args(&g, &test)? else {
        return Ok(None);
    };
    let by_quantifier = [
        Builtin::ListAllReads,
        Builtin::ListAllReadsFalse,
        Builtin::ListAnyReads,
        Builtin::ListAnyReadsFalse,
    ];
    let reads_by_quantifier =
        cx.e.reading_for(polarity, TestHead::Def(f))
            .is_some_and(|(t, _)| by_quantifier.iter().any(|&b| reg.loaded_def(b) == Some(t)));
    if !reads_by_quantifier {
        return Ok(None);
    }
    let (this, parts) = if conjunction {
        ("∧", "`.left` and `.right`")
    } else {
        ("∨", "`Inl` and `Inr`")
    };
    Ok(Some(format!(
        "`all` and `any` of a list written as a cons (`[x, ..xs]`) read as one step, a `{this}` \
         here, not as a `∀` or `∃` over the list: take it apart with {parts}. The quantifier \
         is `(List.allReads xs p).forward h` (or `List.anyReads`), with the list and the \
         test written out"
    )))
}

/// The reading of `test` at `polarity` (§5.4): its head's reading, or else
/// the reading of what it unfolds to, one definition at a time, up to
/// [`UNFOLD_LIMIT`] steps.
fn lookup(g: &Ev, e: &Elaborator, test: &Value, polarity: bool) -> Result<Lookup> {
    lookup_with(g, e, test, polarity, true)
}

/// [`lookup`], where `cons_step` says whether `all` and `any` of a cons
/// read as one step of their recursion (step 2c) or, as for any other list,
/// as the quantifier.
fn lookup_with(
    g: &Ev,
    e: &Elaborator,
    test: &Value,
    polarity: bool,
    cons_step: bool,
) -> Result<Lookup> {
    folded(g, || lookup_folded(g, e, test, polarity, cons_step))
}

fn lookup_folded(
    g: &Ev,
    e: &Elaborator,
    test: &Value,
    polarity: bool,
    step_on_cons: bool,
) -> Result<Lookup> {
    let mut test = test.clone();
    let mut first_head = None;
    for _ in 0..=UNFOLD_LIMIT {
        if let Some((prop, decision)) = stuck_decision(g, &test)? {
            return Ok(Lookup::Decision(prop, decision));
        }
        if let Some((prop, decision)) = equation_decision(g, e, &test, polarity)? {
            return Ok(Lookup::Decision(prop, decision));
        }
        let Some((head, args)) = head_args(g, &test)? else {
            break;
        };
        // The function a reading could be declared for: not a decision's
        // field, nor a generated definition, which can't be named.
        if first_head.is_none()
            && let TestHead::Def(f) = head
            && Some(f) != g.env.registry().def(Builtin::Holds)
            && !g.def(f).name().contains('%')
        {
            first_head = Some(f);
        }
        // `all` and `any` of a cons are one step of their recursion, `p x &&
        // xs.all p` and `p x || xs.any p`, not the quantifier over the whole
        // list: unfolded, they read as `∧` and `∨` (§5.4, step 2c).
        let reading = e.reading_for(polarity, head);
        let cons_step = match &reading {
            Some((theorem, _)) if step_on_cons => unfolds_on_cons(g, *theorem, &args)?,
            _ => false,
        };
        // A test with more or fewer arguments than the reading's (a
        // function returning a function), or at a row the reading isn't
        // stated at, isn't the reading's test.
        if !cons_step
            && let Some((theorem, info)) = reading
            && info.fits(g, &args)?
        {
            return Ok(Lookup::Found(theorem, info, args));
        }
        // Not what it unfolds to: that isn't the reading the program means.
        if let TestHead::Def(f) = head
            && let Some(p) = pending(e, f, polarity)
        {
            return Ok(Lookup::Pending(p));
        }
        // A folded call unfolds a step; a stuck one, or an `opaque` one,
        // is as far as the reader goes.
        match &test {
            Value::Call(f, spine, _) if !g.def(*f).opaque() => {
                test = unfold_once(g, *f, spine.clone())?;
            }
            _ => break,
        }
    }
    Ok(Lookup::Leaf(first_head))
}

/// The reading of `test` at `polarity`, with its terms built in `cx`.
pub(crate) fn read(cx: &Ctx, test: &Value, polarity: bool) -> Result<Read> {
    read_with(cx, test, polarity, true)
}

/// [`read`], where `cons_step` says whether `all` and `any` of a cons read
/// as `∧` and `∨` (the default) or as the quantifier.
fn read_with(cx: &Ctx, test: &Value, polarity: bool, cons_step: bool) -> Result<Read> {
    let lookup = lookup_with(&cx.g(), cx.e, test, polarity, cons_step)?;
    Ok(match lookup {
        Lookup::Found(theorem, info, args) => Read::Found(found(cx, theorem, &info, &args)?),
        Lookup::Decision(prop, decision) => {
            Read::Found(by_decision(cx, &prop, &decision, polarity)?)
        }
        Lookup::Pending(p) => Read::Pending(p),
        Lookup::Leaf(head) => Read::Leaf(head),
    })
}

/// A decision's test whose decision doesn't compute: `d.holds`, as the
/// call `Decidable.holds d` or as the field of a call `(f x).holds`, for a
/// `d: Decidable p` that is a variable or a call stuck on one (§5.4, step
/// 2): `p` and `d`. A decision that computes to a record has its test as
/// its `holds`, read by that test's own reading; an unknown one is a leaf
/// (§5.6).
fn stuck_decision(g: &Ev, test: &Value) -> Result<Option<(Value, Value)>> {
    let Some((prop, decision)) = decision_test(g, test)? else {
        return Ok(None);
    };
    Ok(match force(g, decision.clone())? {
        Value::Neutral(Head::Meta(..), _) => None,
        Value::Neutral(..) => Some((prop, decision)),
        _ => None,
    })
}

/// `p` and `d` for a test that is the `holds` of a decision `d: Decidable
/// p`, whatever `d` is: `d.holds` as the call `Decidable.holds p d` or as
/// the field of a call `(f x).holds` (or, with calls unfolded, a definition
/// stuck on its arguments).
fn decision_test(g: &Ev, test: &Value) -> Result<Option<(Value, Value)>> {
    let reg = g.env.registry();
    let (Some(holds), Some(decidable)) = (reg.def(Builtin::Holds), reg.data(Builtin::Decidable))
    else {
        return Ok(None);
    };
    Ok(Some(match test {
        Value::Call(f, spine, _) | Value::Neutral(Head::Def(f), spine)
            if *f == holds && spine.len() == 2 =>
        {
            let [Elim::App(prop, _), Elim::App(decision, _)] = &spine[..] else {
                return Ok(None);
            };
            (prop.clone(), decision.clone())
        }
        Value::Call(f, spine, _) | Value::Neutral(Head::Def(f), spine) if matches!(spine.last(), Some(&Elim::Proj(d, 0)) if d == decidable) =>
        {
            let call: Spine = spine[..spine.len() - 1].iter().cloned().collect();
            let mut ty = g.def(*f).ty_value().clone();
            for e in call.iter() {
                let (Elim::App(arg, _), Value::Pi(_, _, _, cod, _)) = (e, force(g, ty)?) else {
                    return Ok(None);
                };
                ty = cod.apply(g, arg.clone())?;
            }
            let Value::Data(d, args) = force(g, ty)? else {
                return Ok(None);
            };
            if d != decidable || args.len() != 1 {
                return Ok(None);
            }
            let decision = match test {
                Value::Call(..) => Value::Call(*f, call, Rc::default()),
                _ => Value::Neutral(Head::Def(*f), call),
            };
            (args[0].clone(), decision)
        }
        _ => return Ok(None),
    }))
}

/// A level above any variable in scope, for comparing values that have
/// none of their own.
const FRESH: usize = 1 << 24;

/// A decision of an equation that computes (`[x, ..xs] == [y, ..ys]`, a
/// `Text`, a tuple, a hand-written instance), whose test, one step in, is no
/// test of a function with a reading of its own (`Nat.equal`, a derived
/// `T.%same`) that states the same equation: the test reads as the equation
/// the decision decides, as a stuck decision does. A proposition that is
/// defined as an equation (`Small n := isSmall n = True`) counts as one.
/// Unfolding further would read the layer the computation happens to leave
/// (a `&&` of the heads and the tails, or the equation of the `Text`'s
/// characters).
fn equation_decision(
    g: &Ev,
    e: &Elaborator,
    test: &Value,
    polarity: bool,
) -> Result<Option<(Value, Value)>> {
    let Some((prop, decision)) = decision_test(g, test)? else {
        return Ok(None);
    };
    if !matches!(force(g, prop.clone())?, Value::Eq(..)) {
        return Ok(None);
    }
    let unfolded = match test {
        Value::Call(f, spine, _) => unfold_once(g, *f, spine.clone())?,
        _ => return Ok(None),
    };
    if let Value::Ctor(..) = force_solved(g, unfolded.clone())? {
        return Ok(None);
    }
    if let Some((head, args)) = head_args(g, &unfolded)?
        && let TestHead::Def(_) = head
        && let Some((theorem, info)) = e.reading_for(polarity, head)
        && info.fits(g, &args)?
    {
        // Its reading decides the same equation (a derived `==`), not a
        // part of it (`Some a == Some b` computes to `a == b`).
        let (_, sides) = statement(g, theorem, &info, &args, |_, _| Ok(()))?;
        if conv(g, FRESH, &decision_reads(g, &prop, polarity)?, &sides[1])? {
            return Ok(None);
        }
    }
    Ok(Some((prop, decision)))
}

/// What a decision's test fact reads as: `p`, or `¬p` when it is `False`.
fn decision_reads(g: &Ev, prop: &Value, polarity: bool) -> Result<Value> {
    if polarity {
        return Ok(prop.clone());
    }
    let not = g.env.registry().def(Builtin::Not).expect("in the core");
    Ok(stitchwort_core::value::eval(
        g,
        std::slice::from_ref(prop),
        &Term::app(Term::Def(not), Term::Var(0)),
    )?)
}

/// The reading of a test fact on decision `decision: Decidable prop`.
fn by_decision(cx: &Ctx, prop: &Value, decision: &Value, polarity: bool) -> Result<Found> {
    let reads = decision_reads(&cx.g(), prop, polarity)?;
    Ok(Found {
        steps: vec![Step {
            via: Via::Decision {
                polarity,
                prop: cx.quote_folded(prop)?,
                decision: cx.quote_folded(decision)?,
            },
            prop: reads.clone(),
        }],
        prop: reads,
    })
}

/// What a test fact of type `ty` reads as, if it is one and has a
/// reading, read through as [`read_through`] does: for compiling a pattern
/// on it, which needs to know the type it matches (a record pattern does).
pub(crate) fn read_type(g: &Ev, e: &Elaborator, ty: &Value) -> Result<Option<Value>> {
    let mut prop = None;
    let mut ty = ty.clone();
    for _ in 0..UNFOLD_LIMIT {
        let Some((test, polarity)) = test_fact_in(g, &ty)? else {
            break;
        };
        ty = match lookup(g, e, &test, polarity)? {
            Lookup::Found(theorem, info, args) => {
                let (_, sides) = statement(g, theorem, &info, &args, |_, _| Ok(()))?;
                sides[1].clone()
            }
            Lookup::Decision(p, _) => decision_reads(g, &p, polarity)?,
            _ => break,
        };
        prop = Some(ty.clone());
    }
    Ok(prop)
}

/// The statement of `theorem` applied to `args` as `info` says: `Iff`'s two
/// sides, with `each` called on each argument and how it is passed.
fn statement(
    g: &Ev,
    theorem: DefId,
    info: &ReadingInfo,
    args: &[Value],
    mut each: impl FnMut(&Value, Icit) -> Result<()>,
) -> Result<(DataId, Vec<Value>)> {
    // Folded, so that a test in what the test reads as is read by its own
    // function in turn.
    folded(g, || {
        let mut ty = g.def(theorem).ty_value().clone();
        for &slot in info.slots.iter() {
            let Value::Pi(_, icit, _, cod, _) = force(g, ty)? else {
                unreachable!("checked when the reading was declared")
            };
            let arg = &args[slot];
            each(arg, icit)?;
            ty = cod.apply(g, arg.clone())?;
        }
        let Value::Data(d, sides) = force(g, ty)? else {
            unreachable!("checked when the reading was declared")
        };
        Ok((d, sides.to_vec()))
    })
}

/// Theorem `theorem` applied to the test's `args` as `info` says.
fn found(cx: &Ctx, theorem: DefId, info: &ReadingInfo, args: &[Value]) -> Result<Found> {
    let mut proof = Term::Def(theorem);
    let (_, sides) = statement(&cx.g(), theorem, info, args, |arg, icit| {
        proof = Term::app_icit(proof.clone(), cx.quote_folded(arg)?, icit);
        Ok(())
    })?;
    Ok(Found {
        steps: vec![Step {
            via: Via::Reading {
                theorem,
                proof,
                fact: sides[0].clone(),
            },
            prop: sides[1].clone(),
        }],
        prop: sides[1].clone(),
    })
}

/// [`read`], then the reading of what that reads as while it is a test
/// fact, up to [`UNFOLD_LIMIT`] readings: for a pattern or a constructor,
/// which need a proposition's data type (§6.4: `Bool.not (a && b) = True`
/// reads as `(a && b) = False`, which reads as `a = False ∨ b = False`).
pub(crate) fn read_through(cx: &Ctx, test: &Value, polarity: bool) -> Result<Read> {
    let mut found = match read(cx, test, polarity)? {
        Read::Found(found) => found,
        leaf => return Ok(leaf),
    };
    for _ in 1..UNFOLD_LIMIT {
        let Some((inner, polarity)) = test_fact(cx, &found.prop)? else {
            break;
        };
        let Read::Found(next) = read(cx, &inner, polarity)? else {
            break;
        };
        found.steps.extend(next.steps);
        found.prop = next.prop;
    }
    Ok(Read::Found(found))
}

/// What `.read` gives: the reading of a test, then the reading of what that
/// reads as while it is a test fact, up to [`UNFOLD_LIMIT`] readings. It
/// stops at the first layer that is `wanted`, where the reading is checked
/// against a type (a `.read` that reached it in fewer layers keeps meaning
/// that), and where a layer reads as a proposition the same as itself
/// (`1 ≤ x` is a test fact and reads as `1 ≤ x`): a pattern's
/// [`read_through`] takes those steps, a `.read` doesn't.
///
/// Where nothing says which layer is wanted, the reading is the first layer
/// alone, as `.read` was before it went through layers: a `.read` that is
/// inferred rather than checked (a `rewrite` rule, a `let`'s value), and one
/// whose `wanted` still has an unknown that no layer settles (an argument of
/// `DecEq.soundFalse a b`, whose dictionary is found after the argument).
fn read_until(cx: &Ctx, test: &Value, polarity: bool, wanted: Option<&Value>) -> Result<Read> {
    let Some(wanted) = wanted else {
        return read(cx, test, polarity);
    };
    let mut found = match read(cx, test, polarity)? {
        Read::Found(found) => found,
        leaf => return Ok(leaf),
    };
    let mut matched = false;
    for _ in 1..UNFOLD_LIMIT {
        if reads_as(cx, &found.prop, wanted)? {
            matched = true;
            break;
        }
        let Some((inner, polarity)) = test_fact(cx, &found.prop)? else {
            break;
        };
        let Read::Found(next) = read(cx, &inner, polarity)? else {
            break;
        };
        if stitchwort_core::value::conv(&cx.g(), cx.level(), &next.prop, &found.prop)? {
            break;
        }
        found.steps.extend(next.steps);
        found.prop = next.prop;
    }
    if !matched
        && !reads_as(cx, &found.prop, wanted)?
        && crate::interfaces::has_unsolved(cx, wanted)?
    {
        return read(cx, test, polarity);
    }
    Ok(Read::Found(found))
}

/// Definition `f` applied to `args`, each passed as `f`'s type says.
fn applied(cx: &Ctx, f: DefId, args: Vec<Term>) -> Term {
    let mut term = Term::Def(f);
    let mut ty = cx.g().def(f).ty().clone();
    let mut args = args.into_iter();
    while let Term::Pi(_, icit, _, cod, _) = ty.strip_loc() {
        let Some(arg) = args.next() else { break };
        term = Term::app_icit(term, arg, *icit);
        ty = (**cod).clone();
    }
    term
}

/// One step's proof the way it reads (`forward`) or back, applied to
/// `arg`: for a reading `Iff.forward (r args) arg` or `Iff.backward (r
/// args) arg`; for a decision `d: Decidable p`, `Decidable.sound d arg` and
/// `Decidable.complete d arg` at `True`, `Decidable.refute d arg` and
/// `Decidable.holdsFalse d arg` at `False`.
fn step_proof(cx: &Ctx, step: &Step, forward: bool, arg: Term) -> Result<Term> {
    let g = cx.g();
    let reg = g.env.registry();
    Ok(match &step.via {
        Via::Reading { proof, fact, .. } => {
            let iff = reg.data(Builtin::Iff).expect("a reading is an `↔`");
            let field = if forward { 0 } else { 1 };
            let projection =
                cx.e.tables.records[&iff].projections[field].expect("`Iff`'s fields are proofs");
            let args = vec![
                cx.quote_folded(fact)?,
                cx.quote_folded(&step.prop)?,
                proof.clone(),
                arg,
            ];
            applied(cx, projection, args)
        }
        Via::Decision {
            polarity,
            prop,
            decision,
        } => {
            let f = match (polarity, forward) {
                (true, true) => crate::check::decidable_field(cx, 1)?,
                (true, false) => crate::check::decidable_field(cx, 2)?,
                (false, true) => crate::check::builtin_def(cx, Builtin::Refute)?,
                (false, false) => crate::check::builtin_def(cx, Builtin::HoldsFalse)?,
            };
            applied(cx, f, vec![prop.clone(), decision.clone(), arg])
        }
    })
}

impl Found {
    /// The fact `h` (a term) as the proposition: `Iff.forward (r args) h`.
    pub(crate) fn forward(&self, cx: &Ctx, h: Term) -> Result<Term> {
        self.steps
            .iter()
            .try_fold(h, |h, step| step_proof(cx, step, true, h))
    }

    /// The test fact from a proof `p` of the proposition.
    pub(crate) fn backward(&self, cx: &Ctx, p: Term) -> Result<Term> {
        self.steps
            .iter()
            .rev()
            .try_fold(p, |p, step| step_proof(cx, step, false, p))
    }

    /// What gave the proposition, for messages: the reading's name, or
    /// for a decision, what it is.
    pub(crate) fn last(&self, cx: &Ctx) -> String {
        match &self.steps.last().expect("at least one reading").via {
            Via::Reading { theorem, .. } => format!("`{}`", cx.g().def(*theorem).name()),
            Via::Decision { .. } => "by its decision".to_string(),
        }
    }
}

/// What a test fact expected somewhere can be built from (D3549a,
/// docs/proposals/bool-as-proposition-building.md §1): the fact's
/// readings one layer at a time, while each reads as a test fact again,
/// and for `e = False`, last, the plain `¬(e = True)`. Each is the
/// proposition with the way back from a proof of it to the fact.
pub(crate) struct Candidates {
    /// The expected fact, as written, for messages.
    pub fact: Value,
    pub list: Vec<Found>,
    /// Whether the last of `list` is the plain `¬(e = True)`.
    pub plain: bool,
}

/// The [`Candidates`] for `expected`, where it is a test fact whose test's
/// head isn't an unknown; `None` otherwise, or where nothing can be built.
pub(crate) fn candidates(cx: &Ctx, expected: &Value) -> Result<Option<Candidates>> {
    let fact = expected_as_written(cx, expected)?;
    let Some((test, polarity)) = test_fact(cx, &fact)? else {
        return Ok(None);
    };
    if matches!(
        force(&cx.g(), test.clone())?,
        Value::Neutral(Head::Meta(_), _)
    ) {
        return Ok(None);
    }
    let mut list: Vec<Found> = Vec::new();
    let (mut inner, mut inner_polarity) = (test.clone(), polarity);
    for _ in 0..UNFOLD_LIMIT {
        let Read::Found(next) = read(cx, &inner, inner_polarity)? else {
            break;
        };
        let layer = match list.last() {
            Some(outer) => {
                let mut layer = outer.clone();
                layer.steps.extend(next.steps);
                layer.prop = next.prop;
                layer
            }
            None => next,
        };
        let again = test_fact(cx, &layer.prop)?;
        list.push(layer);
        match again {
            Some((t, p)) => (inner, inner_polarity) = (t, p),
            None => break,
        }
    }
    let plain = !polarity;
    if plain {
        // `Decidable.holdsFalse (Bool.decTrue e) p : (Bool.decTrue
        // e).holds = False`, which is `e = False`.
        let reg = cx.g().env.registry();
        let (bool_data, true_ctor) = reg.ctor(Builtin::True).expect("in the core");
        let e = cx.quote_folded(&test)?;
        let is_true = Term::Eq(
            Some(Rc::new(Term::Data(bool_data, Vec::new()))),
            Rc::new(e.clone()),
            Rc::new(Term::Ctor(bool_data, true_ctor, Vec::new())),
        );
        let decision = Term::app(
            Term::Def(crate::check::builtin_def(cx, Builtin::DecTrue)?),
            e,
        );
        list.push(by_decision(
            cx,
            &cx.eval(&is_true)?,
            &cx.eval(&decision)?,
            false,
        )?);
    }
    if list.is_empty() {
        return Ok(None);
    }
    Ok(Some(Candidates { fact, list, plain }))
}

/// `E-NO-READING`, for `what` (the fact, as written or shown) used as `how`
/// (`taken apart with \`Both\``, `read with \`.read\``): the test has no
/// reading at its polarity, or reads as `prop`, which isn't a `wanted`.
pub(crate) fn no_reading(
    cx: &Ctx,
    span: Span,
    test: &Value,
    polarity: bool,
    how: &str,
    read: &Read,
    wanted: Option<(DataId, &str)>,
) -> Diagnostic {
    let g = cx.g();
    let fact = if polarity {
        format!("`{}`", cx.show(test))
    } else {
        format!("`{} = False`", cx.show(test))
    };
    let waiting = waiting_note_for(&g, cx.e, test, polarity).ok().flatten();
    let d = match read {
        Read::Pending(p) => return pending_error(cx.e, span, *p),
        Read::Found(found) => {
            let mut d = Diagnostic::error("E-NO-READING", format!("this test fact can't be {how}"))
                .with_label(
                    span,
                    format!(
                        "{fact} reads as `{}` ({})",
                        cx.show(&found.prop),
                        found.last(cx)
                    ),
                );
            if let Some((w, what)) = wanted {
                let name = g.data(w).name();
                let a = if name.starts_with(['A', 'E', 'I', 'O', 'U']) {
                    "an"
                } else {
                    "a"
                };
                d = d.with_note(format!(
                    "{what} {a} `{name}`, and `{}` isn't one",
                    cx.show(&found.prop)
                ));
            }
            d.with_generic_note(
                "a test fact can always be matched by a name, and `.read` gives the proposition",
            )
        }
        Read::Leaf(head) => {
            // The head has a reading, which didn't fit: it fixes a row this
            // test doesn't pass as pure.
            let pure_only = head
                .and_then(|f| cx.e.reading_for(polarity, TestHead::Def(f)))
                .filter(|(_, info)| !info.pure_rows.is_empty());
            let label = if pure_only.is_some() {
                format!("{fact} doesn't fit its function's reading, so it has no parts")
            } else {
                format!("{fact} has no reading, so it has no parts")
            };
            let mut d = Diagnostic::error("E-NO-READING", format!("this test fact can't be {how}"))
                .with_label(span, label);
            if let (Some(f), Some((reading, _))) = (head, pure_only) {
                d = d.with_note(format!(
                    "`{}`'s reading, `{}`, is stated for pure functions, and this test passes \
                     one that may perform abilities",
                    g.def(*f).name(),
                    g.def(reading).name()
                ));
            } else if let Some(f) = head {
                d = d.with_note(format!(
                    "a reading says what a test means: a theorem `{} … = {} ↔ P` marked \
                     `@[reading]`, declared with `{}`",
                    g.def(*f).name(),
                    if polarity { "True" } else { "False" },
                    g.def(*f).name()
                ));
            }
            // `True` as a proposition is the test fact `True = True`, which
            // `byComputing` proves by computation (SW-3455).
            if polarity
                && matches!(
                    force(&g, test.clone()),
                    Ok(Value::Ctor(d, c, _))
                        if Some((d, c)) == g.env.registry().ctor(Builtin::True)
                )
            {
                d = d.with_note("`byComputing` proves this: the fact computes to `True = True`");
            }
            d.with_note("a test fact can always be matched by a name")
        }
    };
    match waiting {
        Some(note) => d.with_note(note),
        None => d,
    }
}

/// The error for a test fact used where its test's reading `p` failed:
/// `E-FAILED-DEPENDENCY`, which goes without saying beside the reading's
/// own error.
pub(crate) fn pending_error(e: &Elaborator, span: Span, p: Pending) -> Diagnostic {
    let test = e.kernel.def(p.test).name().to_string();
    let reading = &e.unit.module.items[p.item].name;
    Diagnostic::error("E-FAILED-DEPENDENCY", format!("`{reading}` has errors"))
        .with_label(span, format!("`{test}`'s reading, `{reading}`, has errors"))
        .with_note(format!(
            "this can't be accepted until the errors in `{reading}` are fixed"
        ))
}

/// What a note says of a test fact `fact` that [`hypothesis_reads`] skipped
/// because its reading `p` failed to check: that it gave no parts, and where
/// the reason is.
pub(crate) fn pending_note(e: &Elaborator, p: Pending, fact: &str) -> String {
    let test = e.kernel.def(p.test).name();
    let reading = &e.unit.module.items[p.item].name;
    format!(
        "`{fact}` was not read: `{test}`'s reading, `{reading}`, failed to check \
         (its own error says why)"
    )
}

/// The reading of this module's that a test fact of type `ty` waits for,
/// if its test's function has one not yet filed.
pub(crate) fn pending_of_type(g: &Ev, e: &Elaborator, ty: &Value) -> Result<Option<Pending>> {
    let Some((test, polarity)) = test_fact_in(g, ty)? else {
        return Ok(None);
    };
    Ok(match lookup(g, e, &test, polarity)? {
        Lookup::Pending(p) => Some(p),
        _ => None,
    })
}

/// Whether `d` is a proposition whose constructors a test fact can be read
/// into.
pub(crate) fn readable_data(cx: &Ctx, d: DataId) -> bool {
    cx.g().data(d).sort() == Sort::Prop
}

/// For a constructor `ctor` of data type `d` checked against a test fact
/// `expected` (§6.6): the reading it is checked against, or `None` where
/// `expected` isn't a test fact or `d` isn't a proposition.
pub(crate) fn for_ctor(cx: &Ctx, d: DataId, expected: &Value, span: Span) -> Result<Option<Found>> {
    if !readable_data(cx, d) {
        return Ok(None);
    }
    let Some((test, polarity)) = test_fact(cx, &expected_as_written(cx, expected)?)? else {
        return Ok(None);
    };
    let read = read_through(cx, &test, polarity)?;
    match read {
        Read::Found(found) if matches!(force(&cx.g(), found.prop.clone())?, Value::Data(d2, _) if d2 == d) => {
            Ok(Some(found))
        }
        read => Err(no_reading(
            cx,
            span,
            &test,
            polarity,
            &format!("built with {}", constructors_shown(cx, d)),
            &read,
            Some((d, "this builds")),
        )),
    }
}

/// For a tuple checked against a test fact `expected`: the reading it is
/// checked against, or `None` where `expected` isn't a test fact. A tuple
/// builds a proof of `∧` or `∃` (docs/proposals/proof-tuples.md), so the
/// reading must be one, as `Both` and `Witness` need.
pub(crate) fn for_tuple(cx: &Ctx, expected: &Value, span: Span) -> Result<Option<Found>> {
    let Some((test, polarity)) = test_fact(cx, &expected_as_written(cx, expected)?)? else {
        return Ok(None);
    };
    let read = read_through(cx, &test, polarity)?;
    match read {
        Read::Found(found)
            if matches!(force(&cx.g(), found.prop.clone())?,
                Value::Data(d, _) if cx.g().env.registry().is_data(Builtin::And, d)
                    || cx.g().env.registry().is_data(Builtin::Exists, d)) =>
        {
            Ok(Some(found))
        }
        read => {
            let error = no_reading(cx, span, &test, polarity, "built with a tuple", &read, None);
            Err(match read {
                Read::Found(found) => error.with_note(format!(
                    "a tuple builds a proof of `∧` or `∃`, and `{}` isn't one",
                    cx.show(&found.prop)
                )),
                _ => error,
            })
        }
    }
}

/// For a record literal checked against a test fact `expected` (§6.6):
/// the reading it is checked against, or `None` where `expected` isn't a
/// test fact.
pub(crate) fn for_record(cx: &Ctx, expected: &Value, span: Span) -> Result<Option<Found>> {
    let Some((test, polarity)) = test_fact(cx, &expected_as_written(cx, expected)?)? else {
        return Ok(None);
    };
    let read = read_through(cx, &test, polarity)?;
    match read {
        Read::Found(found)
            if matches!(force(&cx.g(), found.prop.clone())?,
                Value::Data(d, _) if readable_data(cx, d) && cx.g().data(d).record()) =>
        {
            Ok(Some(found))
        }
        read => Err(no_reading(
            cx,
            span,
            &test,
            polarity,
            "built with a record",
            &read,
            None,
        )),
    }
}

pub(crate) fn constructors_shown(cx: &Ctx, d: DataId) -> String {
    let g = cx.g();
    let data = g.data(d);
    match data.ctors() {
        [c] => format!("`{}`", c.name),
        _ => format!("a constructor of `{}`", data.name()),
    }
}

/// `h.read` (§6.8), for `h` (the term `rterm`) of type `rty`: the
/// proposition its test reads as and the proof, or `None` where `rty` isn't
/// a test fact. A fact `e = False` whose test has no negative reading reads
/// as `¬e`.
pub(crate) fn dot_read(
    cx: &Ctx,
    rterm: &Term,
    rty: &Value,
    span: Span,
) -> Result<Option<(Term, Value)>> {
    let Some((test, polarity)) = test_fact(cx, &term_as_written(cx, rterm, rty)?)? else {
        return Ok(None);
    };
    let wanted = {
        let mut builds = cx.e.decl.builds.borrow_mut();
        match builds.wanted.take() {
            Some((at, ty)) if at == span => Some(ty),
            other => {
                builds.wanted = other;
                None
            }
        }
    };
    match read_until(cx, &test, polarity, wanted.as_ref())? {
        Read::Found(found) => {
            let term = found.forward(cx, rterm.clone())?;
            Ok(Some((term, found.prop)))
        }
        Read::Leaf(_) if !polarity => Ok(Some(refutes(cx, rterm, &test)?)),
        read => Err(no_reading(
            cx,
            span,
            &test,
            polarity,
            "read with `.read`",
            &read,
            None,
        )),
    }
}

/// What a `.read` gave, to be given arguments (`h.read k`). Where the first
/// layer is a test fact again, which takes none, it reads on to the first
/// that is a function, up to [`UNFOLD_LIMIT`] layers: `(a != b) = True` reads
/// as `(a == b) = False`, and that as `a ≠ b`. With no such layer it is what
/// the `.read` gave.
///
/// A fact `e = False` whose test has no reading of its own gives a lambda
/// ([`refutes`]), whose type can't be inferred in a call's head: it is
/// named there, `(let read: ¬e := …; read) k`.
pub(crate) fn as_function(cx: &Ctx, read: (Term, Value)) -> Result<(Term, Value)> {
    let is_function =
        |ty: &Value| Ok::<_, Diagnostic>(matches!(force(&cx.g(), ty.clone())?, Value::Pi(..)));
    let mut last = read.clone();
    for _ in 1..UNFOLD_LIMIT {
        if is_function(&last.1)? {
            break;
        }
        match hypothesis_reads(cx, &last.0, &last.1)? {
            Some(next) => last = next,
            None => break,
        }
    }
    let (term, ty) = if is_function(&last.1)? { last } else { read };
    if !matches!(term, Term::Lam(..)) {
        return Ok((term, ty));
    }
    let says = cx.quote_folded(&ty)?;
    Ok((Term::let_("read".into(), says, term, Term::Var(0)), ty))
}

/// `h` (the term `rterm`, of type `rty`) as the proposition its test
/// reads as, where it is a test fact whose test has a reading: for a field
/// of a fact (`h.left` is `h.read.left`, §6.6).
pub(crate) fn read_fact(cx: &Ctx, rterm: &Term, rty: &Value) -> Result<Option<(Term, Value)>> {
    let Some((test, polarity)) = test_fact(cx, &term_as_written(cx, rterm, rty)?)? else {
        return Ok(None);
    };
    match read(cx, &test, polarity)? {
        Read::Found(found) => Ok(Some((found.forward(cx, rterm.clone())?, found.prop))),
        Read::Pending(p) => Err(pending_error(cx.e, cx.span, p)),
        Read::Leaf(_) => Ok(None),
    }
}

/// What a fact `h: ty` gives `auto` and `cases` as a hypothesis (§9): what
/// `h.read` gives, one layer, where it is a test fact that reads as
/// something. `ty` is read as it is: for a variable, the caller passes its
/// type as written ([`term_as_written`]); a part of a fact has the type the
/// reading's statement gave it, with its calls kept folded. Unlike `.read`,
/// it is never an error: a leaf's `e = True` gives nothing, and a reading
/// that failed to check (`Read::Pending`) gives nothing, so a tactic doesn't
/// fail by looking at a hypothesis it didn't need.
pub(crate) fn hypothesis_reads(cx: &Ctx, h: &Term, ty: &Value) -> Result<Option<(Term, Value)>> {
    let Some((test, polarity)) = test_fact(cx, ty)? else {
        return Ok(None);
    };
    match read(cx, &test, polarity)? {
        Read::Found(found) => Ok(Some((found.forward(cx, h.clone())?, found.prop))),
        Read::Leaf(_) if !polarity => Ok(Some(refutes(cx, h, &test)?)),
        Read::Leaf(_) | Read::Pending(_) => Ok(None),
    }
}

/// What `h: ty` reads as a quantifier where [`hypothesis_reads`] reads it as
/// one step: `[d, ..more].all p = True` is `p d ∧ more.all p` there and `∀
/// x ∈ [d, ..more], p x` here, which `auto` applies to a member. `None`
/// where the two readings are the same.
pub(crate) fn hypothesis_quantifier_reads(
    cx: &Ctx,
    h: &Term,
    ty: &Value,
) -> Result<Option<(Term, Value)>> {
    let Some((test, polarity)) = test_fact(cx, ty)? else {
        return Ok(None);
    };
    let (Read::Found(step), Read::Found(quantifier)) = (
        read_with(cx, &test, polarity, true)?,
        read_with(cx, &test, polarity, false)?,
    ) else {
        return Ok(None);
    };
    let theorem = |found: &Found| match found.steps.first().map(|s| &s.via) {
        Some(Via::Reading { theorem, .. }) => Some(*theorem),
        _ => None,
    };
    if theorem(&step) == theorem(&quantifier) {
        return Ok(None);
    }
    Ok(Some((quantifier.forward(cx, h.clone())?, quantifier.prop)))
}

/// From `h: e = False`, `¬(e = True)`: `t => Bool.falseNotTrue (Eq.trans
/// (Eq.sym h) t)`.
fn refutes(cx: &Ctx, h: &Term, test: &Value) -> Result<(Term, Value)> {
    let g = cx.g();
    let reg = g.env.registry();
    let def = |b: Builtin| reg.def(b).map(Term::Def).expect("in the core");
    let (bool_data, _) = reg.ctor(Builtin::True).expect("in the core");
    let ctor = |b: Builtin| {
        let (d, c) = reg.ctor(b).expect("in the core");
        Term::Ctor(d, c, Vec::new())
    };
    let bool_ty = Term::Data(bool_data, Vec::new());
    let e = cx.quote_folded(test)?;
    // Under the lambda's binder.
    let up = |t: &Term| t.shift(&g, 1, 0);
    let (bool_up, e_up, h_up) = (bool_ty.clone(), up(&e)?, up(h)?);
    let imp = Icit::Implicit;
    let sym = [bool_up.clone(), e_up.clone(), ctor(Builtin::False)]
        .into_iter()
        .fold(def(Builtin::EqFlipped), |t, a| Term::app_icit(t, a, imp));
    let sym = Term::app(sym, h_up);
    let trans = [bool_up, ctor(Builtin::False), e_up, ctor(Builtin::True)]
        .into_iter()
        .fold(def(Builtin::EqTrans), |t, a| Term::app_icit(t, a, imp));
    let trans = Term::app(Term::app(trans, sym), Term::Var(0));
    let body = Term::app(def(Builtin::FalseNotTrue), trans);
    let term = Term::Lam(
        "isTrue".into(),
        Icit::Explicit,
        Rc::new(body),
        ProofMark::Unknown,
    );
    let eq_true = Term::Eq(
        Some(Rc::new(bool_ty)),
        Rc::new(e),
        Rc::new(ctor(Builtin::True)),
    );
    let not = Term::app(def(Builtin::Not), eq_true);
    Ok((term, cx.eval(&not)?))
}

/// What a proposition is about, for pairing a reading with the decisions of
/// what it reads as: the function or data type at its head.
#[derive(Clone, Copy, PartialEq, Eq)]
enum PropHead {
    Def(DefId),
    Data(DataId),
    /// An equation `a = b` at a data type, with neither side a constructor
    /// or number: what a type's `DecEq` decides, and what a reading of its
    /// `==` reads as. `a = False` is not one: it is a fact about one
    /// value, which `DecEq` doesn't decide.
    EqAt(DataId),
}

fn prop_head(prop: &Value) -> Option<PropHead> {
    match prop {
        Value::Call(f, ..) | Value::Neutral(Head::Def(f), _) => Some(PropHead::Def(*f)),
        Value::Data(d, _) => Some(PropHead::Data(*d)),
        Value::Eq(ty, a, b) => {
            let open = |v: &Value| {
                !matches!(
                    v,
                    Value::Ctor(..) | Value::Nat(_) | Value::NatAdd(..) | Value::Chars(_)
                )
            };
            match &**ty {
                Value::Data(d, _) if open(a) && open(b) => Some(PropHead::EqAt(*d)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// A definition's parameters as variables, and its type under them,
/// evaluated with calls folded.
struct Opened {
    env: Vec<Value>,
    types: Vec<Value>,
    names: Vec<stitchwort_core::Name>,
    ty: Value,
}

fn opened(g: &Ev, id: DefId) -> Result<Opened> {
    folded(g, || {
        let mut opened = Opened {
            env: Vec::new(),
            types: Vec::new(),
            names: Vec::new(),
            ty: g.def(id).ty_value().clone(),
        };
        while let Value::Pi(x, _, dom, cod, binder) = force(g, opened.ty.clone())? {
            let var = Value::var_marked(opened.env.len(), binder);
            opened.env.push(var.clone());
            opened.types.push((*dom).clone());
            opened.names.push(x);
            opened.ty = cod.apply(g, var)?;
        }
        Ok(opened)
    })
}

/// What a positive reading's statement says, under its parameters: its
/// test and what that reads as.
fn reading_sides(g: &Ev, reading: DefId) -> Result<Option<(Opened, Value, Value)>> {
    let opened = opened(g, reading)?;
    let Value::Data(_, sides) = force(g, opened.ty.clone())? else {
        return Ok(None);
    };
    let Some((test, true)) = test_fact_in(g, &sides[0])? else {
        return Ok(None);
    };
    let prop = sides[1].clone();
    Ok(own_proposition(g, &prop)?.then_some((opened, test, prop)))
}

/// Whether `prop` is its head applied to the reading's parameters, each at
/// most once, as a reading's test is to its function's (§5.3): the
/// proposition the test decides on its own (`List.Mem x xs`, `Small n`),
/// whose decision should test with it, rather than a connective or
/// relation decided generically (`lo ≤ x ∧ x ≤ hi`, `n ≤ 10`).
fn own_proposition(g: &Ev, prop: &Value) -> Result<bool> {
    let args: Vec<Value> = match prop {
        Value::Data(_, args) => args.to_vec(),
        Value::Eq(_, a, b) => vec![(**a).clone(), (**b).clone()],
        Value::Call(_, spine, _) | Value::Neutral(Head::Def(_), spine) => {
            let mut args = Vec::new();
            for e in spine.iter() {
                let Elim::App(v, _) = e else {
                    return Ok(false);
                };
                args.push(v.clone());
            }
            args
        }
        _ => return Ok(false),
    };
    let mut seen = Vec::new();
    for arg in args {
        match force(g, arg)? {
            Value::Neutral(Head::Var(l, _, _), s) if s.is_empty() && !seen.contains(&l) => {
                seen.push(l)
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// What instance `id` decides, if it is a decision made by its own test:
/// `p` for `Decidable p`. `None` for one that takes a decision (as
/// `Decidable.andThen` does): its test is built from the decisions it is
/// given, which it doesn't choose.
fn decided(g: &Ev, id: DefId) -> Result<Option<Value>> {
    let Some(decidable) = g.env.registry().data(Builtin::Decidable) else {
        return Ok(None);
    };
    let opened = opened(g, id)?;
    for ty in &opened.types {
        if matches!(force(g, ty.clone())?, Value::Data(d, _) if d == decidable) {
            return Ok(None);
        }
    }
    Ok(match force(g, opened.ty)? {
        Value::Data(d, args) if d == decidable && args.len() == 1 => Some(args[0].clone()),
        _ => None,
    })
}

/// Whether `id` is generated (a derived instance, `T.%instDecidable`):
/// its author can't write it another way, so it isn't warned about.
fn generated(g: &Ev, id: DefId) -> bool {
    g.def(id).name().contains('%')
}

/// The classes (heads of the types) of `id`'s `auto` parameters: the
/// constraints a caller must satisfy, or its context must provide.
fn auto_classes(g: &Ev, id: DefId) -> Result<Vec<PropHead>> {
    folded(g, || {
        let mut classes = Vec::new();
        let mut ty = g.def(id).ty_value().clone();
        let mut level = 0;
        while let Value::Pi(_, icit, dom, cod, binder) = force(g, ty)? {
            if icit == Icit::Auto
                && let Some(head) = prop_head(&force(g, (*dom).clone())?)
            {
                classes.push(head);
            }
            ty = cod.open(g, level, binder)?;
            level += 1;
        }
        Ok(classes)
    })
}

/// Whether the instance's own context (its `auto` parameters) provides each
/// class the reading's `auto` parameters need: otherwise the reading's test
/// can't be used there (`List.isDistinct` needs an `Ord`, which a decision
/// under `DecEq` alone lacks).
fn context_provides(g: &Ev, reading: DefId, instance: DefId) -> Result<bool> {
    let have = auto_classes(g, instance)?;
    Ok(auto_classes(g, reading)?.iter().all(|c| have.contains(c)))
}

/// A decision's test and the test its proposition's reading reads, where
/// they differ (§13).
struct Mismatch {
    /// What the reading reads as.
    prop: String,
    /// The decision's test.
    holds: String,
    /// The reading's test.
    test: String,
}

impl Elaborator {
    /// Whether `instance`, made a decision of what positive reading
    /// `reading` reads as (`P`, under the reading's parameters), tests
    /// something other than the reading's test: its `holds`, through the
    /// decisions it is made from, isn't a call of the reading's test's
    /// function. `None` too where `instance` isn't a decision of `P`.
    fn decision_mismatch(&self, reading: DefId, instance: DefId) -> Result<Option<Mismatch>> {
        let g = &self.ev();
        let Some((opened, test, prop)) = reading_sides(g, reading)? else {
            return Ok(None);
        };
        if !context_provides(g, reading, instance)? {
            return Ok(None);
        }
        let level = opened.env.len();
        self.clear_metas();
        let mut cx = Ctx::from_parts(self, opened.env, opened.types, opened.names, Span::NOWHERE);
        let found = crate::auto::instance_for(&mut cx, instance, &prop)
            .and_then(|found| found.map(|t| self.zonk(&t, level)).transpose());
        let result = (|| {
            let Some(decision) = found? else {
                return Ok(None);
            };
            let reg = g.env.registry();
            let (Some(holds), Some(decidable)) =
                (reg.def(Builtin::Holds), reg.data(Builtin::Decidable))
            else {
                return Ok(None);
            };
            let term = applied(&cx, holds, vec![cx.quote_folded(&prop)?, decision]);
            let mut value = folded(g, || cx.eval(&term))?;
            // Through the decisions it is made from to the test itself.
            for _ in 0..UNFOLD_LIMIT {
                match &value {
                    Value::Call(f, spine, _)
                        if *f == holds
                            || matches!(spine.last(), Some(&Elim::Proj(d, 0)) if d == decidable) =>
                    {
                        value = folded(g, || Ok(unfold_once(g, *f, spine.clone())?))?;
                    }
                    _ => break,
                }
            }
            // The function, not its arguments: those come from the
            // decisions it is made from (`if a ∧ b` decides `a = True` by
            // `Bool`'s `DecEq`), which the instance doesn't choose.
            let same = folded(g, || -> Result<bool> {
                Ok(matches!(
                    (head_args(g, &value)?, head_args(g, &test)?),
                    (Some((h1, _)), Some((h2, _))) if h1 == h2
                ))
            })?;
            // Another reading of the same proposition, whose test the
            // instance uses, is the one it follows.
            let mut same = same;
            if !same && let Some(head) = prop_head(&prop) {
                let others: Vec<DefId> = (self.tables.readings.iter())
                    .filter(|(id, r)| {
                        **id != reading && r.polarity && crate::auto::visible(self, **id)
                    })
                    .map(|(id, _)| *id)
                    .collect();
                for other in others {
                    let Some((_, other_test, other_prop)) = reading_sides(g, other)? else {
                        continue;
                    };
                    if prop_head(&other_prop) == Some(head)
                        && folded(g, || -> Result<bool> {
                            Ok(matches!(
                                (head_args(g, &value)?, head_args(g, &other_test)?),
                                (Some((h1, _)), Some((h2, _))) if h1 == h2
                            ))
                        })?
                    {
                        same = true;
                        break;
                    }
                }
            }
            Ok((!same).then(|| Mismatch {
                prop: cx.show(&prop),
                holds: cx.show(&value),
                test: cx.show(&test),
            }))
        })();
        self.clear_metas();
        result
    }

    fn decision_warning(
        &self,
        at: Span,
        reading: DefId,
        instance: DefId,
        m: Mismatch,
    ) -> Diagnostic {
        let g = self.ev();
        let (reading, instance) = (g.def(reading).name(), g.def(instance).name());
        let Mismatch { prop, holds, test } = m;
        Diagnostic::warning(
            "W-DECISION-TEST",
            format!("`{instance}` decides `{prop}` by a test other than the one that reads as it"),
        )
        .with_label(
            at,
            format!("`if {prop}` tests `{holds}`, but `{reading}` reads `{test}` as `{prop}`"),
        )
        .with_note(format!(
            "write the decision with that test, `holds = {test}`, its proofs from `{reading}`: \
             then `if {prop}` and `if {test}` are one test, and `rewrite` and `match h:` treat \
             them alike"
        ))
    }

    /// After reading `reading`, written `@[reading]` at `at`, is filed: a
    /// warning for each decision instance already checked whose test isn't
    /// the reading's, for what it reads as (§13). Every one, wherever it is
    /// written: checking order isn't source order, and an instance checked
    /// after the reading is warned about when it is.
    pub(crate) fn check_reading_decisions(&mut self, reading: DefId, at: Span) {
        let found = (|| -> Result<Vec<(DefId, Mismatch)>> {
            let g = &self.ev();
            // A derived reading (`T.%sameReads`) is no one's to follow: its
            // author can't write it another way.
            if generated(g, reading) {
                return Ok(Vec::new());
            }
            let Some((_, _, prop)) = reading_sides(g, reading)? else {
                return Ok(Vec::new());
            };
            let Some(head) = prop_head(&prop) else {
                return Ok(Vec::new());
            };
            // To the read recorder the search is one scan, which reads only
            // the instances it finds: the others are the session's, more
            // than the module sees.
            let ids = g.env.def_ids();
            let paused = g.env.pause_reads();
            let mut instances: Vec<DefId> = ids
                .filter(|&id| {
                    g.def(id).instance()
                        && g.def(id).defined()
                        && !generated(g, id)
                        && crate::auto::visible(self, id)
                })
                .collect();
            instances.sort_by(|a, b| g.def(*a).path().cmp(g.def(*b).path()));
            g.env.resume_reads(paused);
            let mut out = Vec::new();
            for instance in instances {
                if decided(g, instance)?.as_ref().and_then(prop_head) == Some(head)
                    && let Some(m) = self.decision_mismatch(reading, instance)?
                {
                    out.push((instance, m));
                }
            }
            Ok(out)
        })();
        for (instance, m) in found.unwrap_or_default() {
            let warning = self.decision_warning(at, reading, instance, m);
            self.unit.warnings.push(warning);
        }
    }

    /// After decision instance `instance`, declared at `at`, is admitted: a
    /// warning for each positive reading filed for what it decides whose
    /// test isn't the decision's (§13).
    pub(crate) fn check_instance_readings(&mut self, instance: DefId, at: Span) {
        let found = (|| -> Result<Vec<(DefId, Mismatch)>> {
            let g = &self.ev();
            if generated(g, instance) {
                return Ok(Vec::new());
            }
            let Some(head) = decided(g, instance)?.as_ref().and_then(prop_head) else {
                return Ok(Vec::new());
            };
            let mut readings: Vec<DefId> = (self.tables.readings.iter())
                .filter(|(id, r)| {
                    r.polarity && !generated(g, **id) && crate::auto::visible(self, **id)
                })
                .map(|(id, _)| *id)
                .collect();
            readings.sort_by(|a, b| g.def(*a).path().cmp(g.def(*b).path()));
            let mut out = Vec::new();
            for reading in readings {
                let Some((_, _, prop)) = reading_sides(g, reading)? else {
                    continue;
                };
                if prop_head(&prop) == Some(head)
                    && let Some(m) = self.decision_mismatch(reading, instance)?
                {
                    out.push((reading, m));
                }
            }
            Ok(out)
        })();
        for (reading, m) in found.unwrap_or_default() {
            let warning = self.decision_warning(at, reading, instance, m);
            self.unit.warnings.push(warning);
        }
    }
}

/// What a test fact type `ty` reads as (§5.4): the proposition `ty`'s test
/// reads as, with the leaf's `¬e` for an `e = False` fact. `None` where
/// `ty` isn't a test fact, or its test has no reading.
///
/// It reads through layers as `.read` does: while the reading is itself a
/// test fact with a reading, up to [`UNFOLD_LIMIT`] readings, so a note
/// never suggests a `.read` that stops at an intermediate fact.
fn reading_prop(cx: &Ctx, ty: &Value) -> Result<Option<Value>> {
    Ok(reading_layers(cx, ty)?.pop())
}

/// Each proposition `ty` reads as, first layer to last. A `.read` checked
/// against a type stops at the first one that has it ([`read_until`]).
fn reading_layers(cx: &Ctx, ty: &Value) -> Result<Vec<Value>> {
    let Some(mut prop) = reading_layer(cx, ty, true)? else {
        return Ok(Vec::new());
    };
    let mut layers = vec![prop.clone()];
    for _ in 1..UNFOLD_LIMIT {
        match reading_layer(cx, &prop, false)? {
            Some(next) if !conv(&cx.g(), cx.level(), &next, &prop)? => {
                layers.push(next.clone());
                prop = next;
            }
            _ => break,
        }
    }
    Ok(layers)
}

/// One layer of [`reading_prop`]: `leaf` says whether a negative leaf
/// reads as its `¬e` (only for the fact itself, as in [`dot_read`]).
fn reading_layer(cx: &Ctx, ty: &Value, leaf: bool) -> Result<Option<Value>> {
    let g = &cx.g();
    let Some((test, polarity)) = test_fact(cx, ty)? else {
        return Ok(None);
    };
    Ok(match lookup(g, cx.e, &test, polarity)? {
        Lookup::Found(theorem, info, args) => {
            Some(statement(g, theorem, &info, &args, |_, _| Ok(()))?.1[1].clone())
        }
        Lookup::Decision(p, _) => Some(decision_reads(g, &p, polarity)?),
        Lookup::Leaf(_) if leaf && !polarity => {
            let h = Term::Var(0);
            Some(refutes(cx, &h, &test)?.1)
        }
        _ => None,
    })
}

/// Whether `prop` reads as `expected`: the same type, or one that
/// unification solves. `expected` may still hold an unknown where `prop`
/// has the actual type: a lemma's implicit type parameter not solved yet
/// when the argument failed (the `ne: other ≠ key` of `Map.getInsertOther`
/// has `?k` for the equation's type). Solve it for the check, and take back
/// whatever that solved: a note changes nothing else.
fn reads_as(cx: &Ctx, prop: &Value, expected: &Value) -> Result<bool> {
    let g = &cx.g();
    if stitchwort_core::value::conv(g, cx.level(), prop, expected)? {
        return Ok(true);
    }
    let mark = cx.e.attempt.mark();
    let unified = cx.unify(prop, expected);
    cx.e.restore_attempt(mark);
    // A failure here only means no note: the mismatch is reported as is.
    Ok(matches!(unified, Ok(true)))
}

/// For a type mismatch where `found` is a test fact and `expected` is what
/// it reads as (§6.7): the note saying so, and that `.read` gives it.
pub(crate) fn read_note(cx: &Ctx, expected: &Value, found: &Value) -> Result<Option<String>> {
    let mut reached = None;
    for prop in reading_layers(cx, found)? {
        if reads_as(cx, &prop, expected)? {
            reached = Some(prop);
            break;
        }
    }
    let Some(prop) = reached else {
        return Ok(None);
    };
    let note = format!(
        "this is the test fact `{}`, which reads as `{}`: add `.read` to use it as that",
        cx.show(found),
        cx.show(&prop)
    );
    Ok(Some(match match_made_a_test(cx) {
        Some(name) => format!(
            "{note}. It is a test, a `Bool`, if it is from a `match` in `{name}` where an arm is \
             `True`: with `Unit` there, the proposition that always holds, the `match` is a \
             proposition"
        ),
        None => note,
    }))
}

/// The nearest definition that is the type of something in scope and holds a
/// `match` that is a `Bool` for an arm that is `True`: with `_ => True` beside
/// `Until last => Fits last` the proposition of the other arm became its test
/// (SW-9431).
fn match_made_a_test(cx: &Ctx) -> Option<String> {
    let g = cx.g();
    let truth = g.env.registry().ctor(Builtin::True)?;
    let is_true = |t: &Term| matches!(t, Term::Ctor(d, c, _) if (*d, *c) == truth);
    let made = |t: &Term| {
        let Term::Eq(_, test, holds) = t else {
            return false;
        };
        let Term::Def(helper) = test.spine().0 else {
            return false;
        };
        let helper = g.def(*helper);
        is_true(holds)
            && crate::lift::is_match(helper.path())
            && helper
                .computing_body()
                .is_some_and(|body| body.subterms().any(|(t, _)| is_true(t)))
    };
    cx.types.iter().rev().take(NEAREST).find_map(|ty| {
        let (Value::Call(f, ..) | Value::Neutral(Head::Def(f), _)) = ty else {
            return None;
        };
        let def = g.def(*f);
        (def.computing_body()?.subterms().any(|(t, _)| made(t)))
            .then(|| cx.e.relative_to_root(def.name()))
    })
}

/// How many of the things in scope [`match_made_a_test`] looks at.
const NEAREST: usize = 16;

/// The head of a proposition and its arguments, for matching up the parts
/// of two propositions with the same head: `And`'s two propositions, or a
/// definition's arguments. `None` for an equation, a function type, or a
/// spine with anything but applications.
fn head_and_args(value: &Value) -> Option<(PropHead, Vec<Value>)> {
    match value {
        Value::Data(d, args) => Some((PropHead::Data(*d), args.to_vec())),
        Value::Call(f, spine, _) | Value::Neutral(Head::Def(f), spine) => {
            let mut args = Vec::new();
            for e in spine.iter() {
                let Elim::App(v, _) = e else {
                    return None;
                };
                args.push(v.clone());
            }
            Some((PropHead::Def(*f), args))
        }
        _ => None,
    }
}

/// For a type mismatch of two propositions with the same head, where the
/// parts that differ are test facts that read as their counterparts
/// (`xs.contains x ∧ x < 3` against `x ∈ xs ∧ x < 3`): the note naming each
/// such part, and that `.read` gives it. `None` where a part differs for
/// another reason, since `.read` wouldn't be the whole fix.
pub(crate) fn under_head_note(cx: &Ctx, expected: &Value, found: &Value) -> Result<Option<String>> {
    let g = &cx.g();
    let (expected, found) = (force(g, expected.clone())?, force(g, found.clone())?);
    let Some((expected_head, expected_args)) = head_and_args(&expected) else {
        return Ok(None);
    };
    let Some((found_head, found_args)) = head_and_args(&found) else {
        return Ok(None);
    };
    if expected_head != found_head
        || expected_args.len() != found_args.len()
        || expected_args.is_empty()
    {
        return Ok(None);
    }
    let mut reads = Vec::new();
    for (expected, found) in expected_args.iter().zip(&found_args) {
        if conv(g, cx.level(), expected, found)? {
            continue;
        }
        let mut reached = None;
        for prop in reading_layers(cx, found)? {
            if reads_as(cx, &prop, expected)? {
                reached = Some(prop);
                break;
            }
        }
        let Some(prop) = reached else {
            return Ok(None);
        };
        reads.push((cx.show(found), cx.show(&prop)));
    }
    Ok(match reads.as_slice() {
        [] => None,
        [(fact, prop)] => Some(format!(
            "this has the test fact `{fact}` in it, which reads as `{prop}`: add `.read` to it"
        )),
        many => Some(format!(
            "this has test facts in it, which read as its parts: {}: add `.read` to each",
            many.iter()
                .map(|(fact, prop)| format!("`{fact}` as `{prop}`"))
                .collect::<Vec<_>>()
                .join(", ")
        )),
    })
}

/// For a type mismatch where `found` is an equation between `Bool`s whose
/// non-literal side is a test (`True = (x == y)`, which `Eq.flipped same`
/// gives for `same: (x == y) = True`): the note saying the fact was taken as
/// a `Bool` equation, and what its reading is. Only where `expected` is an
/// equation at the reading's type, the same one either way round: then
/// reading the fact instead gives the goal. The fact's name comes from the
/// term, a variable whose type is it.
pub(crate) fn bool_equation_note(
    cx: &Ctx,
    term: Option<&Term>,
    expected: &Value,
    found: &Value,
) -> Result<Option<String>> {
    let Some(term) = term else {
        return Ok(None);
    };
    let g = &cx.g();
    let reg = g.env.registry();
    let Some(bool_data) = reg.data(Builtin::Bool) else {
        return Ok(None);
    };
    let Value::Eq(ty, lhs, rhs) = force(g, found.clone())? else {
        return Ok(None);
    };
    if !matches!(force(g, (**ty.rc()).clone())?, Value::Data(d, _) if d == bool_data) {
        return Ok(None);
    }
    // The direct note already says it where the fact is the whole side.
    if let Some(prop) = reading_prop(cx, found)?
        && reads_as(cx, &prop, expected)?
    {
        return Ok(None);
    }
    let literal = |v: &Value| match force(g, v.clone()) {
        Ok(Value::Ctor(d, c, _)) => {
            Some((d, c)) == reg.ctor(Builtin::True) || Some((d, c)) == reg.ctor(Builtin::False)
        }
        _ => false,
    };
    let (test, side) = if literal(&lhs) {
        ((*rhs).clone(), (*lhs).clone())
    } else if literal(&rhs) {
        ((*lhs).clone(), (*rhs).clone())
    } else {
        return Ok(None);
    };
    let bool_ty = Value::Data(bool_data, Vec::new().into());
    let fact = Value::Eq(
        Rc::new(bool_ty).into(),
        Rc::new(test).into(),
        Rc::new(side).into(),
    );
    let Some(prop) = reading_prop(cx, &fact)? else {
        return Ok(None);
    };
    let (Value::Eq(expected_ty, expected_l, expected_r), Value::Eq(prop_ty, prop_l, prop_r)) =
        (force(g, expected.clone())?, force(g, prop.clone())?)
    else {
        return Ok(None);
    };
    // Not where the expected equation is itself a `Bool` test: the fact
    // read is an equation at a data type, which is what reading gives.
    if matches!(force(g, (**expected_ty.rc()).clone())?, Value::Data(d, _) if d == bool_data) {
        return Ok(None);
    }
    let either_way = (conv(g, cx.level(), &prop_l, &expected_l)?
        && conv(g, cx.level(), &prop_r, &expected_r)?)
        || (conv(g, cx.level(), &prop_l, &expected_r)?
            && conv(g, cx.level(), &prop_r, &expected_l)?);
    if !conv(g, cx.level(), &prop_ty, &expected_ty)? || !either_way {
        return Ok(None);
    }
    let fact_conv = |level: usize| conv(g, cx.level(), &cx.types[level], &fact).unwrap_or(false);
    let name = term
        .subterms()
        .filter_map(|(t, binders)| {
            let Term::Var(ix) = t else {
                return None;
            };
            let level = (cx.level() + binders).checked_sub(1 + ix)?;
            (level < cx.level() && fact_conv(level)).then(|| (level, cx.names[level].to_string()))
        })
        // The most recent binding is the name the user just wrote.
        .max_by_key(|(level, _)| *level)
        .map(|(_, name)| name);
    let Some(name) = name else {
        return Ok(None);
    };
    Ok(Some(format!(
        "`{name}` is a test fact, used here as an equation between `Bool`s; `{name}.read` is `{}`",
        cx.show(&prop)
    )))
}

/// For a side of a failed `byComputing`, `shown` with its calls written as
/// calls and `normal` computed: where an `if` in it waits for a test that a
/// named hypothesis settles, the note saying that computing doesn't use one,
/// and what does. A proof's own `if h: c` gives such a hypothesis and is
/// easily taken to decide the program's `if` on the same test (SW-9343).
pub(crate) fn settled_if_note(
    cx: &Ctx,
    shown: Option<&Term>,
    normal: Option<&Term>,
) -> Option<String> {
    if cx.e.only_tested() {
        return None;
    }
    let found = crate::check::within_read_work(&cx.g(), || {
        for t in [shown, normal].into_iter().flatten() {
            for test in waiting_tests(cx, t)? {
                if let Some(name) = settled_by(cx, &test)? {
                    return Ok::<_, Diagnostic>(Some((name, cx.show(&test.says))));
                }
            }
        }
        Ok(None)
    });
    let (name, test) = found.ok()???;
    Some(format!(
        "`{name}` settles the `if` on `{test}`, but computing uses no hypothesis, and a proof's \
         own `if` doesn't decide the program's: write `cases` here, which uses `{name}`"
    ))
}

/// The test an `if` waits for: the proposition it is on, and its opposite.
struct WaitingTest {
    says: Value,
    opposite: Option<Value>,
}

/// The tests of the `if`s in `t`, not under a binder; `&&` and `||`, which
/// are `if`s too, aren't ones.
fn waiting_tests(cx: &Ctx, t: &Term) -> Result<Vec<WaitingTest>> {
    let g = &cx.g();
    let reg = g.env.registry();
    let mut found = Vec::new();
    for (sub, under) in t.subterms() {
        let Term::App(..) = sub else { continue };
        let (Term::Def(f), args) = sub.spine() else {
            continue;
        };
        if under > 0 || args.len() < 4 {
            continue;
        }
        // As written, or computed to the helper that waits for its test.
        if Some(*f) == reg.def(Builtin::ElimDec) || Some(*f) == crate::carry::elim_helper(g) {
            found.push(WaitingTest {
                says: cx.eval(args[0])?,
                opposite: None,
            });
        } else if Some(*f) == reg.def(Builtin::IfThenElse)
            && let Some((TestHead::Def(_), _)) = written_head_args(g, sub)
        {
            let [says, opposite] = [Builtin::True, Builtin::False].map(|b| {
                let (d, c) = reg.ctor(b)?;
                Some(Term::Eq(
                    Some(Rc::new(Term::Data(d, Vec::new()))),
                    Rc::new(args[1].clone()),
                    Rc::new(Term::Ctor(d, c, Vec::new())),
                ))
            });
            if let (Some(says), Some(opposite)) = (says, opposite) {
                found.push(WaitingTest {
                    says: cx.eval(&says)?,
                    opposite: Some(cx.eval(&opposite)?),
                });
            }
        }
    }
    Ok(found)
}

/// The latest hypothesis with a name that says `test` holds, or that it
/// doesn't, as it is or as a reading of it.
fn settled_by(cx: &Ctx, test: &WaitingTest) -> Result<Option<String>> {
    let g = &cx.g();
    let mut props = vec![test.says.clone()];
    props.extend(reading_layers(cx, &test.says)?);
    let mut opposites: Vec<Value> = test.opposite.iter().cloned().collect();
    if let Some(opposite) = &test.opposite {
        opposites.extend(reading_layers(cx, opposite)?);
    }
    let not = g.env.registry().def(Builtin::Not);
    for prop in &props {
        if let Some(not) = not {
            let prop = cx.quote_folded(prop)?;
            opposites.push(cx.eval(&Term::app(Term::Def(not), prop))?);
        }
    }
    props.extend(opposites);
    for level in (0..cx.level()).rev() {
        let Some(name) = cx.name_of_level(level) else {
            continue;
        };
        if name.starts_with(['%', '_']) || !crate::patlet::proposition(cx, &cx.types[level])? {
            continue;
        }
        for prop in &props {
            if conv(g, cx.level(), &cx.types[level], prop)? {
                return Ok(Some(name.to_string()));
            }
        }
    }
    Ok(None)
}

/// For `E-NOT-A-FUNCTION` on `h` applied to an argument, where `h`'s type is
/// a test fact whose reading is a function (`h: xs.all p`, read as `∀ x ∈
/// xs, p x`): the note saying so, and that `.read` gives it.
pub(crate) fn applied_fact_note(cx: &Ctx, ty: &Value) -> Result<Option<String>> {
    let Some(prop) = reading_prop(cx, ty)? else {
        return Ok(None);
    };
    let g = &cx.g();
    if !matches!(force(g, prop.clone())?, Value::Pi(..)) {
        return Ok(None);
    }
    Ok(Some(format!(
        "this is the test fact `{}`, whose reading `{}` is a function: add `.read` before \
         applying it",
        cx.show(ty),
        cx.show(&prop)
    )))
}
