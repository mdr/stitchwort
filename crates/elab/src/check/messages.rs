use super::*;
use crate::case_path::{CasePath, computed_sides};
use stitchwort_core::budget::read_words;
use stitchwort_core::value::{
    quote_as_written, quote_as_written_or, quote_or_proofs_as_written, quote_shown_within_words,
};

impl<'e> Ctx<'e> {
    #[track_caller]
    pub fn error(
        &self,
        code: &'static str,
        message: impl Into<String>,
        label: impl Into<String>,
    ) -> Diagnostic {
        Diagnostic::error(code, message).with_label(self.span, label)
    }

    /// A new metavariable, applied to every variable in scope (except those a
    /// case branch has replaced by a constructor), so its solution may depend
    /// on them.
    pub fn fresh_meta(&self) -> Term {
        let mut term = Term::Meta(self.metas().new_meta(self.span));
        for (level, value) in self.env.iter().enumerate() {
            if matches!(value, Value::Neutral(Head::Var(l, _, _), s) if *l == level && s.is_empty())
            {
                term = Term::app(term, Term::Var(self.level() - 1 - level));
            }
        }
        term
    }

    /// [`Ctx::fresh_meta`], of type `ty`, recorded for unification
    /// ([`stitchwort_core::globals::Meta::ty`]).
    pub fn fresh_meta_of(&self, ty: &Value) -> Term {
        let term = self.fresh_meta();
        let (head, args) = term.spine();
        if let Term::Meta(m) = head {
            self.metas().set_meta_type(*m, ty.clone(), args.len());
            self.metas().set_meta_type_depth(*m, self.level());
            let scope = args.iter().filter_map(|a| match a.strip_loc() {
                Term::Var(ix) => Some(self.level() - 1 - ix),
                _ => None,
            });
            self.metas().set_meta_scope(*m, scope.collect());
        }
        term
    }

    /// [`Ctx::show`], except that the expected type of the declaration's body
    /// is shown as it was written when it is a comparison: `3 < n` rather
    /// than `4 ≤ n`, what `<` computes to (SW-3100).
    pub(super) fn show_expected(&self, expected: &Value) -> String {
        if let Some(written) = self.written_form(expected) {
            return self.show(&written);
        }
        if let Some((_, goal)) = &self.goal
            && written_comparison(&self.g(), goal)
            && let Some(goal) = self.goal_as_written(expected)
        {
            return self.show_term(&goal);
        }
        self.show(expected)
    }

    /// [`Ctx::show_expected`], with `Bool` facts written in full
    /// ([`Ctx::show_full_bool`]).
    pub(super) fn show_expected_full_bool(&self, expected: &Value) -> String {
        if let Some(written) = self.written_form(expected) {
            return self.show_full_bool(&written);
        }
        if let Some((_, goal)) = &self.goal
            && written_comparison(&self.g(), goal)
            && let Some(goal) = self.goal_as_written(expected)
        {
            return self.show_term_full_bool(&goal);
        }
        self.show_full_bool(expected)
    }

    /// The expected type as the user wrote it (`Grid`), when `expected` is
    /// what the type being checked against computes to (`List (List Nat)`):
    /// the two print alike. Error path only.
    pub(super) fn written_form(&self, expected: &Value) -> Option<Value> {
        let written = self.e.decl.written_expected.borrow().clone()?;
        (self.show_unfolded(&written) == self.show(expected)).then_some(written)
    }

    /// The declaration's statement as written, when `expected` is the type
    /// of its whole body, folded or not: `Parse.Reads p spec`, where checking
    /// may have unfolded it to the `∀` it stands for. Error path only, so
    /// the comparison runs aside, on a budget of its own: without the
    /// conversion shortcuts, two equal values with huge normal forms are
    /// compared node by node, and that must not run out the declaration's
    /// budget and turn the mismatch into E-RESOURCE (SW-3660).
    pub(super) fn goal_as_written(&self, expected: &Value) -> Option<Rc<Term>> {
        if let Some(term) = self.arm_goal_as_written(expected) {
            return Some(Rc::new(term));
        }
        let (level, goal) = self.goal.as_ref()?;
        let g = self.g();
        let same = *level == self.level()
            && g.machine.budget.aside(crate::assume::side_limits(), || {
                self.eval(goal).is_ok_and(|v| {
                    stitchwort_core::value::conv(&g, *level, &v, expected).unwrap_or(false)
                })
            });
        same.then(|| goal.clone())
    }

    /// [`Ctx::goal_as_written`] inside a `match` arm: the statement's own
    /// term is read at the arm's variables (`f` is `0` or `Succ g` there, and
    /// `g` is a variable the statement never had), so it is evaluated in the
    /// context as it was where the statement was written, which the arm's
    /// context extends, and read back at the arm's level with calls kept
    /// (SW-7160). `None` where the context is the statement's own (no
    /// variable bound since, none of its variables given a value), or where
    /// `expected` isn't that goal.
    pub(crate) fn arm_goal_as_written(&self, expected: &Value) -> Option<Term> {
        let (level, goal) = self.goal.as_ref()?;
        let prefix = self.env.get(..*level)?;
        let refined = prefix.iter().enumerate().any(|(l, v)| {
            !matches!(v, Value::Neutral(stitchwort_core::value::Head::Var(m, ..), sp)
                if *m == l && sp.is_empty())
        });
        if *level == self.level() && !refined {
            return None;
        }
        let g = self.g();
        let value = eval(&g, prefix, goal).ok()?;
        let same = g.machine.budget.aside(crate::assume::side_limits(), || {
            stitchwort_core::value::conv(&g, self.level(), &value, expected).unwrap_or(false)
        });
        if !same {
            return None;
        }
        stitchwort_core::value::quote_as_written_shown(&g, self.level(), &value).ok()
    }

    /// Whether the declaration body being checked is a proof (its type is a
    /// proposition) or a value, when the head of its written type shows it.
    /// Error path only, so nothing is evaluated: a large or opaque type must
    /// not be forced just to word a note.
    pub(crate) fn body_wants_proof(&self) -> Option<bool> {
        let (_, goal) = self.goal.as_ref()?;
        let g = self.g();
        let mut head: &Term = goal;
        loop {
            match head {
                Term::Loc(_, inner) | Term::Ann(inner, _) => head = inner,
                Term::Pi(_, _, _, cod, _) => head = cod,
                Term::App(function, _, _) => head = function,
                _ => break,
            }
        }
        match head {
            Term::Eq(..) => Some(true),
            Term::Data(d, _) => match g.data(*d).sort() {
                Sort::Prop => Some(true),
                Sort::Type(0) => Some(false),
                Sort::Type(_) => None,
            },
            // A predicate such as `x ≠ y`, or a name for a type of data.
            Term::Def(id) => {
                let mut result = g.def(*id).ty().strip_loc();
                while let Term::Pi(_, _, _, cod, _) = result {
                    result = cod.strip_loc();
                }
                match result {
                    Term::Sort(Sort::Prop) => Some(true),
                    Term::Sort(Sort::Type(0)) => Some(false),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(crate) fn show_term(&self, term: &Term) -> String {
        let g = self.g();
        let names = self.shown_names(false);
        match self.with_taken_proofs_term(term) {
            Some(shown) => pretty::term_for_message_in(&g, self.e, &names, &shown),
            None => pretty::term_for_message_in(&g, self.e, &names, term),
        }
    }

    /// What `show` gives, shown in a message that names it only as something
    /// in the source: the value an error is about, or a function to call. The
    /// error is then no different once a definition with an error in it is
    /// right, so showing it doesn't make the declaration wait for that one
    /// ([`crate::auto::Marks`]), as showing a type or a goal stuck on it does.
    pub(crate) fn only_named<T>(&self, show: impl FnOnce(&Self) -> T) -> T {
        let marks = crate::auto::Marks::of(self.e);
        let shown = show(self);
        marks.put_back(self.e);
        shown
    }

    /// [`Ctx::show_term`], with `Bool` facts written in full
    /// ([`Ctx::show_full_bool`]).
    pub(super) fn show_term_full_bool(&self, term: &Term) -> String {
        let g = self.g();
        let names = self.shown_names(false);
        match self.with_taken_proofs_term(term) {
            Some(shown) => pretty::term_for_message_full_bool_in(&g, self.e, &names, &shown),
            None => pretty::term_for_message_full_bool_in(&g, self.e, &names, term),
        }
    }

    /// For a mismatch of an unknown type constructor applied to an argument
    /// (`_f _a`) with a type (`Pair Nat Bool`), where obligations ask an
    /// interface of the constructor (`Functor _f`): why the instances didn't
    /// say what it is (`unify::by_instance`). The type has no instance of
    /// one of them, or two of them leave different arguments open.
    pub(super) fn former_note(&self, expected: &Value, found: &Value) -> Option<String> {
        let g = self.g();
        let Ok(Value::Neutral(Head::Meta(m), spine)) = force(&g, expected.clone()) else {
            return None;
        };
        let Ok(Value::Data(d, _)) = force(&g, found.clone()) else {
            return None;
        };
        if spine.is_empty() {
            return None;
        }
        // Those set aside too: a comparison resumed while the obligations
        // are retried fails with them out of the list.
        let mut asked =
            crate::interfaces::former_obligations(&g, &self.e.attempt.obligations.borrow(), m)
                .ok()?;
        for found in
            crate::interfaces::former_obligations(&g, &self.e.attempt.set_aside.borrow(), m).ok()?
        {
            if !asked.contains(&found) {
                asked.push(found);
            }
        }
        let instances = &self.e.tables.instances;
        let data = g.data(d);
        let type_name = data.name().rsplit('.').next().unwrap_or(data.name());
        let mut open = Vec::new();
        for (interface, _) in &asked {
            let shown = g.data(*interface).name();
            let shown = shown.rsplit('.').next().unwrap_or(shown).to_string();
            match crate::interfaces::open_argument(&g, instances, *interface, d).ok()? {
                Some(k) => open.push((shown, k)),
                None if crate::arrow_bind::monad(self.e) == Some(*interface) => {
                    return Some(self.monad_callback_note(type_name));
                }
                None => {
                    return Some(format!(
                        "`{type_name}` has no `{shown}` instance, which is what would say which \
                         of its arguments the type constructor leaves open"
                    ));
                }
            }
        }
        let (first, k) = open.first()?;
        let param = self.metas().metas.borrow().get(m)?.param.clone()?;
        let (second, j) = open.iter().find(|(_, j)| j != k)?;
        let params: Vec<String> = data
            .params()
            .iter()
            .chain(data.indices())
            .map(|(x, _)| x.to_string())
            .collect();
        let name = |k: usize| {
            params
                .get(k)
                .cloned()
                .unwrap_or_else(|| format!("{}", k + 1))
        };
        Some(format!(
            "`{type_name}`'s `{first}` instance leaves its argument `{}` open and its `{second}` \
             instance leaves `{}`, so `{param}` isn't worked out from a `{type_name}`: \
             either could be meant",
            name(*k),
            name(*j)
        ))
    }

    /// The note for a value of the plain type `type_name` where a `Monad`'s
    /// applied type `f b` is wanted, as when a callback to `traverse` or
    /// `flatMap` returns no container. It leaves the callee to the notes on
    /// the unknown `f` (its origin), which not every call records, so it is
    /// worded for either.
    pub(super) fn monad_callback_note(&self, type_name: &str) -> String {
        format!(
            "this has to be a value inside a monad (such as `Option {type_name}`), but it is a \
             plain `{type_name}`. If this is a callback to `traverse` or `flatMap` that needs \
             no monad, `map` changes each element; an effect such as `{{Fail}}` goes in the \
             callback's own row, not in a monad"
        )
    }

    /// `error`, which says that `term` isn't a type or a type former, with a
    /// note if its head is a variable that hides an earlier one of the same
    /// name that is: the hidden one may be the one meant.
    #[inline(never)]
    pub(super) fn with_hidden_type_note(&self, term: &Term, error: Diagnostic) -> Diagnostic {
        match self.hidden_type_note(term) {
            Some(note) => error.with_note(note),
            None => error,
        }
    }

    fn hidden_type_note(&self, term: &Term) -> Option<String> {
        let (Term::Var(index), _) = term.spine() else {
            return None;
        };
        let level = self.level().checked_sub(index + 1)?;
        let at = self.scope.iter().rposition(|(_, l)| *l == level)?;
        let name = &self.scope[at].0;
        if self.lookup(name) != Some(level) {
            return None;
        }
        let former = |l: usize| {
            stitchwort_core::check::is_type_former(&self.g(), self.level(), &self.types[l])
                .unwrap_or(false)
        };
        let hides = self.scope[..at]
            .iter()
            .any(|(n, l)| n == name && former(*l));
        if !hides || former(level) {
            return None;
        }
        // In a type's declaration every binder but a field keeps its type as
        // written (a function type's) or its value (a `let`'s).
        let field = self.e.unit.module.phase == crate::module::Phase::Fields
            && self.written[level].is_none()
            && self.lets[level].is_none();
        Some(if field {
            format!(
                "`{name}` here is the field `{name}` above, not the type parameter `{name}`: a \
                 field hides a parameter of the same name from the fields after it. Rename one \
                 of the two"
            )
        } else {
            format!(
                "`{name}` here is the value bound last under that name, not the type `{name}` \
                 bound before it, which it hides. Rename one of the two"
            )
        })
    }

    /// For a type written where a function is wanted, as another language's
    /// constructor is (`numbers.map ToolId`), or applied (`ToolId 3`, with no
    /// `expected`): how a value of it is written. `term` is what was written and
    /// `found` its type.
    pub(crate) fn type_as_function_note(
        &self,
        term: &Term,
        expected: Option<&Value>,
        found: &Value,
    ) -> Option<String> {
        let g = self.g();
        let Term::Data(d, _) = term.strip_loc() else {
            return None;
        };
        let passed = match expected.map(|e| force(&g, e.clone())) {
            // A type with parameters may have been given one too many.
            None if g.data(*d).params().is_empty() => false,
            // A function on types is wanted where one of its parameters is
            // left out (`Monad Nat`).
            Some(Ok(Value::Pi(_, _, from, _, _)))
                if !matches!(force(&g, (*from).clone()), Ok(Value::Sort(_))) =>
            {
                true
            }
            _ => return None,
        };
        if self.e.is_interface(*d) {
            return None;
        }
        if !matches!(force(&g, found.clone()), Ok(Value::Sort(_))) {
            return None;
        }
        let data = g.data(*d);
        let name = self
            .e
            .declared_told(stitchwort_core::pretty::Declaration::Data(*d));
        let not = format!("`{name}` is a type, not a function");
        // How the library builds its own types is no use to a program.
        if self.e.data_key(*d).starts_with("Std.")
            || self.e.abstract_outside(*d).is_some()
            || data.ctors().is_empty()
        {
            return Some(not);
        }
        if !data.record() {
            const LISTED: usize = 4;
            let mut ctors: Vec<String> = (0..data.ctors().len().min(LISTED))
                .map(|c| format!("`{}`", self.e.ctor_told(*d, c)))
                .collect();
            if data.ctors().len() > LISTED {
                ctors.push("others".to_string());
            }
            let list = match ctors.split_last() {
                Some((last, rest)) if !rest.is_empty() => {
                    format!("constructors, {} and {last}", rest.join(", "))
                }
                _ => format!("constructor, {}", ctors.join("")),
            };
            return Some(format!("{not}: its values are made with its {list}"));
        }
        // The fields that a literal has to give.
        let ctor = &data.ctors()[0];
        let fields: Vec<&str> = (0..ctor.fields.len())
            .filter(|k| crate::records::described_field(ctor, *k))
            .filter(|k| self.e.field_default(*d, 0, *k).is_none())
            .map(|k| &*ctor.fields[k].0)
            .collect();
        let given = |fields: &[&str]| {
            let fields: Vec<String> = fields.iter().map(|f| format!("{f} = …")).collect();
            fields.join(", ")
        };
        Some(match fields.split_first() {
            None => format!("{not}: a value of it is a record in braces"),
            Some((first, [])) if passed => {
                format!("{not}: the function that makes one is `{first} => {{ {first} }}`")
            }
            Some((first, rest)) if passed => format!(
                "{not}: a function that makes one is `{first} => {{ {first}, {} }}`",
                given(rest)
            ),
            Some(_) => format!("{not}: a value of it is written `{{ {} }}`", given(&fields)),
        })
    }

    pub(crate) fn mismatch(&self, expected: &Value, found: &Value) -> Diagnostic {
        self.mismatch_of(None, expected, found)
    }

    /// [`Ctx::mismatch`], with the term being compared where the caller has
    /// it: a note names the fact a term was taken as a `Bool` equation
    /// (`Eq.flipped same`), which the types alone don't.
    pub(crate) fn mismatch_of(
        &self,
        term: Option<&Term>,
        expected: &Value,
        found: &Value,
    ) -> Diagnostic {
        // Only here are unknowns told apart by subscripts: two sides are
        // compared, and `unknown_notes` shortens the labels again.
        let store = &self.metas();
        let before = store.label_subscripts.replace(true);
        let d = (self.e).naming_locals(|| self.mismatch_worded(term, expected, found));
        store.label_subscripts.set(before);
        let d = effects::marked_awaiting(self, found, d);
        let d = match effects::could_run_note(self, term, expected, found) {
            Some(note) => d.with_note(note),
            None => d,
        };
        let d = match crate::new_types::holding(self, expected, found) {
            Some(new_type) => d.with_value_of_new(new_type.0),
            None => d,
        };
        let d = match self.safe_number_note(expected, found) {
            Some(note) => d.with_note(note),
            None => d,
        };
        let d = match crate::induct_match::fixed_note(self, expected, found) {
            Some(note) => d.with_note(note),
            None => d,
        };
        match self.shown_proposition_note(term, expected, found) {
            Some(note) => d.with_note(note),
            None => d,
        }
    }

    /// For a proposition that can be decided where a `Text` is expected, as in
    /// `IO.print (a < b)`: how to show it.
    fn shown_proposition_note(
        &self,
        term: Option<&Term>,
        expected: &Value,
        found: &Value,
    ) -> Option<&'static str> {
        let g = self.g();
        let text = |ty| {
            matches!(force(&g, ty), Ok(Value::Data(d, _))
                if g.env.registry().loaded_data(Builtin::Text) == Some(d))
        };
        let shown = matches!(found, Value::Sort(stitchwort_core::Sort::Prop))
            && text(expected.clone())
            && !self.e.only_tested()
            && crate::interfaces::decided(self, term?);
        shown.then_some(
            "a comparison is a proposition unless a `Bool` is asked for, and only the `Bool` can \
             be shown: write the text with it, as in `\"${(a < b: Bool)}\"`",
        )
    }

    /// For a `Nat` where a `SafeNat` is expected, or an `Int` where a
    /// `SafeInt` is: how to make the one of the other.
    fn safe_number_note(&self, expected: &Value, found: &Value) -> Option<&'static str> {
        let g = self.g();
        let is = |value: &Value, which| {
            matches!(force(&g, value.clone()), Ok(Value::Data(d, _))
                if g.env.registry().loaded_data(which) == Some(d))
        };
        if is(expected, Builtin::SafeNat) && is(found, Builtin::Nat) {
            Some(
                "a `Nat` becomes a `SafeNat` with `SafeNat.ofNat`, whose answer is `None` over \
                 2^53 - 1; for a count, `SafeNat.capped xs.length` stops at that and is no `Option`",
            )
        } else if is(expected, Builtin::SafeInt) && is(found, Builtin::Int) {
            Some(
                "an `Int` becomes a `SafeInt` with `SafeInt.ofInt`, whose answer is `None` \
                 further from 0 than 2^53 - 1",
            )
        } else {
            None
        }
    }

    /// Whether `value` is a `Bool` fact `e = True` at the top level: `Some(true)`
    /// when it is shown as the bare test `e`, `Some(false)` when as the
    /// explicit equation `e = True`, and `None` otherwise (SW-7179).
    pub(super) fn bool_true_fact_bare_test(&self, value: &Value) -> Option<bool> {
        let g = self.g();
        let Value::Eq(_, _, rhs) = force(&g, value.clone()).ok()? else {
            return None;
        };
        let Value::Ctor(d, c, _) = force(&g, (*rhs).clone()).ok()? else {
            return None;
        };
        if g.env.registry().ctor(Builtin::True) != Some((d, c)) {
            return None;
        }
        let names = self.shown_names(false);
        match self.with_taken_proofs(value) {
            Some(shown) => pretty::bool_true_fact_bare_test_in(&g, self.e, &names, &shown),
            None => pretty::bool_true_fact_bare_test_in(&g, self.e, &names, value),
        }
    }

    /// `ty`, shown as `shown`, as it is written, where it is an indexed type
    /// with an index that is longer once computed: `IsF (0.25 + 0.25)`, not
    /// `IsF (Float.ofBits (Float.Model.addBits …))`, which no program says. A
    /// number it computes to says more than how it is written.
    fn index_as_written(&self, ty: &Value, shown: &str) -> Option<String> {
        let g = self.g();
        let Value::Data(d, args) = force(&g, ty.clone()).ok()? else {
            return None;
        };
        let indices = g.data(d).indices().len();
        let number = |index: &Value| {
            matches!(
                force(&g, index.clone()),
                Ok(Value::Nat(..) | Value::NatAdd(..))
            )
        };
        let worth = args.iter().rev().take(indices).any(|index| !number(index));
        let written = worth.then(|| self.show_as_written(ty))?;
        (written.chars().count() < shown.chars().count()).then_some(written)
    }

    pub(super) fn mismatch_worded(
        &self,
        term: Option<&Term>,
        expected: &Value,
        found: &Value,
    ) -> Diagnostic {
        crate::trace::mismatch(self, expected, found);
        let mut expected_shown = self.show_expected(expected);
        let mut found_shown = self.show(found);
        let expected_index = self.index_as_written(expected, &expected_shown);
        let found_index = self.index_as_written(found, &found_shown);
        if expected_index.is_some() || found_index.is_some() {
            let expected_index = expected_index.unwrap_or_else(|| expected_shown.clone());
            let found_index = found_index.unwrap_or_else(|| found_shown.clone());
            if expected_index != found_index {
                (expected_shown, found_shown) = (expected_index, found_index);
            }
        }
        // `ran c`, not `ran (x => c x)`, if that is how a side was written.
        if !self.e.only_tested() {
            let named = |side: &Value, shown: &str| {
                let written = || self.show_as_written(side);
                (shown.contains(" => "))
                    .then(written)
                    .filter(|w| crate::goals::only_spells_out(shown, w))
                    .unwrap_or_else(|| shown.to_string())
            };
            let sides = (named(expected, &expected_shown), named(found, &found_shown));
            if sides.0 != sides.1 {
                (expected_shown, found_shown) = sides;
            }
        }
        // `e = True` and its short form `e` are the same proposition, but a
        // mismatch compares them: when both sides are `Bool` facts `e = True`
        // and exactly one is written as the bare test `e` while the other is
        // an explicit equation, show both in full (SW-7179).
        // Read back in full only for such facts, since a side may take a whole
        // allowance of big-number work each time it is read.
        let kinds = (
            self.bool_true_fact_bare_test(expected),
            self.bool_true_fact_bare_test(found),
        );
        let mut full_bool = false;
        if matches!(kinds, (Some(a), Some(b)) if a != b) {
            let expected_full = self.show_expected_full_bool(expected);
            let found_full = self.show_full_bool(found);
            full_bool = (expected_full != expected_shown) != (found_full != found_shown);
            if full_bool {
                expected_shown = expected_full;
                found_shown = found_full;
            }
        }
        if let (Ok(Value::Sort(e)), Ok(Value::Sort(f))) = (
            force(&self.g(), expected.clone()),
            force(&self.g(), found.clone()),
        ) {
            let note = if (e == Sort::Prop) != (f == Sort::Prop) {
                "`Prop` and `Type` are separate universes: a proposition isn't a type of data, \
                 and a type of data isn't a proposition"
            } else {
                "`Type n` lives in `Type (n+1)`; allowing `Type: Type` would make the logic inconsistent"
            };
            return self
                .error(
                    "E-UNIVERSE",
                    "universe mismatch",
                    format!("expected something of type `{expected_shown}`, but this has type `{found_shown}`"),
                )
                .with_note(note);
        }
        if let Some(binders) = self.returns_unrun_computation(expected, found) {
            return self.unrun_computation_mismatch(term, &expected_shown, binders);
        }
        // A long type is shown as declared, and the two sides one above the
        // other with the parts they agree on left out.
        let long = |shown: &str| shown.chars().count() > LONG_MISMATCH;
        // Read back from its value, calls kept: the term itself may hold
        // what elaborating the statement made (`(x => x < h) (n * s)` for
        // `n * s < h`).
        let declared = |shown: &str| {
            let goal = long(shown).then(|| self.goal_as_written(expected))??;
            let value = self.eval(&goal).ok()?;
            let term =
                stitchwort_core::value::quote_as_written_shown(&self.g(), self.level(), &value);
            Some((Rc::new(term.ok()?), value))
        };
        let show_declared = |goal: &Term| match full_bool {
            true => self.show_term_full_bool(goal),
            false => self.show_term(goal),
        };
        // Sides that print the same are compared as they are, for what isn't
        // printed; else what differs is looked for in the type as declared.
        let mut written = None;
        let mut declared_value = None;
        if expected_shown != found_shown
            && let Some((goal, value)) = declared(&expected_shown)
        {
            expected_shown = show_declared(&goal);
            written = Some(goal);
            declared_value = Some(value);
        }
        let unfolded = expected;
        let expected = declared_value.as_ref().unwrap_or(expected);
        // `rule` and `x => rule x` are one function, and so are `x => rule x`
        // and `y => rule y`: neither should look like the difference.
        let form = self.in_one_form(
            expected,
            found,
            written.as_deref(),
            (&expected_shown, &found_shown),
            full_bool,
        );
        if let Some(form) = &form {
            (expected_shown, found_shown) = form.shown.clone();
        }
        let thunk = (form.is_none())
            .then(|| self.thunk_note(expected, found, (&expected_shown, &found_shown)))
            .flatten()
            .or_else(|| crate::call_grouping::note(self, expected, found));
        let alike = expected_shown == found_shown;
        let showing = |also| match &form {
            Some(form) => (
                self.show_term_showing(&form.expected, also, full_bool),
                self.show_term_showing(&form.found, also, full_bool),
            ),
            None if also == pretty::Unprinted::Moves => {
                (self.show_moves(expected), self.show_moves(found))
            }
            None if full_bool => (
                self.show_hidden_full_bool(expected),
                self.show_hidden_full_bool(found),
            ),
            None => (self.show_hidden(expected), self.show_hidden(found)),
        };
        // Two types that print the same may differ only in something the
        // compiler fills in (an implicit argument, a proof): show those.
        let (expected_shown, found_shown, hidden) = if alike {
            let (e, f) = showing(pretty::Unprinted::Hidden);
            if e != f && self.differ_only_in_hidden(expected, found) {
                (e, f, true)
            } else {
                (expected_shown, found_shown, false)
            }
        } else {
            (expected_shown, found_shown, false)
        };
        // Or only in where a computation was moved to another order of its
        // row's abilities, which isn't printed either: a call moved there
        // and back is the call again only once it runs.
        let moves = (!hidden && expected_shown == found_shown)
            .then(|| showing(pretty::Unprinted::Moves))
            .filter(|(e, f)| e != f);
        let moved = moves.is_some();
        let (mut expected_shown, found_shown) = moves.unwrap_or((expected_shown, found_shown));
        if alike
            && !hidden
            && !moved
            && written.is_none()
            && let Some((goal, _)) = declared(&expected_shown)
        {
            expected_shown = show_declared(&goal);
            written = Some(goal);
        }
        let rows = if moved {
            // Whole: leaving out what agrees would leave out the moves.
            Some(format!("{}{expected_shown}{}{found_shown}", ROWS.0, ROWS.1))
        } else {
            (!hidden && (long(&expected_shown) || long(&found_shown)))
                .then(|| self.mismatch_rows(written.as_deref(), expected, found, full_bool))
                .flatten()
        };
        let difference = (rows.is_some() && !moved)
            .then(|| self.folded_difference(written.as_deref(), expected, found))
            .flatten()
            // An unknown not worked out is no mistake to name: it would
            // have been solved had the rest agreed.
            .filter(|found| {
                [&found.left, &found.right]
                    .iter()
                    .all(|part| part.chars().count() <= HEADLINE_PART && !part.starts_with('_'))
            });
        // The other notes are about the type as it is checked.
        let as_declared = expected;
        let expected = unfolded;
        let d = match &rows {
            Some(rows) => {
                let headline = match &difference {
                    Some(found) => {
                        format!("`{}` here, but `{}` is expected", found.right, found.left)
                    }
                    None => "type mismatch".into(),
                };
                self.error(
                    "E-TYPE-MISMATCH",
                    headline,
                    "this has the `found` type below",
                )
                .with_note(rows.clone())
            }
            None => match self.unknown_type_found(found, &expected_shown) {
                Some(d) => d,
                None => self.error(
                    "E-TYPE-MISMATCH",
                    "type mismatch",
                    format!("expected `{expected_shown}`, but this has type `{found_shown}`"),
                ),
            },
        };
        let d = match thunk {
            Some(note) => d.with_note(note),
            None => d,
        };
        let records = crate::record_difference::note(self, expected, found);
        let records_said = records.is_some();
        let d = match records {
            Some(note) => d.with_note(note),
            None => d,
        };
        let d = self.unknown_notes(d, &[&expected_shown, &found_shown], &[expected, found]);
        let d = match self.abilities_note(expected, found) {
            Some(note) => d.with_note(note),
            None => d,
        };
        let d = match self.row_argument_note(expected, found) {
            Some(note) => d.with_note(note),
            None => d,
        };
        let d = self.with_other_abilities_help(d, &[as_declared, expected, found]);
        let d = match self.unrun_in_let_note(term, expected, found) {
            Some(note) => d.with_note(note),
            None => d,
        };
        let d = match crate::field_value::function_and_field_note(self, expected, found) {
            Some(note) => d.with_note(note),
            None => d,
        };
        let d = match self.former_note(expected, found) {
            Some(note) => d.with_note(note),
            None => d,
        };
        let d = match term.and_then(|t| self.type_as_function_note(t, Some(expected), found)) {
            Some(note) => d.with_note(note),
            None => d,
        };
        let d = crate::numbers::explain_header_default(self, d, expected, found);
        let d = match expected {
            Value::Eq(_, a, b) => crate::logic::with_bool_statement_note(self, d, a, b),
            _ => d,
        };
        // The expected type shown as written: say what it computes to.
        let d = match self.written_form(expected) {
            Some(written) => {
                let unfolded = self.show_unfolded(&written);
                let note = format!("`{expected_shown}` is `{unfolded}`");
                // A call shown in notation (`k < n`) is a relation, not a
                // name to explain (see `alias_notes`).
                let named = match &written {
                    Value::Call(id, ..) => {
                        let g = self.g();
                        g.def(*id)
                            .path()
                            .rsplit('.')
                            .next()
                            .is_some_and(|last| expected_shown.contains(last))
                    }
                    _ => true,
                };
                if named
                    && expected_shown != unfolded
                    && unfolded != "…"
                    && !d.notes.contains(&note)
                {
                    d.with_note(note)
                } else {
                    d
                }
            }
            None => d,
        };
        let d = if hidden {
            let d = d.with_note(
                "the two types differ only in arguments the compiler fills in, shown here in \
                 `[brackets]` (an implicit or instance argument; proofs are never compared)",
            );
            crate::rows::explain_header_row(self, d, expected, found)
        } else if moved {
            // To rows with more abilities, or to the same in another order.
            let widened = (self.moves_apart(as_declared, found))
                .filter(|moves| moves.from.len() < moves.to.len());
            match widened {
                Some(moves) => {
                    let sides = ["in the expected type", "in the found one"];
                    d.with_note(moves_note(self, &moves, sides))
                }
                None => d.with_note(MOVES_NOTE),
            }
        } else {
            // The printed sides may hide where they differ: the same text,
            // or parts shown as `…`.
            let unclear = alike
                || expected_shown == found_shown
                || expected_shown.contains('…')
                || found_shown.contains('…');
            // Not when the rows already show both differing parts whole.
            let shown_in_rows = |found: &pretty::Difference| {
                rows.as_deref()
                    .and_then(|rows| rows.strip_prefix(ROWS.0)?.split_once(ROWS.1))
                    .is_some_and(|(e, f)| e.contains(&found.left) && f.contains(&found.right))
            };
            let note = (unclear && difference.is_none())
                .then(|| self.first_difference(expected, found))
                .flatten()
                .filter(|found| !shown_in_rows(found))
                .map(difference_note);
            let mut said = records_said || note.is_some();
            let d = match note {
                Some(note) => d.with_note(note),
                None => d,
            };
            let notes = d.notes.len();
            let d = self.with_moved_note(d, as_declared, expected, found);
            let d = if alike || expected_shown == found_shown {
                self.with_alike_updates_note(d, &[expected, found])
            } else {
                d
            };
            said |= d.notes.len() > notes;
            let unprinted = (unclear && !said)
                .then(|| self.captured_difference(as_declared, found))
                .flatten()
                .or_else(|| {
                    (alike && !said).then(|| {
                        self.unprinted_difference(as_declared, found, form.as_ref(), "types")
                    })?
                });
            match unprinted {
                Some(note) => d.with_note(note),
                None => d,
            }
        };
        let d = match crate::data_auto::auto_mismatch_note(self, expected, found) {
            Some(note) => d.with_note(note),
            None => d,
        };
        let d = if bool_function_found_prop(&expected_shown, &found_shown) {
            d.with_note(format!(
                "a comparison such as `<` in a function written without its type is a `Prop`, \
                 since nothing asked for a `Bool`: annotate it, `let f: {expected_shown} := …`, \
                 or write the function where a `Bool` function is expected"
            ))
        } else {
            d
        };
        let d = if !bool_function_found_prop(&expected_shown, &found_shown)
            && bool_found_prop(&expected_shown, &found_shown)
        {
            d.with_note(
                "a comparison such as `<` in a lambda written without its result type is a \
                 `Prop`, since nothing asked for a `Bool`: annotate it, `n => (9 < n: Bool)`",
            )
        } else {
            d
        };
        let d = if ne_read_as_prop_here(self, expected, found, &expected_shown, &found_shown) {
            d.with_note(NE_AS_PROP_NOTE)
        } else {
            d
        };
        let read = crate::reading::read_note(self, expected, found);
        let reads_as_expected = matches!(read, Ok(Some(_)));
        let d = match read {
            Ok(Some(note)) => d.with_note(note),
            _ => d,
        };
        let d = match crate::reading::under_head_note(self, expected, found) {
            Ok(Some(note)) => d.with_note(note),
            _ => d,
        };
        let d = match crate::reading::bool_equation_note(self, term, expected, found) {
            Ok(Some(note)) => d.with_note(note),
            _ => d,
        };
        let d = match self.half_proved_note(expected, found) {
            Some(note) => d.with_note(note),
            None => d,
        };
        let wrapping = term.and_then(|t| {
            let shown = || self.only_named(|cx| cx.show_term(t));
            self.wrapping_note(shown, expected, found)
        });
        let d = match wrapping {
            Some(note) => d.with_note(note),
            None => d,
        };
        // What an alias stands for helps against an expected type shown
        // unfolded, not against the statement as written.
        let mut notes = Vec::new();
        if written.is_none() {
            self.alias_notes(expected, found, ALIAS_NOTE_DEPTH, &mut notes);
        }
        let d = notes.into_iter().fold(d, |d, note| d.with_note(note));
        let d = self.with_opaque_notes(d, &[expected, found]);
        let d = self.with_text_fallback_label(d, expected, found);
        // The declaration's own statement is the user's text already.
        // Not where the sides differ only in what is hidden: the written
        // form hides it as well.
        let d = if rows.is_none() && !hidden {
            // In an arm the statement's text is not the arm's goal.
            let own_goal = self.arm_goal_as_written(expected).is_none()
                && self.goal_as_written(expected).is_some();
            let d = if own_goal {
                d
            } else {
                self.with_equation_as_written_note(d, expected, &expected_shown, full_bool)
            };
            self.with_equation_as_written_note(d, found, &found_shown, full_bool)
        } else {
            d
        };
        // `.read` is all it takes: that a `match` left its test in the fact
        // (`h: n == 5`) isn't what is wrong.
        match reads_as_expected {
            true => d,
            false => self.unrefined_hint(d, expected, found),
        }
    }

    /// The two sides with functions written in one form
    /// ([`pretty::in_one_form`]), if that changes how they are `shown`: the
    /// binders of the found side too are renamed where the sides then print
    /// the same. `declared` is the expected side where it is shown as the
    /// statement declares it. Error path only, and not for an error nobody
    /// reads.
    fn in_one_form(
        &self,
        expected: &Value,
        found: &Value,
        declared: Option<&Term>,
        shown: (&str, &str),
        full_bool: bool,
    ) -> Option<OneForm> {
        // Only a lambda has another form, and it is only worth reading the
        // sides back again where they are calls of one function.
        let head = |text: &str| text.split_whitespace().next().map(str::to_string);
        if shown.0 == shown.1
            || !(shown.0.contains("=>") || shown.1.contains("=>"))
            || head(shown.0) != head(shown.1)
            || self.e.only_tested()
            || self.e.decl.known_arms.failure_undone()
        {
            return None;
        }
        let g = self.g();
        let read = |side: &Value| {
            let written = self.with_taken_proofs(side);
            pretty::shown(&g, self.level(), written.as_ref().unwrap_or(side)).ok()
        };
        let e = match declared {
            Some(term) => term.clone(),
            None => read(self.written_form(expected).as_ref().unwrap_or(expected))?,
        };
        let f = read(found)?;
        let show = |t: &Term| match full_bool {
            true => self.show_term_full_bool(t),
            false => self.show_term(t),
        };
        // A side shown in words of its own (the statement as it was written)
        // keeps them.
        if show(&e) != shown.0 || show(&f) != shown.1 {
            return None;
        }
        let form = |names| {
            let (expected, found) = pretty::in_one_form(&g, &e, &f, names)?;
            let shown = (show(&expected), show(&found));
            Some(OneForm {
                expected,
                found,
                shown,
            })
        };
        form(true)
            .filter(|form| form.shown.0 == form.shown.1)
            .or_else(|| form(false))
    }

    /// For two sides, as `shown`, that differ only in `() => run ()` against
    /// `run`: the library's theorem that the two are equal, found by its mark
    /// ([`crate::attributes::THUNK_ETA`]), and the `rewrite` that makes `a`
    /// the other. Error path only.
    fn thunk_note(&self, a: &Value, b: &Value, shown: (&str, &str)) -> Option<String> {
        if !(shown.0.contains("=>") || shown.1.contains("=>"))
            || self.e.only_tested()
            || self.e.decl.known_arms.failure_undone()
        {
            return None;
        }
        let g = self.g();
        let read = |side| pretty::shown(&g, self.level(), side).ok();
        let (run, lambda_first) = pretty::thunk_apart(&g, &read(a)?, &read(b)?)?;
        let marked = (self.e.library_index()?).marked(crate::attributes::THUNK_ETA);
        let (theorem, _) = marked.first()?;
        let theorem = theorem.strip_prefix("Std.").unwrap_or(theorem);
        let back = if lambda_first { "" } else { "<- " };
        let run = self.show_term(&run);
        // A call or a lambda, as an argument.
        let given = match run.contains(' ') {
            true => format!("({run})"),
            false => run.clone(),
        };
        Some(format!(
            "a thunk that only runs `{run}` isn't equal to it by computing, but \
             `{theorem} {given}` proves that it is: `rewrite {back}{theorem} {given} then …`"
        ))
    }

    /// What two `match`es shown alike in `a` and `b`, as written or else as
    /// computed, are given that differs ([`crate::shown_apart::captured`]).
    /// Error path only.
    fn captured_difference(&self, a: &Value, b: &Value) -> Option<String> {
        if self.e.only_tested() || self.e.decl.known_arms.failure_undone() {
            return None;
        }
        let written = || Some((self.quote_shown_for_note(a)?, self.quote_shown_for_note(b)?));
        let differ = |(a, b): (Term, Term)| crate::shown_apart::captured(self, &a, &b);
        (written().and_then(differ)).or_else(|| self.read_for_difference(a, b).and_then(differ))
    }

    /// Where two sides that print the same first differ, shown with what
    /// isn't printed ([`pretty::unprinted_difference_in`]): as written, or
    /// else as computed. Error path only.
    fn unprinted_difference(
        &self,
        expected: &Value,
        found: &Value,
        form: Option<&OneForm>,
        what: &str,
    ) -> Option<String> {
        if self.e.only_tested() || self.e.decl.known_arms.failure_undone() {
            return None;
        }
        let g = self.g();
        let names = self.shown_names(false);
        let differ = |x: &Term, y: &Term| pretty::unprinted_difference_in(&g, self.e, &names, x, y);
        let written = || match form {
            Some(form) => differ(&form.expected, &form.found),
            None => differ(
                &self.quote_shown_for_note(expected)?,
                &self.quote_shown_for_note(found)?,
            ),
        };
        let computed = || {
            let (x, y) = self.read_for_difference(expected, found)?;
            differ(&x, &y)
        };
        let (difference, also) = written().or_else(computed)?;
        let shown = match also {
            pretty::Unprinted::Hidden => {
                "arguments the compiler fills in, shown here in `[brackets]`"
            }
            pretty::Unprinted::Moves => {
                "moves of a computation to other abilities, shown here as `(… as {…})`"
            }
        };
        Some(format!(
            "the two {what} print the same; they first differ at `{}` against `{}`, in {shown}",
            difference.left, difference.right
        ))
    }

    /// `d` with a note, where `expected` and `found` differ in a program that
    /// only one of them moves to more abilities ([`moved_note`]), and with the
    /// `@[auto.help]` of the definition that it is given to: `Sql.outcomeAtFrom`
    /// of a service that never reads the clock (SW-8547). Only of one that the
    /// type calls as it is written, `as_declared` for the expected one: the
    /// reader has not seen what `Sql.WorkerSteps` calls.
    pub(super) fn with_moved_note(
        &self,
        d: Diagnostic,
        as_declared: &Value,
        expected: &Value,
        found: &Value,
    ) -> Diagnostic {
        match self.moved_on_one_side(expected, found) {
            Some(moved) => {
                let tried = crate::moved_loop::tried_moved(self, expected);
                let d = d.with_note(moved_note(&moved, tried));
                let side = NoteSide::new(if moved.in_first { as_declared } else { found });
                let calls = |id| {
                    (self.shown_of(&side)).is_some_and(|written| {
                        (written.subterms()).any(|(t, _)| matches!(t, Term::Def(d) if *d == id))
                    })
                };
                let helps = |id: &&stitchwort_core::DefId| self.has_help(**id) && calls(**id);
                match moved.within.iter().find(helps) {
                    Some(id) => self.help_of(*id, d),
                    None => d,
                }
            }
            None => d,
        }
    }

    /// An equation is shown with both sides computed (`kn 1 = 1` as
    /// `1 = 1`): say what it was, when that differs. Only an equation
    /// itself, whose sides are what a reader would try to match.
    pub(super) fn with_equation_as_written_note(
        &self,
        d: Diagnostic,
        side: &Value,
        shown: &str,
        full_bool: bool,
    ) -> Diagnostic {
        if !matches!(force(&self.g(), side.clone()), Ok(Value::Eq(..))) || self.all_computed(side) {
            return d;
        }
        let written = if full_bool {
            self.show_as_written_full_bool(side)
        } else {
            self.show_as_written(side)
        };
        let note = format!("`{written}` as written");
        // Not when a note already quotes it (the false statement's).
        let quoted = format!("`{written}`");
        if written == shown || written.contains('…') || d.notes.iter().any(|n| n.contains(&quoted))
        {
            return d;
        }
        d.with_note(note)
    }

    /// Whether `side`, an equation, is one between constructors without
    /// arguments, calls kept: `True = True` for `3 ≤ 4`, whose test was computed
    /// before it got here, so nobody wrote it.
    fn all_computed(&self, side: &Value) -> bool {
        let bare = |t: &Term| matches!(t.strip_loc(), Term::Ctor(_, _, args) if args.is_empty());
        let written = stitchwort_core::value::quote_as_written_shown(&self.g(), self.level(), side);
        matches!(written.as_ref().map(Term::strip_loc), Ok(Term::Eq(_, a, b)) if bare(a) && bare(b))
    }

    /// Where `expected` and `found` first differ as written, calls kept
    /// folded: in the forms shown, or else after unfolding each side to its
    /// outermost layer (`Parse.Reads p s` and `Parse.ReadsIn inv q s` both
    /// to a `∀`). Unlike [`Ctx::first_difference`], this never shows what
    /// a call computes to, which for a parser or a handler is its runtime
    /// form. Error path only.
    pub(super) fn folded_difference(
        &self,
        written: Option<&Term>,
        expected: &Value,
        found: &Value,
    ) -> Option<pretty::Difference> {
        let g = self.g();
        let level = self.level();
        let quote = |v: &Value| pretty::shown(&g, level, v).ok();
        let names = self.shown_names(false);
        let differ = |x: &Term, y: &Term| {
            pretty::first_difference_in(&g, self.e, &names, x, y)
                .filter(|d| d.left != d.right && d.left != "…" && d.right != "…")
        };
        let shown = || {
            let e = match written {
                Some(t) => t.clone(),
                None => quote(expected)?,
            };
            differ(&e, &quote(found)?)
        };
        let forced = || {
            let e = force(&g, expected.clone()).ok()?;
            let f = force(&g, found.clone()).ok()?;
            differ(&quote(&e)?, &quote(&f)?)
        };
        shown().or_else(forced)
    }

    /// The `expected:` and `found:` rows of a long mismatch, with the parts
    /// the two agree on as `…`; the expected side as `written` when there
    /// is that form. `None` if a side can't be read back.
    pub(super) fn mismatch_rows(
        &self,
        written: Option<&Term>,
        expected: &Value,
        found: &Value,
        full_bool: bool,
    ) -> Option<String> {
        let g = self.g();
        let quote = |v| pretty::shown(&g, self.level(), v).ok();
        let e = match written {
            Some(t) => t.clone(),
            None => quote(expected)?,
        };
        let f = quote(found)?;
        // Not renamed: a name of a binder is the reader's own.
        let (e, f) = pretty::in_one_form(&g, &e, &f, false).unwrap_or((e, f));
        let (e, f) = pretty::elide_agreeing(&g, &e, &f);
        let show = |t: &Term| {
            if full_bool {
                self.show_term_full_bool(t)
            } else {
                self.show_term(t)
            }
        };
        Some(format!("{}{}{}{}", ROWS.0, show(&e), ROWS.1, show(&f)))
    }

    /// Points at the text pattern that made a value of a not yet known type
    /// a `Text` (SW-3295), if the declaration has one: when the error is at
    /// a use of a variable the pattern fixed, whichever side is the `Text`
    /// (SW-3315); otherwise only when `Text` is expected, since a found
    /// `Text` is as likely a string literal unrelated to the pattern, and
    /// the solved unknown can't be told from any other `Text` (SW-3312).
    pub(super) fn with_text_fallback_label(
        &self,
        d: Diagnostic,
        expected: &Value,
        found: &Value,
    ) -> Diagnostic {
        let Some(&first) = self.e.decl.text_fallbacks.borrow().first() else {
            return d;
        };
        let at_use = self
            .e
            .decl
            .text_fixed_uses
            .borrow()
            .iter()
            .find(|(used, _)| *used == self.span)
            .map(|&(_, pattern)| pattern);
        let g = self.g();
        let is_text = |v: &Value| {
            matches!(force(&g, v.clone()), Ok(Value::Data(t, _))
                if g.env.registry().data(Builtin::Text) == Some(t))
        };
        let at = match at_use {
            Some(pattern) if is_text(expected) != is_text(found) => pattern,
            _ if is_text(expected) && !is_text(found) => first,
            _ => return d,
        };
        d.with_label(at, TEXT_FALLBACK_LABEL)
    }

    /// [`Self::with_text_fallback_label`] for an error made at `at`, a use
    /// of a variable, without a mismatch of two types to look at.
    pub(crate) fn with_text_fixed_use_label(&self, d: Diagnostic, at: Span) -> Diagnostic {
        let uses = self.e.decl.text_fixed_uses.borrow();
        match uses.iter().find(|(used, _)| *used == at) {
            Some(&(_, pattern)) => d.with_label(pattern, TEXT_FALLBACK_LABEL),
            None => d,
        }
    }

    /// Whether `expected` and `found` differ somewhere that no solution of
    /// an unknown could mend. Solves nothing: what the comparison solved is
    /// taken back.
    pub(super) fn differ_beyond_unknowns(&self, expected: &Value, found: &Value) -> bool {
        self.clash_beyond_unknowns(expected, found).unwrap_or(false)
    }

    /// [`Self::differ_beyond_unknowns`], or the error that ended the comparison.
    fn clash_beyond_unknowns(&self, expected: &Value, found: &Value) -> Result<bool> {
        let mark = self.e.attempt.mark();
        let clash = crate::unify::unify_what_agrees(&self.u(), self.level(), expected, found);
        self.e.restore_attempt(mark);
        Ok(clash?.any)
    }

    /// Whether `expected` and `found` are built from different type formers
    /// (`Int` and a function type, say), so that no solution of an unknown
    /// inside either would make them agree. A head that is computed, stuck
    /// or an unknown itself settles nothing.
    pub(super) fn heads_clash(&self, expected: &Value, found: &Value) -> bool {
        let g = self.g();
        let tag = |v: &Value| -> Option<String> {
            match force(&g, v.clone()).ok()? {
                Value::Sort(_) => Some("sort".into()),
                Value::Pi(..) => Some("pi".into()),
                Value::Data(id, _) => Some(format!("data{id:?}")),
                Value::Eq(..) => Some("eq".into()),
                _ => None,
            }
        };
        matches!((tag(expected), tag(found)), (Some(a), Some(b)) if a != b)
    }

    /// For a mismatch of function types, `A → B` expected and `A → C` found
    /// (with one explicit parameter or several), where `C` is a computation
    /// over the empty row and `B` isn't a computation: the names of
    /// `found`'s parameters. That is a handler's `resume` kept as a function
    /// to a value (in a field, a list, a `State`), or any function declared
    /// to return a computation passed where a pure one is wanted. A
    /// computation that performs nothing is run where a value is expected,
    /// but a function returning one isn't converted, so the message has to
    /// say to call it.
    pub(super) fn returns_unrun_computation(
        &self,
        expected: &Value,
        found: &Value,
    ) -> Option<Vec<Name>> {
        let g = self.g();
        let comp = g.env.registry().loaded_data(Builtin::Comp)?;
        let mut binders = Vec::new();
        let mut wanted = force(&g, expected.clone()).ok()?;
        let mut given = force(&g, found.clone()).ok()?;
        loop {
            match (wanted, given) {
                (
                    Value::Pi(_, Icit::Explicit, _, want, _),
                    Value::Pi(binder, Icit::Explicit, _, give, _),
                ) => {
                    binders.push(binder);
                    wanted = force(&g, want.apply(&g, Value::dummy_var()).ok()?).ok()?;
                    given = force(&g, give.apply(&g, Value::dummy_var()).ok()?).ok()?;
                }
                (Value::Pi(..), _) => return None,
                (Value::Data(d, _), _) if d == comp => return None,
                (_, Value::Data(d, args)) if d == comp && args.len() == 3 => {
                    let row = effects::decode(self, &args[0]).ok()??;
                    let empty = row.labels.is_empty()
                        && row.tail.is_none()
                        && !row.partial
                        && row.div.is_none();
                    return (empty && !binders.is_empty()).then_some(binders);
                }
                _ => return None,
            }
        }
    }

    /// The `E-TYPE-MISMATCH` for [`Ctx::returns_unrun_computation`]: it
    /// describes the found type in words, since the empty-row computation
    /// type has no short form to print (`{} a` would read as `a`), and shows
    /// the function to write instead when `term` is a name.
    fn unrun_computation_mismatch(
        &self,
        term: Option<&Term>,
        expected_shown: &str,
        binders: Vec<Name>,
    ) -> Diagnostic {
        let named = |term: &&Term| matches!(term.strip_loc(), Term::Var(_) | Term::Def(_));
        let name = term
            .filter(named)
            .map(|term| self.only_named(|cx| cx.show_term(term)))
            .filter(|shown| {
                !shown.is_empty()
                    && shown
                        .chars()
                        .all(|c| c.is_alphanumeric() || c == '.' || c == '_')
            });
        let subject = match &name {
            Some(name) => format!("`{name}`"),
            None => "this function".to_string(),
        };
        // A definition's parameters have the names its author gave them. A
        // local function's are whatever the type it came from had (a
        // handler's continuation gets the library's), so those aren't shown.
        let declared = term.is_some_and(|term| matches!(term.strip_loc(), Term::Def(_)));
        let usable = |binder: &Name| {
            binder.chars().next().is_some_and(char::is_alphabetic)
                && binder.chars().all(char::is_alphanumeric)
        };
        let xs: Vec<String> = if declared && binders.iter().all(usable) {
            binders.iter().map(|binder| binder.to_string()).collect()
        } else if let [_] = binders[..] {
            vec!["answer".to_string()]
        } else {
            (1..=binders.len()).map(|i| format!("x{i}")).collect()
        };
        let f = name.as_deref().unwrap_or("f");
        let (x, lambda) = (xs.join(" "), xs.join(" => "));
        self.error(
            "E-TYPE-MISMATCH",
            "type mismatch",
            format!(
                "expected `{expected_shown}`, but {subject} returns a computation still to be \
                 run, not its result"
            ),
        )
        .with_note(format!(
            "a computation that performs no abilities is run for its result where a value is \
             expected, but a function that returns one isn't taken as a function that returns \
             the value. Write a function that calls it: `{lambda} => {f} {x}`"
        ))
    }

    /// For a function that performs abilities the expected type's closed row
    /// doesn't have: which, and what that row allows.
    fn abilities_note(&self, expected: &Value, found: &Value) -> Option<String> {
        let (missing, allowed) = effects::abilities_not_allowed(self, expected, found).ok()??;
        let list = |names: &[String]| {
            let names: Vec<String> = names.iter().map(|n| format!("`{n}`")).collect();
            crate::scope::or_list(&names).replacen(" or ", " and ", 1)
        };
        let missing = list(&missing);
        Some(format!(
            "this function may perform {missing}, and one used here may perform only {}, whatever \
             the enclosing function may: perform {missing} before or after, or handle that \
             inside the function",
            list(&allowed)
        ))
    }

    /// `d`, about types of which one is `types`, with the `@[auto.help]` of a
    /// definition that one is a call of, if the call's own row has abilities.
    /// `Sql.Steps rule prog` lets the abilities of `prog` be named in an
    /// implicit row, and is meant for one that has none but those in its
    /// type: a `prog` that reads the clock is accepted, prints the same, and
    /// no law fits it (SW-8836).
    pub(crate) fn with_other_abilities_help(&self, d: Diagnostic, types: &[&Value]) -> Diagnostic {
        let g = self.g();
        let row = g.env.registry().data(Builtin::Row);
        let named = types.iter().find_map(|ty| {
            let Value::Call(id, spine, _) = ty else {
                return None;
            };
            if !self.has_help(*id) {
                return None;
            }
            let mut params = g.def(*id).ty().strip_loc();
            for given in spine.iter() {
                let (Term::Pi(_, _, dom, rest, _), stitchwort_core::value::Elim::App(given, icit)) =
                    (params, given)
                else {
                    return None;
                };
                if icit.is_implicit()
                    && matches!(dom.strip_loc(), Term::Data(d, _) if Some(*d) == row)
                    && let Ok(Some(row)) = effects::decode_row_value(self, given)
                    && !row.labels.is_empty()
                {
                    return Some(*id);
                }
                params = rest.strip_loc();
            }
            None
        });
        match named {
            Some(id) => self.help_of(id, d),
            None => d,
        }
    }

    /// For a mismatch between two types that differ in a row given as an
    /// argument, `T e` expected and `T {A | _}` found: that the value
    /// performs `A`, which a row variable can't be made to hold, and that
    /// abilities go on a function's arrow. The label is at the value (one
    /// element of a list of handlers, say), so it says which one performs
    /// the ability.
    pub(super) fn row_argument_note(&self, expected: &Value, found: &Value) -> Option<String> {
        let g = self.g();
        let (Value::Data(d, wanted), Value::Data(e, given)) = (
            force(&g, expected.clone()).ok()?,
            force(&g, found.clone()).ok()?,
        ) else {
            return None;
        };
        if d != e || wanted.len() != given.len() {
            return None;
        }
        let ops = g.env.registry().ctor(Builtin::RowOps)?;
        for (want, have) in wanted.iter().zip(given.iter()) {
            let (Value::Neutral(Head::Var(..), spine), Value::Ctor(rd, rc, fields)) =
                (force(&g, want.clone()).ok()?, force(&g, have.clone()).ok()?)
            else {
                continue;
            };
            if !spine.is_empty() || (rd, rc) != ops {
                continue;
            }
            let performed = effects::decode(self, fields.first()?).ok()??;
            if performed.labels.is_empty() {
                continue;
            }
            let abilities = performed
                .labels
                .iter()
                .map(|label| effects::ability_name(self, label))
                .collect::<Vec<_>>()
                .join(", ");
            let (variable, row) = (self.show(want), self.show(have));
            return Some(format!(
                "this performs `{abilities}`: its row is `{row}`, where `{variable}` is expected. A \
                 row variable stands for whatever row its user chooses, so a value that performs \
                 an ability of its own doesn't fit it, and a row can't be written in its place. \
                 Abilities go on a function's arrow: write a function that performs \
                 `{abilities}` (`A → {{{abilities}}} B`) where this value is used"
            ));
        }
        None
    }

    /// For a variable of a `let` that holds a computation where its result
    /// is expected, `Option Nat` expected and `Option ({Ask} Nat)` found:
    /// that the `let`'s value kept it, since nothing beside the call said a
    /// type (docs/syntax.md, "Blocks"), and the type to write on the `let`.
    fn unrun_in_let_note(
        &self,
        term: Option<&Term>,
        expected: &Value,
        found: &Value,
    ) -> Option<String> {
        let Term::Var(ix) = term?.strip_loc() else {
            return None;
        };
        let level = self.level().checked_sub(ix + 1)?;
        self.lets.0.get(level)?.as_ref()?;
        let performed = self.unrun_inside(expected, found, 0)?;
        let name = self.only_named(|cx| cx.show_term(&Term::Var(*ix)));
        let ty = self.show(expected);
        Some(format!(
            "`{name}` holds the computation `{performed}`, not its result: in the value of a \
             `let` with no type, nothing says that the call inside it is to be run, so it is \
             kept as it is. Write the type and it is run there: `let {name}: {ty} := …`"
        ))
    }

    /// The type, as shown, of the computation that performs an ability in
    /// `found` where `expected` has its result, if that is all that differs
    /// in the first data type argument that does.
    ///
    /// Depth: `depth`, at most [`UNRUN_DEPTH`].
    fn unrun_inside(&self, expected: &Value, found: &Value, depth: usize) -> Option<String> {
        const UNRUN_DEPTH: usize = 8;
        let g = self.g();
        let same = |a: &Value, b: &Value| {
            let quoted = |v| quote_unfolded(&g, self.level(), v).ok();
            matches!((quoted(a), quoted(b)), (Some(a), Some(b)) if crate::matching::same(&a, &b))
        };
        if effects::comp_parts(self, expected).ok()?.is_some() {
            return None;
        }
        if let Some((row, result)) = effects::comp_parts(self, found).ok()? {
            return (!row.labels.is_empty() && same(expected, &result)).then(|| self.show(found));
        }
        let (Value::Data(d, wanted), Value::Data(e, given)) = (
            force(&g, expected.clone()).ok()?,
            force(&g, found.clone()).ok()?,
        ) else {
            return None;
        };
        if d != e || wanted.len() != given.len() || depth == UNRUN_DEPTH {
            return None;
        }
        (wanted.iter().zip(given.iter()))
            .find(|(want, have)| !same(want, have))
            .and_then(|(want, have)| self.unrun_inside(want, have, depth + 1))
    }

    /// Whether `shown`, the types `values` as printed, name an unknown that
    /// nothing has worked out ([`Diagnostic::shows_unknown`]).
    pub(crate) fn shows_unknown(&self, shown: &[&str], values: &[&Value]) -> bool {
        self.unknown_notes(Diagnostic::error("E-TYPE-MISMATCH", ""), shown, values)
            .shows_unknown()
    }

    /// A note for each unknown printed as `_name` in `shown` whose origin is
    /// recorded ([`stitchwort_core::globals::Meta::origin`]): what it stands
    /// for, so that the message doesn't leave `_name` unexplained.
    pub(super) fn unknown_notes(
        &self,
        d: Diagnostic,
        shown: &[&str],
        values: &[&Value],
    ) -> Diagnostic {
        let (d, any) = self.unknowns_explained(d, shown, values);
        if any { d.with_unknown_shown() } else { d }
    }

    /// [`Self::unknown_notes`], and whether `shown` names an unknown, which the
    /// error isn't marked with.
    fn unknowns_explained(
        &self,
        mut d: Diagnostic,
        shown: &[&str],
        values: &[&Value],
    ) -> (Diagnostic, bool) {
        let mut seen = Vec::new();
        let mut present: Vec<(usize, String)> = Vec::new();
        let mut clashes = None;
        let mut heads = None;
        let mut plain: Vec<(String, String)> = Vec::new();
        let mut noted: Vec<(usize, String, String)> = Vec::new();
        for value in values {
            let read = self.within_words(|| crate::interfaces::scanned(self, value));
            let Ok(Some(term)) = read else {
                continue;
            };
            let Ok(term) = self.e.zonk_keeping(&term, self.level(), &|_| true) else {
                continue;
            };
            let names = self.shown_names(false);
            // The heads of the applications met: each is a sub-term too,
            // met again without its arguments.
            let mut heads_met: Vec<*const Term> = Vec::new();
            for (t, under) in term.subterms() {
                if !matches!(t, Term::Meta(_) | Term::App(..)) {
                    continue;
                }
                let (head, args) = t.spine();
                let Term::Meta(m) = head else { continue };
                if heads_met.contains(&std::ptr::from_ref(head)) {
                    continue;
                }
                heads_met.push(head);
                // The binders in the value aren't named here: an instance's
                // type that mentions one isn't found in the message below,
                // and gets no note.
                let mut names = names.clone();
                names.extend((0..under).map(|_| Name::from("%bound")));
                let Some(name) = stitchwort_core::Shown::unknown(self.e, *m, &names, &args) else {
                    continue;
                };
                if self.metas().meta_param_label(*m).is_none() {
                    continue;
                }
                let instance = self.metas().meta_instance(*m).is_some();
                let printed = shown.iter().any(|s| {
                    s.match_indices(&name).any(|(i, _)| {
                        !s[i + name.len()..]
                            .starts_with(|c: char| c.is_alphanumeric() || c == '_' || c == '\'')
                            && !s[i + name.len()..].starts_with(|c| ('₀'..='₉').contains(&c))
                    })
                });
                if !printed || seen.contains(m) || self.g().meta_solution(*m).is_some() {
                    continue;
                }
                seen.push(*m);
                if !instance {
                    present.push((*m, name.clone()));
                }
                if let Some(origin) = self.metas().meta_origin(*m) {
                    // Where the types are built from different type formers,
                    // or one's abilities have no place in the other's row,
                    // no solution of the unknown would mend the mismatch, so
                    // saying it is not worked out only distracts from it.
                    // The name would then stand unexplained, so it is
                    // printed as the bare `_`.
                    if *heads.get_or_insert_with(|| {
                        values.len() == 2
                            && (self.heads_clash(values[0], values[1])
                                || matches!(
                                    effects::abilities_not_allowed(self, values[0], values[1]),
                                    Ok(Some(_))
                                ))
                    }) {
                        present.retain(|(o, _)| o != m);
                        plain.push((name.clone(), "_".to_string()));
                        continue;
                    }
                    // Where they clash elsewhere, giving it isn't the fix,
                    // so the advice is left out.
                    let origin: &str = &origin;
                    let origin = match origin.split_once("; give it with") {
                        Some((what, _))
                            if *clashes.get_or_insert_with(|| {
                                values.len() == 2
                                    && self.differ_beyond_unknowns(values[0], values[1])
                            }) =>
                        {
                            what
                        }
                        _ => origin,
                    };
                    d = d.with_note(format!("`{name}` is {origin}"));
                    noted.push((*m, name.clone(), origin.to_string()));
                }
            }
        }
        // Two unknowns with the same origin (the `a` of two `List`s) have
        // the same note, so a label says where each was made.
        for (m, name, origin) in &noted {
            let twins = noted.iter().filter(|(_, _, o)| o == origin).count();
            let span = self.metas().metas.borrow()[*m].span;
            if twins > 1 && span != self.span {
                d = d.with_label(span, format!("`{name}` is made here"));
            }
        }
        // Subscripts only tell apart the unknowns that are in this message.
        let mut relabels = plain;
        for (i, (m, label)) in present.iter().enumerate() {
            let param = self.metas().metas.borrow()[*m].param.clone();
            let earlier = present[..i]
                .iter()
                .filter(|(o, _)| self.metas().metas.borrow()[*o].param == param)
                .count();
            let compact = unknown_label(param.as_deref().unwrap_or(""), earlier);
            if compact != *label {
                relabels.push((label.clone(), compact));
            }
        }
        if !relabels.is_empty() {
            d.message = relabel_unknowns(&d.message, &relabels);
            for l in &mut d.labels {
                l.message = relabel_unknowns(&l.message, &relabels);
            }
            for n in &mut d.notes {
                *n = relabel_unknowns(n, &relabels);
            }
        }
        (d, !seen.is_empty())
    }

    /// SW-832: a side that is a definition kept folded in the message (an
    /// alias, `Q` for `Quot Bool AllTrue`) hides the difference when its
    /// unfolding has the same head as the other side, which is not itself a
    /// kept call: the two then differ in arguments that only the unfolded
    /// form shows. So say what the alias is. When the heads differ
    /// (`expected Nat, but this has type MyList`), the alias isn't what the
    /// mismatch is about. When both sides are kept calls of the same
    /// definition, their arguments are in the message. No note then.
    ///
    /// SW-845: the same inside the types, where they differ (`List Q`
    /// against `List Other`: both aliases are named, since neither name says
    /// what's different), and for a proposition named by a definition (`Same
    /// x y` against `y = x`). A call shown in notation isn't named: `b ≤ c`
    /// and `b < c` are relations in their own notation, and their unfoldings
    /// would only add noise.
    pub(super) fn alias_notes(
        &self,
        expected: &Value,
        found: &Value,
        depth: usize,
        notes: &mut Vec<String>,
    ) {
        let g = self.g();
        let (Ok(fe), Ok(ff)) = (force(&g, expected.clone()), force(&g, found.clone())) else {
            return;
        };
        if depth == 0 {
            return;
        }
        if !same_type_head(&fe, &ff) {
            self.computed_notes([(expected, &fe), (found, &ff)], notes);
            return;
        }
        self.computed_result_notes(&fe, &ff, notes);
        let mut name = |alias: &Value, unfolded: &Value| {
            let shown = self.show(alias);
            // A call shown in notation (`n < 3`, whose definition's name
            // isn't in the text) is a relation, not a name to explain.
            if let Value::Call(id, ..) = alias
                && let Some(last) = g.def(*id).path().rsplit('.').next()
                && !shown.contains(last)
            {
                return;
            }
            let full = self.show_unfolded(unfolded);
            let note = format!("`{shown}` is `{full}`");
            if shown != full && full != "…" && !notes.contains(&note) {
                notes.push(note);
            }
        };
        match (expected, found) {
            (Value::Call(a, ..), Value::Call(b, ..)) => {
                if a != b {
                    name(expected, &fe);
                    name(found, &ff);
                }
            }
            (Value::Call(..), _) => name(expected, &fe),
            (_, Value::Call(..)) => name(found, &ff),
            _ => {
                let pairs: Vec<(&Value, &Value)> = match (&fe, &ff) {
                    (Value::Data(_, xs), Value::Data(_, ys)) => xs.iter().zip(ys).collect(),
                    (Value::Pi(_, _, x, _, _), Value::Pi(_, _, y, _, _)) => vec![(&**x, &**y)],
                    _ => Vec::new(),
                };
                for (x, y) in pairs {
                    // An alias only where the two differ: the same type
                    // written two ways says nothing. (Unfolded only for an
                    // alias, since showing a type unfolded can be costly.)
                    let alias = matches!(x, Value::Call(..)) || matches!(y, Value::Call(..));
                    if !alias || self.show_unfolded(x) != self.show_unfolded(y) {
                        self.alias_notes(x, y, depth - 1, notes);
                    }
                }
            }
        }
    }

    /// The mismatch of something whose whole type is an unknown that
    /// depends on what is around it (`f 1` after `let f := x => _`, whose
    /// type could differ for each `x`): being used as an `expected` once
    /// doesn't settle it, and its name (`_ 1`) says nothing. `None` for any
    /// other type, and for an unknown that has a parameter's name, which
    /// [`Self::unknown_notes`] explains.
    fn unknown_type_found(&self, found: &Value, expected_shown: &str) -> Option<Diagnostic> {
        let Ok(Value::Neutral(Head::Meta(m), spine)) = force(&self.g(), found.clone()) else {
            return None;
        };
        if spine.is_empty() || self.metas().meta_param_label(m).is_some() {
            return None;
        }
        let made = self.metas().metas.borrow()[m].span;
        let d = self
            .error(
                "E-TYPE-MISMATCH",
                "type mismatch",
                format!("expected `{expected_shown}`, but the type of this isn't known"),
            )
            .with_type_unknown();
        let d = if made == self.span {
            d
        } else {
            d.with_label(made, "nothing says what type this has")
        };
        Some(d.with_note(
            "the type could be another for each value of the variables in scope there, so one \
             use doesn't settle it: write it, as in `(…: Nat)`, or on the `let`, as in \
             `let f: Nat → Nat := x => …`",
        ))
    }

    /// Where `expected` is, or computes to, `P ∧ Q`, and `found` is one of
    /// the two: the note naming the other, which is what is left to prove.
    /// A definition's name alone (`Sql.keepsThroughFailures …`) doesn't say
    /// that it asks for two things, nor that one of them is there. Computed
    /// aside, so a statement too big to compare only means no note.
    fn half_proved_note(&self, expected: &Value, found: &Value) -> Option<String> {
        let g = self.g();
        let conv = stitchwort_core::value::conv;
        let budget = &g.machine.budget;
        let (first, proved, left) = budget.aside(crate::assume::side_limits(), || {
            let Ok(Value::Data(d, parts)) = force(&g, expected.clone()) else {
                return None;
            };
            let [p, q] = &parts[..] else {
                return None;
            };
            if !g.env.registry().is_data(Builtin::And, d) {
                return None;
            }
            match conv(&g, self.level(), p, found) {
                Ok(true) => Some((true, p.clone(), q.clone())),
                Ok(false) if conv(&g, self.level(), q, found) == Ok(true) => {
                    Some((false, q.clone(), p.clone()))
                }
                _ => None,
            }
        })?;
        let (proved, left) = (self.show(&proved), self.show_left(&left));
        let (which, pair) = match first {
            true => ("first", "(…, ?)"),
            false => ("second", "(?, …)"),
        };
        Some(format!(
            "two things are to be shown here, and this is a proof of the {which} only, \
             `{proved}`; left to show is `{left}`: write the two as a pair, `{pair}`, and \
             the goal of `?` is what is left"
        ))
    }

    /// The note where a value is given and a type is expected that holds a
    /// value of any type in one of its constructors: `Some day` where an
    /// `Option Date` is expected and `day: Date` given, `Ok n` for a `Result
    /// Nat Text`. The constructor's one field is of a type that is a
    /// parameter, and that parameter is `found` here; none if two
    /// constructors fit. `shown` is the value, written into the note if it
    /// is a name or a literal (a definition with an error in it shows as `?`,
    /// and isn't).
    pub(crate) fn wrapping_note(
        &self,
        shown: impl FnOnce() -> String,
        expected: &Value,
        found: &Value,
    ) -> Option<String> {
        let g = self.g();
        let (d, c) = g.machine.budget.aside(crate::assume::side_limits(), || {
            let Ok(Value::Data(d, args)) = force(&g, expected.clone()) else {
                return None;
            };
            let data = g.data(d);
            if data.new_type() || !matches!(data.sort(), Sort::Type(_)) {
                return None;
            }
            let params = data.params().len();
            let mut fit = data.ctors().iter().enumerate().filter(|(_, ctor)| {
                let ([(_, ty)], [false]) = (&ctor.fields[..], &ctor.implicit[..]) else {
                    return false;
                };
                let Term::Var(ix) = ty.strip_loc() else {
                    return false;
                };
                let held = params.checked_sub(ix + 1).and_then(|at| args.get(at));
                held.is_some_and(|held| {
                    stitchwort_core::value::conv(&g, self.level(), held, found) == Ok(true)
                })
            });
            match (fit.next(), fit.next()) {
                (Some((c, _)), None) => Some((d, c)),
                _ => None,
            }
        })?;
        let ctor = self.e.ctor_written(d, c);
        let shown = shown();
        let one_word = shown.chars().count() <= HEADLINE_PART
            && !shown.contains(|c: char| c.is_whitespace() || "…?%_([{-".contains(c));
        let value = if one_word { shown.as_str() } else { "(…)" };
        Some(format!(
            "to make `{}` of it, write `{ctor} {value}`",
            self.show(expected)
        ))
    }

    /// `left`, a statement a definition computed to, as [`Self::show`] shows
    /// it, but with `…` for its conclusion where that computed to the inside
    /// of a definition (a call of a lifted `match`): what is for all and what
    /// is given are the author's own, and the rest isn't.
    fn show_left(&self, left: &Value) -> String {
        let g = self.g();
        let Some(mut rest) = quote_shown_within_words(&g, self.level(), left) else {
            return self.show(left);
        };
        let mut binders = Vec::new();
        while let Term::Pi(name, icit, dom, cod, mark) = rest.strip_loc() {
            binders.push((name.clone(), *icit, dom.clone(), *mark));
            let cod = (**cod).clone();
            rest = cod;
        }
        let inside = |(t, _): (&Term, usize)| match t {
            Term::Def(id) => self.e.tables.match_columns.contains_key(id),
            _ => false,
        };
        if binders.is_empty() || !rest.subterms().any(inside) {
            return self.show(left);
        }
        // A variable outside all those in scope stands for the conclusion.
        let mut names: Vec<Name> = vec!["…".into()];
        names.extend(self.shown_names(false));
        let conclusion = Term::Var(names.len() - 1 + binders.len());
        let shown = (binders.into_iter().rev()).fold(conclusion, |cod, (name, icit, dom, mark)| {
            Term::Pi(name, icit, dom, cod.into(), mark)
        });
        pretty::term_for_message_in(&g, self.e, &names, &shown)
    }

    /// A type computed from values (`CellAt "courier" schema`) is what a
    /// mismatch is about, whatever its head: its text names the column, and
    /// only what it computes to says why it doesn't fit (SW-7962). A note for
    /// each of `sides`, a type with what it computes to, that is one.
    fn computed_notes(&self, sides: [(&Value, &Value); 2], notes: &mut Vec<String>) {
        for (side, forced) in sides {
            if !self.computed_from_values(side) {
                continue;
            }
            let shown = self.show(side);
            let full = self.show_unfolded(forced);
            let within = |text: &str, most: usize| text.chars().count() <= most;
            let note = format!("`{shown}` is `{full}`");
            if shown != full
                && full != "…"
                && within(&shown, 2 * LONG_MISMATCH)
                && within(&full, LONG_MISMATCH)
                && !notes.contains(&note)
            {
                notes.push(note);
            }
        }
    }

    /// [`Self::computed_notes`] for the results of two function types that
    /// differ there: `Nat → Asks "/parcels/{id}" Response` against `Nat →
    /// Response`, where only `Asks …` computed says how many more parameters
    /// are wanted. Not for a result that depends on the parameter, which has
    /// no name to show it with.
    fn computed_result_notes(&self, expected: &Value, found: &Value, notes: &mut Vec<String>) {
        let g = self.g();
        let result = |v: &Value| match v {
            Value::Pi(_, _, _, codomain, _) if !codomain.body.mentions(0) => {
                codomain.apply(&g, Value::dummy_var()).ok()
            }
            _ => None,
        };
        let (Some(expected), Some(found)) = (result(expected), result(found)) else {
            return;
        };
        let (Ok(fe), Ok(ff)) = (force(&g, expected.clone()), force(&g, found.clone())) else {
            return;
        };
        if !same_type_head(&fe, &ff) {
            self.computed_notes([(&expected, &fe), (&found, &ff)], notes);
        }
    }

    /// Whether `value` is a call, kept as written, that gives a type of
    /// data and takes a value, not only types: a type computed from data,
    /// where `Q` or `Pair a` only names one. Not a proposition, whose
    /// unfolding is its definition, and not a value compared inside a type.
    fn computed_from_values(&self, value: &Value) -> bool {
        let Value::Call(id, spine, _) = value else {
            return false;
        };
        let g = self.g();
        let mut ty = g.def(*id).ty_value().clone();
        let mut takes_value = false;
        for _ in 0..spine.len() {
            let Ok(Value::Pi(_, _, domain, codomain, _)) = force(&g, ty) else {
                return false;
            };
            takes_value |= !matches!(force(&g, (*domain).clone()), Ok(Value::Sort(_)));
            let Ok(next) = codomain.apply(&g, Value::dummy_var()) else {
                return false;
            };
            ty = next;
        }
        takes_value && matches!(force(&g, ty), Ok(Value::Sort(sort)) if sort != Sort::Prop)
    }

    /// D230: inside a generalised `match`, a mismatch whose types still
    /// contain the scrutinee comes from a term written out in the branch,
    /// which the `match` didn't refine (only the goal and the variables in
    /// scope are). Only looked for here, when the error is being reported.
    pub(crate) fn unrefined_hint(
        &self,
        d: Diagnostic,
        expected: &Value,
        found: &Value,
    ) -> Diagnostic {
        if self.scrutinees.is_empty() || self.e.decl.known_arms.failure_undone() {
            return d;
        }
        let g = self.g();
        let level = self.level();
        let proof = crate::rewrite::is_proof_type(self, found).unwrap_or(false);
        let (Ok(expected), Ok(found)) = (
            quote_unfolded(&g, level, expected),
            quote_unfolded(&g, level, found),
        ) else {
            return d;
        };
        for (base, needle, span, var, equation) in self.scrutinees.iter().rev() {
            let Ok(needle) = needle.shift(&g, level - base, 0) else {
                continue;
            };
            let contains = |t: &Term| crate::matching::occurs(&needle, t);
            // A proof is rewritten along the `match`'s equation, if it has
            // one, where the two differ only in scrutinee against value
            // (`along_match_equation`): so name it.
            let name_it = (proof && equation.is_none()).then_some(
                "name the `match`'s equation, `match h: … with`: a proof whose type has the \
                 scrutinee where this branch has its value, or the other way round, is then \
                 rewritten along it where the rewritten type still checks (otherwise `rewrite \
                 h at …` says why not). Or bind the lemma with `let` before the `match`, so it \
                 is refined like the hypotheses",
            );
            // What's expected is `found` refined by the `match`: a hypothesis
            // or `let`-bound lemma from before it, given the match's own
            // equation or another term about the unrefined scrutinee.
            if contains(&found)
                && let Some(value) = self.refined_value(*var)
                && self.refines_to(&needle, *var, &found, &expected)
            {
                let mut d = d
                    .with_label(
                        *span,
                        format!(
                            "this `match` replaced its scrutinee with `{value}` in this branch"
                        ),
                    )
                    .with_note(format!(
                        "what's expected was refined by the `match`: it has `{value}` where this \
                         has the scrutinee. The goal, the hypotheses and the `let`-bound lemmas \
                         from before the `match` are refined; the `match`'s own equation and \
                         terms written in the branch aren't"
                    ));
                if let Term::Eq(_, l, r) = expected.strip_loc()
                    && crate::matching::same(l, r)
                    && let Ok(side) = self.eval(l)
                {
                    // What's expected may be written as a decided
                    // proposition (`0 < 1`), whose sides aren't what it
                    // says: so say what it computes to.
                    let side = self.show(&side);
                    d = d.with_note(format!(
                        "what's expected computes to `{side} = {side}`, so `byComputing` proves it"
                    ));
                } else if let Some(note) = name_it {
                    d = d.with_note(note);
                }
                return d;
            }
            // The other way round: this was refined (a hypothesis), and
            // what's expected wasn't (a lemma's premise written in the
            // branch).
            if contains(&expected)
                && let Some(value) = self.refined_value(*var)
                && self.refines_to(&needle, *var, &expected, &found)
            {
                let mut d = d
                    .with_label(
                        *span,
                        format!(
                            "this `match` replaced its scrutinee with `{value}` in this branch"
                        ),
                    )
                    .with_note(format!(
                        "this was refined by the `match`: it has `{value}` where what's expected \
                         has the scrutinee. The goal and the hypotheses are refined; what's \
                         expected comes from terms written in the branch (a lemma's premise, or \
                         an explicit argument), which aren't. Write `_` for such an argument, so \
                         it is inferred from this"
                    ));
                if let Some(note) = name_it {
                    d = d.with_note(note);
                }
                return d;
            }
            if contains(&expected) || contains(&found) {
                return d
                    .with_label(*span, "the `match`'s scrutinee, still in this type")
                    .with_generic_note(
                        "a term written out inside a branch (an explicit argument, or a type you \
                     wrote) isn't refined by the `match`: only the goal and the variables in scope \
                     are, so it still has the scrutinee in it. Write `_` for such an argument, so \
                     it is inferred from the hypothesis (docs/syntax.md, \"Proving things about a \
                     definition with an inner `match`\")",
                    );
            }
        }
        d
    }

    /// In a branch of a generalised `match`, what the variable at `var`
    /// (standing for a scrutinee) is, shown: the branch's constructor or
    /// number. `None` where it is still a variable (a catch-all arm).
    pub(crate) fn refined_value(&self, var: usize) -> Option<String> {
        let value = self.env.get(var)?;
        if matches!(value, Value::Neutral(..)) {
            return None;
        }
        Some(self.show(value))
    }
}

/// Runs `f`, whose errors are only tested: its caller reads an error's code
/// and message, if anything, and throws the rest away. The errors made
/// meanwhile leave out their labels' read-backs and their notes, and the
/// searches those make ([`crate::state::Decl::only_tested`]).
pub(crate) fn only_tested<'e, T>(cx: &mut Ctx<'e>, f: impl FnOnce(&mut Ctx<'e>) -> T) -> T {
    let depth = &cx.e.decl.only_tested;
    depth.set(depth.get() + 1);
    let out = f(cx);
    let depth = &cx.e.decl.only_tested;
    depth.set(depth.get() - 1);
    out
}

impl crate::Elaborator {
    /// Whether the errors made now are only tested ([`only_tested`]): a
    /// note, and the search it makes, is left out.
    pub(crate) fn only_tested(&self) -> bool {
        self.decl.only_tested.get() > 0
    }
}

/// The most characters of a side of an `E-REFL` shown where the error says in
/// which fields the two differ.
const SIDE_SHOWN: usize = 80;

/// The `E-REFL` error for sides `a` and `b` that aren't equal (kept out of
/// `check`, whose stack frame is on every recursion).
#[inline(never)]
pub(crate) fn refl_error(cx: &Ctx, a: &Value, b: &Value) -> Diagnostic {
    let mut error = cx.e.naming_locals(|| sides_not_equal(cx, a, b));
    crate::shown::error_numbers_apart(&mut error);
    error
}

/// [`refl_error`]'s words.
fn sides_not_equal(cx: &Ctx, a: &Value, b: &Value) -> Diagnostic {
    let [(shown_a, opened_a), (shown_b, opened_b)] = [a, b].map(|side| cx.show_opened(side));
    let (a, b) = (
        opened_a.as_ref().unwrap_or(a),
        opened_b.as_ref().unwrap_or(b),
    );
    // A number is written in full here, and shortened beside the other once the
    // error is made ([`crate::shown::error_numbers_apart`]).
    let shown_a = cx.number_in_full(shown_a, || cx.read_unfolded(a));
    let shown_b = cx.number_in_full(shown_b, || cx.read_unfolded(b));
    let sides = [NoteSide::new(a), NoteSide::new(b)];
    // What the sides compute to: their normal forms, calls unfolded.
    let mut decision_test = false;
    let (normal_a, normal_b) = if cx.g().machine.glue.get() {
        let (read_a, read_b) = (cx.read_unfolded(a), cx.read_unfolded(b));
        decision_test =
            (read_a.iter().chain(&read_b)).any(|t| pretty::has_decision_test(&cx.g(), t));
        let shown = |read: Option<Term>| {
            let shown = cx.show_computed(read.as_ref());
            cx.number_in_full(shown, || read)
        };
        (shown(read_a), shown(read_b))
    } else {
        (shown_a.clone(), shown_b.clone())
    };
    // A side whose read was cut short ([`Ctx::within_note_work`]) is `…`,
    // which says nothing of what it computes to.
    let says = |shown: &str, normal: &str| shown != normal && normal != "…";
    let computed = |sa: &str, sb: &str| {
        // Each side computed: its normal form, how the label has it, and it.
        let (left, right) = ((&*normal_a, sa, a), (&*normal_b, sb, b));
        let (which, sides) = match (says(sa, &normal_a), says(sb, &normal_b)) {
            (true, true) => ("both sides", vec![left, right]),
            (true, false) => ("the left side", vec![left]),
            (false, true) => ("the right side", vec![right]),
            (false, false) => return None,
        };
        let before = format!("computing {which} gives ");
        let shown = computed_sides(sides.iter().map(|s| s.0));
        // Once this error is one of the declaration's, a decision's test in
        // the note is written as the `a == b` it is.
        Some(if decision_test {
            let labelled = computed_sides(sides.iter().map(|s| s.1));
            let values = sides.iter().map(|s| s.2.clone()).collect();
            let path = CasePath::computed(cx, values, labelled, shown);
            path.said(cx.e, &before, "")
        } else {
            format!("{before}{shown}")
        })
    };
    let written = written_sides(cx, a, b);
    let (mut side_a, mut side_b) = written.unwrap_or_else(|| (shown_a.clone(), shown_b.clone()));
    // Sides that print the same but for `f` against `x => f x`, or for the
    // names of binders, are shown as the same.
    let form = (side_a == shown_a && side_b == shown_b)
        .then(|| cx.in_one_form(a, b, None, (&shown_a, &shown_b), false))
        .flatten()
        .filter(|form| form.shown.0 == form.shown.1);
    if let Some(form) = &form {
        (side_a, side_b) = form.shown.clone();
    }
    let undecided = cx.shows_unknown(&[&side_a, &side_b], &[a, b])
        && within_read_work(&cx.g(), || cx.clash_beyond_unknowns(a, b))
            .is_ok_and(|differ| differ == Some(false));
    // Sides that differ only where one waits for an unknown may yet be equal.
    let label = match undecided {
        true => format!("can't tell whether `{side_a}` and `{side_b}` are equal"),
        false => format!("`{side_a}` and `{side_b}` aren't equal"),
    };
    let computed = computed(&side_a, &side_b);
    // Both sides print the same, and differ only in what the compiler fills
    // in (`Int.modNat x 3 [ok := p]` with two different proofs `p`).
    let (label, hidden) = if shown_a == shown_b || side_a == side_b {
        let (ha, hb) = match &form {
            Some(form) => {
                let show = |t| cx.show_term_showing(t, pretty::Unprinted::Hidden, false);
                (show(&form.expected), show(&form.found))
            }
            None => (cx.show_hidden(a), cx.show_hidden(b)),
        };
        if ha != hb && cx.differ_only_in_hidden_in(&sides[0], &sides[1]) {
            (format!("`{ha}` and `{hb}` aren't equal"), true)
        } else {
            (label, false)
        }
    } else {
        (label, false)
    };
    let alike = !hidden
        && (shown_a == shown_b || (normal_a == normal_b && normal_a != "…") || side_a == side_b);
    // Whether a printed pair may hide where the sides differ: the same text,
    // or parts shown as `…`.
    let unclear = |x: &str, y: &str| x == y || x.contains('…') || y.contains('…');
    let difference = !hidden
        && (unclear(&side_a, &side_b) || computed.is_some() && unclear(&normal_a, &normal_b));
    // Two records say where they differ, and are shown whole only if short.
    let fields = (!hidden)
        .then(|| crate::record_difference::sides(cx, a, b))
        .flatten();
    let short = |shown: &String| shown.chars().count() <= SIDE_SHOWN;
    let (label, others) = match fields {
        Some(fields) => (fields.first, Some((label, fields.others))),
        None => (label, None),
    };
    let error = cx.error("E-REFL", "`byComputing` can't prove this", label);
    let mut error = crate::logic::with_bool_statement_note(cx, error, a, b);
    if hidden {
        error = error.with_note(
            "the two sides differ only in arguments the compiler fills in, shown here in \
             `[brackets]` (an implicit or instance argument; proofs are never compared)",
        );
        error = crate::rows::explain_header_row(cx, error, a, b);
    } else if let Some((whole, others)) = &others {
        if let Some(others) = others {
            error = error.with_note(others.clone());
        }
        if short(&side_a) && short(&side_b) {
            error = error.with_note(whole.clone());
        }
    } else if let Some(computed) = computed {
        error = error.with_note(computed);
    }
    if difference && others.is_none() {
        // Moves aren't printed, so where they first differ would name only
        // the compiler's own mappings between rows.
        let note = match cx.moves_apart(a, b) {
            Some(moves) => Some(moves_note(cx, &moves, ["on the left", "on the right"])),
            None => cx.first_difference_note(a, b),
        };
        let note = note.or_else(|| cx.captured_difference(a, b)).or_else(|| {
            let same = side_a == side_b;
            same.then(|| cx.unprinted_difference(a, b, form.as_ref(), "sides"))
                .flatten()
        });
        if let Some(note) = note {
            error = error.with_note(note);
        }
    }
    // Both sides still print the same, as written or computed.
    if alike && others.is_none() {
        error = cx.with_alike_updates_note_in(error, &sides);
    }
    let settled = sides.iter().find_map(|side| {
        crate::reading::settled_if_note(cx, cx.shown_of(side), cx.normal_of(side))
    });
    if let Some(note) = settled {
        error = error.with_note(note);
    } else if let Some(note) = stuck_side_note(cx, a, b) {
        error = error.with_note(note);
        if let Some(note) = match_not_inside_note(cx, &sides) {
            error = error.with_note(note);
        }
    }
    let error = match form
        .is_none()
        .then(|| cx.thunk_note(a, b, (&side_a, &side_b)))
    {
        Some(Some(note)) => error.with_note(note),
        _ => match crate::call_grouping::note(cx, a, b) {
            Some(note) => error.with_note(note),
            None => error,
        },
    };
    let error = error.with_generic_note(
        "`byComputing` proves `a = b` only when both sides compute to the same value",
    );
    // A comparison on variables against `True`: it can't compute, but
    // `arithmetic` proves it from the order's laws (`m ≤ m`).
    let comparison = |text: &str| {
        text.chars().any(char::is_alphabetic)
            && [" <= ", " < ", " >= ", " > "]
                .iter()
                .any(|op| text.contains(op))
    };
    let is_truth = |text: &str| text == "True" || text == "False";
    let error = if (comparison(&side_a) && is_truth(&side_b))
        || (comparison(&side_b) && is_truth(&side_a))
    {
        error.with_note(
            "a comparison between variables doesn't compute; `arithmetic` proves it when it \
             follows from the order's laws",
        )
    } else {
        error
    };
    let error = match match_equation_note(cx, &sides[0], &sides[1]) {
        Some(note) => error.with_note(note),
        None => match match_equation_in_side_note(cx, &sides) {
            Some(note) => error.with_note(note),
            None => error,
        },
    };
    let error = cx.with_unused_equation_notes_in(error, &sides);
    // A side stuck on a lifted `match`: its branches' equations.
    let read: Vec<&Term> = sides.iter().filter_map(|s| cx.normal_of(s)).collect();
    let error = match crate::equation_notes::branch_note(cx.e, &read) {
        Some(note) => error.with_note(note),
        None => error,
    };
    let error = cx.with_opaque_notes_in(error, &sides);
    // Last, since it may rename an unknown in all that is said. The error isn't
    // marked as showing one ([`Diagnostic::shows_unknown`]), by which it is
    // chosen what is checked again and which of two errors is reported.
    cx.unknowns_explained(error, &[&side_a, &side_b], &[a, b]).0
}

/// Two sides of a mismatch with functions written in one form
/// ([`Ctx::in_one_form`]), and how each is then shown.
struct OneForm {
    expected: Term,
    found: Term,
    shown: (String, String),
}

/// The expected and found sides of a type mismatch `d` made by
/// [`Ctx::mismatch`], as printed: from its label, or from its `expected:`
/// and `found:` rows when the sides were long.
pub(crate) fn mismatch_sides(d: &Diagnostic) -> Option<(&str, &str)> {
    let inline = d
        .labels
        .first()
        .and_then(|l| l.message.strip_prefix("expected `"))
        .and_then(|rest| rest.split_once("`, but this has type `"));
    inline.or_else(|| {
        d.notes
            .iter()
            .find_map(|n| n.strip_prefix(ROWS.0)?.split_once(ROWS.1))
    })
}

/// [`Ctx::first_difference_note`]'s words for `found`.
pub(super) fn difference_note(found: pretty::Difference) -> String {
    let within = found
        .within
        .map(|call| format!(", in `{call}`"))
        .unwrap_or_default();
    format!(
        "they first differ at `{}` against `{}`{within}",
        found.left, found.right
    )
}

/// The note for two `sides` (`on the left`) that differ in how
/// `moves.call` was moved to other abilities, which isn't printed.
fn moves_note(cx: &Ctx, moves: &pretty::MovesApart, sides: [&str; 2]) -> String {
    let through = |rows: &[String]| match rows {
        [] => "not at all".to_string(),
        [row] => format!("straight to `{row}`"),
        rows => format!("to `{}`", rows.join("`, then to `")),
    };
    let mut ways = Vec::new();
    // The last row is one that both are moved to, unless a side isn't moved.
    if let Some(whole) = moves.left.last().or(moves.right.last())
        && moves.from.len() < moves.to.len()
    {
        ways.push(format!(
            "name `{whole}` in the program's own type, and nothing is moved"
        ));
    }
    // One that performs nothing is its result wherever it is moved.
    let index = moves.is_pure().then(|| cx.e.library_index()).flatten();
    if let Some((theorem, _)) = index.as_ref().and_then(|index| index.moved_pure()) {
        let theorem = theorem.strip_prefix("Std.").unwrap_or(theorem);
        ways.push(format!(
            "it performs nothing, so moved or not it is its result, which `rewrite {theorem}` \
             puts in its place"
        ));
    }
    ways.push("state this for a known call".to_string());
    match (carrying_law(cx, moves), &moves.left[..], &moves.right[..]) {
        _ if moves.nested => {}
        (Some(law), ..) => ways.push(format!(
            "prove it for the handler's own abilities and carry it over with `{law}`"
        )),
        // The law is about one move and more after it, against one.
        (None, [_], [_, _, ..]) | (None, [_, _, ..], [_]) => ways.push(
            "prove it with `Effect.passesInto run cases`, where `run` is the function that makes \
             the moves after the first"
                .to_string(),
        ),
        (None, ..) => {}
    }
    let ways = ways.join("; or ");
    format!(
        "`{}` is written for `{}`, and moved to other abilities in different ways, which aren't \
         printed: {} {}; {} {}. A call that isn't known yet can't be compared across different \
         moves: {ways}",
        moves.call,
        moves.written_for,
        sides[0],
        through(&moves.left),
        sides[1],
        through(&moves.right)
    )
}

/// The note for two types that differ in a program that only one of them
/// moves to more abilities, which isn't printed. How to write it with nothing
/// moved is left out of a loop that is `tried` so anyway.
fn moved_note(moved: &pretty::MovedOnOneSide, tried: bool) -> String {
    let pretty::MovedOnOneSide {
        call,
        from,
        to,
        in_first,
        function,
        within: _,
    } = moved;
    let (moves, other) = match in_first {
        true => ("expected", "found"),
        false => ("found", "expected"),
    };
    let differs = format!(
        "`{call}` is written for `{from}`, and the {moves} type has it moved to `{to}`, which \
         isn't printed; the {other} type is about a program that isn't moved"
    );
    if tried {
        return differs;
    }
    let way = match function {
        // Its type may name `to` already: the call has the function's row.
        Some(pretty::FunctionByName {
            written,
            lambda,
            in_call: true,
        }) => format!(
            "It has the abilities of `{written}`, which is given by its name: write the lambda \
             `{lambda}` in its place,"
        ),
        Some(pretty::FunctionByName {
            written, lambda, ..
        }) => format!(
            "Name `{to}` in the program's own type, and in its body write the lambda `{lambda}` \
             in place of `{written}`,"
        ),
        None => format!("Name `{to}` in the program's own type"),
    };
    format!(
        "{differs}. {way} and nothing is moved, or prove the fact at `{from}`, where such a law \
         fits it, and carry it over to `{to}`"
    )
}

/// The library's law that carries what was proved of a handler over a
/// database into a service with the abilities `moves` adds.
fn carrying_law(cx: &Ctx, moves: &pretty::MovesApart) -> Option<&'static str> {
    let g = cx.g();
    let has = |abilities: &[stitchwort_core::DataId], path: &str| {
        abilities.iter().any(|d| &**g.data(*d).path() == path)
    };
    let gains = |path| has(&moves.to, path) && !has(&moves.from, path);
    if !has(&moves.from, "Std.Sql") {
        return None;
    }
    match (gains("Std.Clock"), gains("Std.Entropy")) {
        (true, true) => Some("Sql.keepsWithClockAndEntropy"),
        (true, false) => Some("Sql.keepsWithClock"),
        (false, true) if has(&moves.from, "Std.Clock") => Some("Sql.keepsAtWithEntropy"),
        (false, true) => Some("Sql.keepsWithEntropy"),
        (false, false) => None,
    }
}

/// The note under a mismatch whose sides print the same but for the moves
/// of computations between rows.
pub(super) const MOVES_NOTE: &str = "the two types read the same as written; they differ in \
     where a computation is moved to a row with the same abilities in another order, shown here \
     as `(… as {…})`. A row keeps its abilities in an order: one written out is sorted, and \
     `{A | e}` keeps `A` first. A computation that can't run yet (a call on variables, a \
     `match` on something unknown) moved to another order and back isn't equal to itself by \
     computing: state both facts with the same moves, about the same function at the same \
     type, or prove this one by `cases` on what the computation decides";

/// How [`Ctx::mismatch_rows`] begins each row.
pub(super) const ROWS: (&str, &str) = ("expected: ", "\n   found: ");

/// How a message prints an unknown for parameter `param`, the `earlier`-th
/// of that name in it: `_n`, `_n₂`, `_n₃`.
pub(crate) fn unknown_label(param: &str, earlier: usize) -> String {
    if earlier == 0 {
        return format!("_{param}");
    }
    let digits: String = (earlier + 1)
        .to_string()
        .chars()
        .filter_map(|c| c.to_digit(10).and_then(|d| char::from_u32('₀' as u32 + d)))
        .collect();
    format!("_{param}{digits}")
}

/// `text` with each unknown's label `from` replaced by its `to`, all at
/// once, matching whole labels only.
pub(crate) fn relabel_unknowns(text: &str, relabels: &[(String, String)]) -> String {
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '\'' || ('₀'..='₉').contains(&c);
    let mut out = String::new();
    let mut rest = text;
    let mut prev: Option<char> = None;
    while let Some(c) = rest.chars().next() {
        let hit = relabels.iter().find(|(from, _)| {
            rest.starts_with(from.as_str())
                && !prev.is_some_and(word)
                && !rest[from.len()..].chars().next().is_some_and(word)
        });
        if let Some((from, to)) = hit {
            out.push_str(to);
            prev = to.chars().last();
            rest = &rest[from.len()..];
        } else {
            out.push(c);
            prev = Some(c);
            rest = &rest[c.len_utf8()..];
        }
    }
    out
}

/// `value` read back unfolded, for a small term the elaborator made itself
/// (an instance's field, a declared type, a literal) or a read-back that
/// has its own fallback (`.ok()?`, a cheap-limits side budget, a recovery):
/// this and [`quote_unfolded`] are the elaborator's read-backs of a normal
/// form, so that clippy finds any new direct call (SW-4336).
pub(crate) fn quote_internal(
    g: &Ev,
    level: usize,
    value: &Value,
) -> std::result::Result<Term, ResourceError> {
    quote_or_proofs_as_written(g, level, value)
}

/// `value` read back unfolded where the unfolded form is what the caller
/// needs and the value may be a user's hypothesis or goal, so it can run out
/// of resources (E-RESOURCE size): an occurrence or mention test, a
/// comparison with another unfolded term, a scan for unsolved unknowns.
/// Where the result need only be convertible, use [`quote_or_written`]. A
/// proof in a field is unfolded only where there is room: a map's proof that
/// its keys are in order holds each map it was made from, twice (SW-9407).
pub(crate) fn quote_unfolded(
    g: &Ev,
    level: usize,
    value: &Value,
) -> std::result::Result<Term, ResourceError> {
    quote_or_proofs_as_written(g, level, value)
}

/// The most evaluation steps a read-back of a normal form that has a cheaper
/// fallback may take ([`within_read_steps`]). Node caps alone don't bound
/// such a read: a call whose value is small can take any number of steps to
/// compute, as AoC 2026 day 5's graph search does under a lemma's type
/// (221.6 M steps, SW-6122) or a hypothesis (over 2,000 M, SW-6127).
pub(crate) const READ_STEPS: u64 = 2_000_000;

/// `read` with at most [`READ_STEPS`] steps of its own: `None` where it
/// takes more, for the caller to fall back to a read that computes nothing
/// (calls as written). A note of where an earlier operation ran out is
/// kept.
pub(crate) fn within_read_steps<T, E>(
    g: &Ev,
    read: impl FnOnce() -> std::result::Result<T, E>,
) -> std::result::Result<Option<T>, E> {
    let budget = &g.machine.budget;
    let ran_out_in = budget.take_ran_out_in();
    budget.set_ran_out_in(ran_out_in);
    let mut steps = READ_STEPS;
    let read = budget.limited(&mut steps, read)?;
    if read.is_none() {
        budget.set_ran_out_in(ran_out_in);
    }
    Ok(read)
}

/// [`within_read_steps`], doing at most `READ_WORDS` words of big-number
/// work too: `None` where it would do more. For a read-back only: its
/// fallback is a convertible term, so a read cut short changes how a term
/// is written, never whether something checks.
pub(crate) fn within_read_work<T, E>(
    g: &Ev,
    read: impl FnOnce() -> std::result::Result<T, E>,
) -> std::result::Result<Option<T>, E> {
    let budget = &g.machine.budget;
    let ran_out_in = budget.take_ran_out_in();
    budget.set_ran_out_in(ran_out_in);
    let read = within_read_steps(g, || budget.limited_words(read_words(), read))?.flatten();
    if read.is_none() {
        budget.set_ran_out_in(ran_out_in);
    }
    Ok(read)
}

/// `value` read back unfolded, or as written if that is too large or takes
/// more than [`READ_STEPS`] steps or `READ_WORDS` words to compute (then
/// with `true`): a
/// convertible term, since a call as written computes to the same value.
/// Anything else that fails, running out of the operation's own work
/// included, is passed on, and a value too large to write either way keeps
/// the first error and its note of what was too large. Where the unfolded
/// read was cut short, as written may be too large or the costlier by far, a
/// call discarding what makes it so: whichever costs less is used
/// (`quote_as_written_or`, SW-7455, SW-7450).
pub(crate) fn quote_or_written(
    g: &Ev,
    level: usize,
    value: &Value,
) -> std::result::Result<(Term, bool), ResourceError> {
    match within_read_work(g, || quote_or_written_by_size(g, level, value))? {
        Some(read) => Ok(read),
        None => {
            let mut written = true;
            let term = quote_as_written_or(g, level, value, || {
                let read = quote_unfolded(g, level, value)?;
                written = false;
                Ok(Some(read))
            })?;
            Ok((term, written))
        }
    }
}

/// [`quote_or_written`] with no step cap of its own.
pub(super) fn quote_or_written_by_size(
    g: &Ev,
    level: usize,
    value: &Value,
) -> std::result::Result<(Term, bool), ResourceError> {
    let budget = &g.machine.budget;
    // A read-back that runs over notes where (`ran_out_in`) it ran out; one
    // that finishes, as written or not, leaves the note as it was.
    let ran_out_in = budget.take_ran_out_in();
    budget.set_ran_out_in(ran_out_in);
    match quote_unfolded(g, level, value) {
        Err(e @ ResourceError::Size(_)) if budget.exhausted().is_none() => {
            let noted = budget.take_too_large();
            let noted_in = budget.take_ran_out_in();
            match stitchwort_core::value::quote_as_written(g, level, value) {
                Ok(t) => {
                    budget.set_too_large(noted);
                    budget.set_ran_out_in(ran_out_in);
                    Ok((t, true))
                }
                Err(ResourceError::Size(_)) if budget.exhausted().is_none() => {
                    budget.set_too_large(noted);
                    budget.set_ran_out_in(noted_in);
                    Err(e)
                }
                Err(e) => Err(e),
            }
        }
        read => read.map(|t| (t, false)),
    }
}

/// The most nodes [`quote_folded`] writes out before writing calls as
/// written instead: the read-back size limit's default, which also bounds a
/// read-back outside any operation (printing an open goal), where no limit
/// applies.
pub(super) const FOLDED_NODES: u64 = 2_000_000;

thread_local! {
    /// Set within [`written_first`].
    static WRITTEN_FIRST: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// `f`, in which [`quote_folded`] tries every call written as the call from
/// the start, where that costs less, and not only after the [`READ_STEPS`]
/// steps it gives to computing the calls that step at once. For a second try
/// of something allowed fewer steps than that, which one such call used up
/// (`mixing 64 token`, SW-8518).
pub(crate) fn written_first<T>(f: impl FnOnce() -> T) -> T {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            WRITTEN_FIRST.set(self.0);
        }
    }
    let _restore = Restore(WRITTEN_FIRST.replace(true));
    f()
}

/// `value::quote_folded`, or, where a call that steps at once computes a
/// value too large to write out (`grow 30 (Leaf x)` in a hypothesis that
/// is only along for the ride) or takes more than [`READ_STEPS`] steps or
/// `READ_WORDS` words to, every call written as the call (`value::quote_as_written`): a
/// convertible term, so a `rewrite`, a `match` or an open goal that merely
/// carries such a hypothesis doesn't run out, or fill the memory (SW-4091).
/// The node cap alone doesn't bound the memory: what the read forces stays
/// kept in the value's calls, about 1 KB per node of `(count 2^128).length`
/// unfolded `Succ` by `Succ` (2.3 GB for one `rewrite`, SW-7013). Only a
/// value too large that way too is an error, the first one. Where the first
/// read was cut short, whichever way costs less is used, as in
/// [`quote_or_written`]. The elaborator's only.
pub(crate) fn quote_folded(
    g: &Ev,
    level: usize,
    value: &Value,
) -> std::result::Result<Term, ResourceError> {
    use stitchwort_core::value::quote_folded_at_most;
    let budget = &g.machine.budget;
    if WRITTEN_FIRST.get() {
        return quote_as_written_or(g, level, value, || {
            quote_folded_at_most(g, level, value, FOLDED_NODES)
        });
    }
    // What a later report names as being unfolded, kept as it was if the
    // fallback succeeds.
    let ran_out_in = budget.take_ran_out_in();
    budget.set_ran_out_in(ran_out_in);
    let read = within_read_work(g, || quote_folded_at_most(g, level, value, FOLDED_NODES));
    let error = match read.map(Option::flatten) {
        Ok(Some(term)) => return Ok(term),
        // Cut short, or too large: whichever of the two ways costs less.
        Ok(None) => {
            return quote_as_written_or(g, level, value, || {
                quote_folded_at_most(g, level, value, FOLDED_NODES)
            });
        }
        Err(e @ ResourceError::Size(_)) if budget.exhausted().is_none() => e,
        Err(e) => return Err(e),
    };
    let noted = budget.take_too_large();
    let noted_in = budget.take_ran_out_in();
    match quote_as_written(g, level, value) {
        Ok(term) => {
            budget.set_ran_out_in(ran_out_in);
            Ok(term)
        }
        Err(ResourceError::Size(_)) if budget.exhausted().is_none() => {
            budget.set_too_large(noted);
            budget.set_ran_out_in(noted_in);
            Err(error)
        }
        Err(e) => Err(e),
    }
}
