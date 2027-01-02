use super::*;

/// The steps in which [`Ctx::restating_differs`] is found out: many times what
/// comparing a test with itself takes.
const RESTATING_STEPS: u64 = 100_000;

/// [`Ctx::read_by_checks`]: each is the field of that name.
pub(crate) struct ReadByChecks<'c> {
    pub(crate) names: &'c [Name],
    pub(crate) written: &'c [Option<crate::dot::Written>],
    pub(crate) scope: &'c [(String, usize)],
    pub(crate) kinds: &'c [Icit],
    pub(crate) lets: &'c [Option<Rc<LetDef>>],
    pub(crate) goal: &'c Option<(usize, Rc<Term>)>,
    pub(crate) order: &'c [usize],
    pub(crate) tree_start: usize,
    /// [`Ctx::scrutinees`], [`Ctx::unread_scrutinees`], then
    /// [`Ctx::uncomputed_scrutinees`].
    pub(crate) scrutinees: [&'c [ArmScrutinee]; 3],
    pub(crate) stated: &'c [Stated],
    pub(crate) silent: &'c Option<Rc<crate::silent::Silent>>,
    pub(crate) named_condition: bool,
    pub(crate) guard_facts: &'c [usize],
    pub(crate) partial_helpers: &'c [(usize, Span)],
    pub(crate) signed: &'c [(usize, crate::signature_types::Signed)],
    pub(crate) guard_written: &'c [(usize, Rc<Term>)],
    pub(crate) statement: &'c Option<Rc<Statement>>,
    pub(crate) statement_arms: bool,
    /// [`crate::effects::RowAround::read`].
    pub(crate) row_around: Option<(Vec<usize>, bool)>,
    pub(crate) span: Span,
}

/// A context kept past its use, to show something of it later: its
/// variables, their names and the statement.
pub(crate) struct KeptCtx {
    env: Vec<Value>,
    types: Vec<Value>,
    names: Vec<Name>,
    scope: Vec<(String, usize)>,
    goal: Option<(usize, Rc<Term>)>,
}

impl KeptCtx {
    pub(crate) fn open<'e>(&self, e: &'e Elaborator, span: Span) -> Ctx<'e> {
        let mut cx = Ctx::from_parts(
            e,
            self.env.clone(),
            self.types.clone(),
            self.names.clone(),
            span,
        );
        cx.scope = Frozen(self.scope.clone());
        cx.goal = self.goal.clone();
        cx
    }

    /// Whether the statement mentions only definitions numbered below
    /// `defs`.
    pub(crate) fn goal_before(&self, defs: usize) -> bool {
        (self.goal.iter()).all(|(_, goal)| crate::lift::defs(goal).all(|id| id.0 < defs))
    }
}

impl<'e> Ctx<'e> {
    pub fn new(e: &'e Elaborator, span: Span) -> Self {
        let identity = fresh_identity();
        Ctx {
            e,
            identity,
            epoch: identity,
            env: Frozen(Vec::new()),
            types: Frozen(Vec::new()),
            reach: Vec::new(),
            first_unrefined: false,
            names: Frozen(Vec::new()),
            written: Frozen(Vec::new()),
            scope: Frozen(Vec::new()),
            scope_index: std::cell::RefCell::new(None),
            dictionary_scan: Default::default(),
            kinds: Frozen(Vec::new()),
            locals: Vec::new(),
            lets: Frozen(Vec::new()),
            goal: None,
            written_goal: None,
            order: Vec::new(),
            tree_start: 0,
            scrutinees: Vec::new(),
            unread_scrutinees: Vec::new(),
            uncomputed_scrutinees: Vec::new(),
            stated: Vec::new(),
            reify_display: None,
            cases: None,
            auto_call: None,
            by_computing_field: None,
            auto_beside: None,
            silent: None,
            named_condition: false,
            open_types: None,
            parts_as_written: false,
            failure_skips_rule: false,
            in_rule_proof: false,
            rule_proofs_take_ifs: false,
            guard_facts: Vec::new(),
            partial_helpers: Vec::new(),
            signed: Vec::new(),
            guard_written: Vec::new(),
            guard_copies: Rc::from([]),
            guard_splits: Rc::from([]),
            statement: None,
            statement_arms: false,
            fixed_in_case: None,
            pipe_began: None,
            kept_matches: false,
            statement_params: Vec::new(),
            fn_depth: None,
            row_around: None,
            last_bind: None,
            span,
        }
    }

    /// A context with the given variables in scope (none of them by name).
    pub fn from_parts(
        e: &'e Elaborator,
        env: Vec<Value>,
        types: Vec<Value>,
        names: Vec<Name>,
        span: Span,
    ) -> Self {
        let written = vec![None; env.len()];
        let kinds = vec![Icit::Explicit; env.len()];
        let lets = vec![None; env.len()];
        let identity = fresh_identity();
        Ctx {
            e,
            identity,
            epoch: identity,
            env: Frozen(env),
            types: Frozen(types),
            reach: Vec::new(),
            first_unrefined: false,
            names: Frozen(names),
            written: Frozen(written),
            scope: Frozen(Vec::new()),
            scope_index: std::cell::RefCell::new(None),
            dictionary_scan: Default::default(),
            kinds: Frozen(kinds),
            locals: Vec::new(),
            lets: Frozen(lets),
            goal: None,
            written_goal: None,
            order: Vec::new(),
            tree_start: 0,
            scrutinees: Vec::new(),
            unread_scrutinees: Vec::new(),
            uncomputed_scrutinees: Vec::new(),
            stated: Vec::new(),
            reify_display: None,
            cases: None,
            auto_call: None,
            by_computing_field: None,
            auto_beside: None,
            silent: None,
            named_condition: false,
            open_types: None,
            parts_as_written: false,
            failure_skips_rule: false,
            in_rule_proof: false,
            rule_proofs_take_ifs: false,
            guard_facts: Vec::new(),
            partial_helpers: Vec::new(),
            signed: Vec::new(),
            guard_written: Vec::new(),
            guard_copies: Rc::from([]),
            guard_splits: Rc::from([]),
            statement: None,
            statement_arms: false,
            fixed_in_case: None,
            pipe_began: None,
            kept_matches: false,
            statement_params: Vec::new(),
            fn_depth: None,
            row_around: None,
            last_bind: None,
            span,
        }
    }

    /// The context a helper's draft was elaborated in, with its bindings'
    /// kinds, `let`s and capture order, so that what is elaborated in it
    /// lifts as the draft's own body does.
    pub(crate) fn from_draft(e: &'e Elaborator, d: &crate::lift::Draft, span: Span) -> Self {
        let mut cx = Ctx::from_parts(e, d.env.clone(), d.types.clone(), d.names.clone(), span);
        cx.kinds = Frozen(d.kinds.clone());
        cx.lets = Frozen(d.lets.clone());
        cx.order = d.order.clone();
        cx
    }

    /// Everything but the elaborator, for a queued check ([`Saved`]).
    pub(crate) fn save(&self) -> Saved {
        self.save_sharing(None)
    }

    /// [`Ctx::save`], sharing what `last` keeps if this is the same context
    /// but for its span (`SavedContext::is`): checks queued one after
    /// another in one context (a list's literals) keep it once.
    pub(crate) fn save_sharing(&self, last: Option<&Saved>) -> Saved {
        let context = match last {
            Some(last) if last.context.is(self) => last.context.clone(),
            _ => Rc::new(SavedContext {
                first_unrefined: self.first_unrefined,
                identity: self.identity,
                env: self.env.0.clone(),
                types: self.types.0.clone(),
                names: self.names.0.clone(),
                written: self.written.0.clone(),
                scope: self.scope.0.clone(),
                kinds: self.kinds.0.clone(),
                locals: self.locals.clone(),
                lets: self.lets.0.clone(),
                goal: self.goal.clone(),
                order: self.order.clone(),
                tree_start: self.tree_start,
                scrutinees: self.scrutinees.clone(),
                unread_scrutinees: self.unread_scrutinees.clone(),
                uncomputed_scrutinees: self.uncomputed_scrutinees.clone(),
                reify_display: self.reify_display.clone(),
                cases: self.cases.clone(),
                silent: self.silent.clone(),
                fn_depth: self.fn_depth,
            }),
        };
        Saved {
            context,
            span: self.span,
            written_expected: self.e.decl.written_expected.borrow().clone(),
        }
    }

    /// What the evaluator reads, with the elaborator's metavariables.
    pub fn g(&self) -> Ev<'e> {
        self.e.ev()
    }

    /// `value`, forced, for a caller that asks only what form it has: a data
    /// type, a function, a computation, a sort or an unknown.
    ///
    /// Not noted as a look at an unknown
    /// ([`MetaStore::watch`](crate::state::MetaStore::watch)), so nothing may
    /// be read from the result that depends on what an unknown is applied
    /// to. The form doesn't: the two ways a `match` is checked
    /// (`matching::apart_from_matched`) have the same types but for an
    /// unknown applied to more variables in one, which is an unknown in
    /// both until it is solved, and solving it is noted. So each caller takes
    /// the same branch both ways. Whatever goes on to read or compare the
    /// result forces it again, and that is a look.
    pub(crate) fn form(&self, value: &Value) -> Result<Value> {
        let _unnoted = self.metas().unnoted();
        Ok(stitchwort_core::value::force(&self.g(), value.clone())?)
    }

    /// The elaborator's metavariables.
    pub(crate) fn metas(&self) -> &'e crate::state::MetaStore {
        &self.e.attempt.store
    }

    /// The unifier, on this elaborator's metavariables and attempt.
    pub(crate) fn u(&self) -> crate::unify::Unifier<'e> {
        self.e.unifier()
    }

    /// [`Ctx::u`] with this context's types to hand, so that a variable
    /// bound before its type was known is still read as a proof once the
    /// type is a proposition (docs/proposals/late-proof-marks.md). It
    /// borrows the context, where [`Ctx::u`] can be kept across a binding;
    /// the values compared must be this context's.
    pub(crate) fn u_typed(&self) -> crate::unify::Unifier<'_> {
        crate::unify::Unifier {
            types: Some(&self.types.0),
            ..self.e.unifier()
        }
    }

    pub fn level(&self) -> usize {
        self.env.len()
    }

    /// `f`, checking a lambda: inside a computation, one deeper
    /// ([`Ctx::fn_depth`]).
    pub(crate) fn in_lambda<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.fn_depth;
        self.fn_depth = saved.map(|depth| depth + 1);
        let around = self.row_around.take();
        let result = f(self);
        self.fn_depth = saved;
        self.row_around = around;
        result
    }

    /// `f`, checking a computation in `row`: the first one is at depth 0
    /// ([`Ctx::fn_depth`]), and says what may be performed
    /// ([`Ctx::row_around`]).
    pub(crate) fn in_computation<T>(
        &mut self,
        row: &effects::Row,
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let saved = self.fn_depth;
        self.fn_depth = Some(saved.unwrap_or(0));
        let outermost = self.row_around.is_none();
        if outermost {
            self.row_around = Some(Rc::new(effects::RowAround::of(row)));
        }
        let result = f(self);
        self.fn_depth = saved;
        if outermost {
            self.row_around = None;
        }
        result
    }

    /// `f`, checking the code that a handler of `ability` handles, which may
    /// perform that too ([`Ctx::row_around`]).
    pub(crate) fn in_handled<T>(&mut self, ability: usize, f: impl FnOnce(&mut Self) -> T) -> T {
        let around = self.row_around.clone();
        self.row_around = around.as_ref().map(|row| Rc::new(row.with(ability)));
        let result = f(self);
        self.row_around = around;
        result
    }

    /// What decides how a check in this context fails, but for what
    /// `known_arms` compares by itself: the variables' types and values, and
    /// the rules in force. `None` where it can't be compared.
    ///
    /// Every field is named, so that a new one is looked at: can a check, or what
    /// it says, depend on it? An error is given again without a check where all
    /// of these are the same ([`crate::known_arms`]), so one left out may give an
    /// error that is no longer so.
    pub(crate) fn read_by_checks(&self) -> Option<ReadByChecks<'_>> {
        let Ctx {
            // Its state is compared where it is: `known_arms::modes` takes the
            // declaration's apart.
            e: _,
            // Names what the fields it is of are, which are compared.
            identity: _,
            epoch: _,
            last_bind: _,
            // Compared by `cases_failed::Question`.
            env: _,
            types: _,
            // Found out from those above and below.
            reach: _,
            scope_index: _,
            dictionary_scan: _,
            // That no split needs to refine a variable: only saves the work.
            first_unrefined: _,
            names,
            written,
            scope,
            kinds,
            // Stand for unknowns made afresh.
            locals,
            lets,
            goal,
            // For the next `rewrite`, which takes it.
            written_goal,
            order,
            tree_start,
            scrutinees,
            unread_scrutinees,
            uncomputed_scrutinees,
            stated,
            // Of what a `?` shows, and one left open is an error never kept
            // (`goals::UNFINISHED`).
            reify_display: _,
            statement_params: _,
            // Count how each case ended.
            cases,
            // While an automatic argument is proved.
            auto_call,
            auto_beside,
            open_types,
            // For the `byComputing` that is all of a field, and the `let` that
            // stands for a pipe: neither has an arm or a receiver around it.
            by_computing_field,
            pipe_began,
            silent,
            named_condition,
            // Compared by `known_arms::Modes`.
            parts_as_written: _,
            failure_skips_rule: _,
            in_rule_proof: _,
            rule_proofs_take_ifs: _,
            guard_copies: _,
            guard_splits: _,
            kept_matches: _,
            // For a note, and set once for all that a case checks.
            fixed_in_case: _,
            // For `L-UNUSED-ABILITY` alone, and what a failure noted for a lint
            // is undone with it.
            fn_depth: _,
            guard_facts,
            partial_helpers,
            signed,
            guard_written,
            statement,
            statement_arms,
            row_around: _,
            span,
        } = self;
        let comparable = locals.is_empty()
            && written_goal.is_none()
            && cases.is_none()
            && auto_call.is_none()
            && auto_beside.is_none()
            && open_types.is_none()
            && by_computing_field.is_none()
            && pipe_began.is_none();
        comparable.then_some(ReadByChecks {
            names,
            written,
            scope,
            kinds,
            lets,
            goal,
            order,
            tree_start: *tree_start,
            scrutinees: [scrutinees, unread_scrutinees, uncomputed_scrutinees],
            stated,
            silent,
            named_condition: *named_condition,
            guard_facts,
            partial_helpers,
            signed,
            guard_written,
            statement,
            statement_arms: *statement_arms,
            row_around: crate::effects::RowAround::read(self),
            span: *span,
        })
    }

    pub fn mark(&self) -> Mark {
        Mark {
            level: self.level(),
            scope: self.scope.len(),
            locals: self.locals.len(),
            identity: self.identity,
            epoch: self.epoch,
        }
    }

    pub fn reset(&mut self, mark: Mark) {
        self.env.0.truncate(mark.level);
        self.types.0.truncate(mark.level);
        self.reach.truncate(mark.level);
        self.names.0.truncate(mark.level);
        self.written.0.truncate(mark.level);
        self.kinds.0.truncate(mark.level);
        self.lets.0.truncate(mark.level);
        self.guard_facts.retain(|&l| l < mark.level);
        self.partial_helpers.retain(|(l, _)| *l < mark.level);
        self.signed.retain(|(l, _)| *l < mark.level);
        self.guard_written.retain(|(l, _)| *l < mark.level);
        let scan = self.dictionary_scan.get_mut();
        if mark.level < scan.len {
            scan.len = mark.level;
            scan.open.retain(|&l| l < mark.level);
        }
        if mark.scope < self.scope.len() {
            self.forget_scope_index();
        }
        self.scope.0.truncate(mark.scope);
        self.locals.truncate(mark.locals);
        self.identity = if self.epoch == mark.epoch {
            mark.identity
        } else {
            fresh_identity()
        };
    }

    /// Names the variables, types, scope and local definitions as they are
    /// now: two contexts, or one at two times, with the same identity have
    /// the same ones. A new binding and every change of them gets a fresh
    /// identity, and [`Ctx::reset`] and [`Ctx::restore_values`] bring back
    /// the one they restore, so a pop followed by a different push is never
    /// taken for the context before it. The display names ([`Ctx::names`]),
    /// the bindings' kinds and the goal are not part of it.
    pub(crate) fn identity(&self) -> u64 {
        self.identity
    }

    /// The values and types of the variables, to put back with
    /// [`Ctx::restore_values`].
    pub(crate) fn save_values(&self) -> Values {
        Values {
            env: self.env.0.clone(),
            types: self.types.0.clone(),
            reach: self.reach.clone(),
            identity: self.identity,
            epoch: self.epoch,
        }
    }

    /// Puts back what [`Ctx::save_values`] or [`Ctx::narrow`] kept,
    /// with the identity the context had then.
    pub(crate) fn restore_values(&mut self, saved: Values) {
        self.env.0 = saved.env;
        self.types.0 = saved.types;
        self.reach = saved.reach;
        self.identity = saved.identity;
        self.epoch = saved.epoch;
        *self.dictionary_scan.get_mut() = DictionaryScan::default();
    }

    /// Replaces the variables' values and types (a case split's refinement
    /// of them), under a fresh identity.
    pub(crate) fn set_values(&mut self, env: Vec<Value>, types: Vec<Value>) {
        self.env.0 = env;
        self.types.0 = types;
        self.reach.clear();
        self.change_wholesale();
    }

    /// [`Ctx::set_values`], returning what it replaced.
    pub(crate) fn narrow(&mut self, env: Vec<Value>, types: Vec<Value>) -> Values {
        self.narrow_with_reach(env, types, Vec::new())
    }

    /// [`Ctx::narrow`] to a context [`Ctx::refined`] made.
    pub(crate) fn narrow_refined(&mut self, refined: Refinement) -> Values {
        self.narrow_with_reach(refined.env, refined.types, refined.reach)
    }

    pub(super) fn narrow_with_reach(
        &mut self,
        env: Vec<Value>,
        types: Vec<Value>,
        reach: Vec<VarReach>,
    ) -> Values {
        let saved = Values {
            env: std::mem::replace(&mut self.env.0, env),
            types: std::mem::replace(&mut self.types.0, types),
            reach: std::mem::replace(&mut self.reach, reach),
            identity: self.identity,
            epoch: self.epoch,
        };
        self.change_wholesale();
        saved
    }

    /// A case split's refinement of the context: `value` for variable `x`
    /// in the variables' values and types and in `goal`
    /// (`kernel::refine_in`), skipping the variables [`Ctx::reach`] says
    /// it would give back as they are. Each level of a nested `match`
    /// binds a few more variables and splits several times, so refining
    /// every variable at every split cost the square of the depth
    /// (SW-7086); the variables bound before `x`, most of them, are
    /// skipped once their reach is known.
    pub(crate) fn refined(
        &mut self,
        x: usize,
        value: &Value,
        goal: &Value,
    ) -> stitchwort_core::budget::Result<Refinement> {
        let g = self.g();
        let n = self.env.len();
        if self.reach.len() != n {
            self.reach = vec![VarReach::Unknown; n];
        }
        // Only a variable before `x` can be skipped (its own value
        // mentions it otherwise), so only those are worked out, once for
        // this context.
        for l in 0..x.min(n) {
            if let VarReach::Unknown = self.reach[l] {
                let reach = |v: &Value| kernel::substitution_reach(&g, &self.env, v);
                self.reach[l] = match (reach(&self.env[l]), reach(&self.types[l])) {
                    (Some(a), Some(b)) => VarReach::From(kernel::Reach {
                        level: a.level.max(b.level),
                        calls: a.calls || b.calls,
                    }),
                    _ => VarReach::Never,
                };
            }
        }
        let gluing = g.machine.glue.get();
        let reach = &self.reach;
        let types = self.types_to_refine();
        let mut refined = kernel::refine_in(&g, &self.env, &types, x, value, goal, |l| {
            reach[l].skips(x, gluing)
        })?;
        self.put_back_unrefined(&mut refined.types);
        // What's known stays known of a variable that came back as it
        // was, unless some other variable's facts changed, which the
        // reach of one mentioning it took as they were. That shouldn't
        // happen: a slot holding its own variable is substituted into as
        // `identity_in`'s entry for it, which is the slot itself, and no
        // other slot becomes one. Only `x`'s slot changes, and the
        // variables mentioning `x` weren't skipped. It's a guard against a
        // stale cache, not a case that arises.
        let facts_changed = (0..n).any(|m| {
            m != x
                && !refined.unchanged[m]
                && own_facts(m, &self.env[m]) != own_facts(m, &refined.env[m])
        });
        let reach = if facts_changed {
            vec![VarReach::Unknown; n]
        } else {
            (0..n)
                .map(|l| {
                    if refined.unchanged[l] {
                        self.reach[l]
                    } else {
                        VarReach::Unknown
                    }
                })
                .collect()
        };
        Ok(Refinement {
            env: refined.env,
            types: refined.types,
            reach,
            goal: refined.goal,
        })
    }

    /// In the branch of a named `match h: p` just entered for the variable
    /// `x`, `h: p` as the source states `p`, where that is the same type as
    /// the equation `h` was bound with (the `True` branch's, for a decision
    /// that computes to `p`'s own test). `match h: 3 ≤ 5` matches the `Bool`
    /// `Nat.leq 3 5`, which computes, so `h` would be `True = True`, which no
    /// longer says what `k` is to a function that takes `n ≤ k`; over a
    /// variable (`n ≤ 5`) the test stays, and with it the numbers (SW-7869).
    ///
    /// Only in a body's second attempt
    /// (`Elaborator::propositions_retried`), so a `match` that checks with
    /// the equation keeps it.
    ///
    /// Gives whether the second attempt would give `h` another type, where this
    /// is the first.
    pub(crate) fn restate(&mut self, x: usize) -> Result<bool> {
        let Some(s) = self.stated.iter().rev().find(|s| s.matched == x) else {
            return Ok(false);
        };
        if !self.e.decl.settle_propositions.get() {
            self.e.decl.proposition_waited.set(true);
            return Ok(self.restating_differs(s));
        }
        let (equation, g, level) = (s.equation, self.g(), self.level());
        let prop = self.eval(&s.prop.shift(&g, level - s.base, 0)?)?;
        let same = super::within_read_steps(&g, || {
            stitchwort_core::value::conv(&g, level, &self.types[equation], &prop)
        })?;
        if same == Some(true) {
            self.types.0[equation] = prop;
            if let Some(reach) = self.reach.get_mut(equation) {
                *reach = VarReach::Unknown;
            }
            self.change_wholesale();
        }
        Ok(false)
    }

    /// Whether [`Ctx::restate`] would give the equation of `s` another type in
    /// the second attempt, or that isn't found out in a few steps.
    fn restating_differs(&self, s: &super::Stated) -> bool {
        let (g, level) = (self.g(), self.level());
        let of = &self.types[s.equation];
        let same = crate::cases_failed::aside_within(self, RESTATING_STEPS, || {
            let prop = self.eval(&s.prop.shift(&g, level - s.base, 0)?)?;
            Ok(Some(
                !stitchwort_core::value::conv(&g, level, of, &prop)?
                    || stitchwort_core::value::alike_values(of, &prop),
            ))
        });
        same != Some(true)
    }

    /// Binds variable 0, hidden, with the closed type `ty`, which holds no
    /// metavariables: a split changes nothing in it, so none reads it back.
    /// For the predicate the equations' probes apply to a definition's
    /// parameters. Its type holds all of theirs in one, so reading it back
    /// at each arm takes what the costliest of them takes to write out and
    /// what the costliest takes to compute, where each read back alone takes
    /// the less of its own two (`value::quote_as_written_or`).
    pub(crate) fn bind_first_unrefined(&mut self, name: Name, ty: Value) {
        debug_assert_eq!(self.level(), 0, "only the first variable's type is closed");
        self.bind_hidden(name, ty);
        self.first_unrefined = true;
    }

    /// The variables' types for a split to refine, with a sort for one it
    /// leaves as it is, which [`Ctx::put_back_unrefined`] puts back.
    pub(crate) fn types_to_refine(&self) -> std::borrow::Cow<'_, [Value]> {
        if !self.first_unrefined {
            return std::borrow::Cow::Borrowed(&self.types);
        }
        let mut types = self.types.to_vec();
        types[0] = Value::Sort(Sort::Prop);
        std::borrow::Cow::Owned(types)
    }

    /// Puts the type [`Ctx::types_to_refine`] left out back in `refined`.
    pub(crate) fn put_back_unrefined(&self, refined: &mut [Value]) {
        if self.first_unrefined {
            refined[0] = self.types[0].clone();
        }
    }

    /// The type of the variable at `level`, read again after metavariables
    /// were solved.
    pub(crate) fn set_type(&mut self, level: usize, ty: Value) {
        self.types.0[level] = ty;
        if let Some(reach) = self.reach.get_mut(level) {
            *reach = VarReach::Unknown;
        }
        self.change_wholesale();
    }

    /// Puts back the display names a caller took (`cx.names.clone()`),
    /// after it renamed or hid some.
    pub(crate) fn set_shown_names(&mut self, names: Vec<Name>) {
        self.names.0 = names;
    }

    /// Shows the variable at `level` as `name`.
    pub(crate) fn rename(&mut self, level: usize, name: Name) {
        self.names.0[level] = name;
    }

    /// Puts back the first `n` display names from `names`.
    pub(crate) fn set_shown_names_before(&mut self, n: usize, names: &[Name]) {
        self.names.0[..n].clone_from_slice(&names[..n]);
    }

    /// Sets the types written and the names in scope to those a waiting
    /// obligation kept, under a fresh identity.
    pub(crate) fn set_written_scope(
        &mut self,
        written: Vec<Option<crate::dot::Written>>,
        scope: Vec<(String, usize)>,
    ) {
        self.written.0 = written;
        self.scope.0 = scope;
        self.forget_scope_index();
        self.change_wholesale();
    }

    /// Drops [`ScopeIndex`], after names are taken out of the scope or put
    /// in anywhere but at its end.
    fn forget_scope_index(&mut self) {
        *self.scope_index.get_mut() = None;
    }

    pub(super) fn change_wholesale(&mut self) {
        self.identity = fresh_identity();
        self.epoch = self.identity;
        *self.dictionary_scan.get_mut() = DictionaryScan::default();
    }

    /// The levels, lowest first, of the variables whose types may be
    /// interfaces: every other variable's type is a value that forcing
    /// leaves as it is and that isn't an interface ([`DictionaryScan`]).
    /// The variables added since the last call are classified now.
    pub(crate) fn dictionary_levels(&self) -> Vec<usize> {
        let settled = |ty: &Value| match ty {
            Value::Data(i, _) => !self.e.is_interface(*i),
            Value::Sort(_) | Value::Pi(..) | Value::Eq(..) | Value::Neutral(Head::Var(..), _) => {
                true
            }
            _ => false,
        };
        let mut scan = self.dictionary_scan.borrow_mut();
        if scan.len > self.types.len() {
            *scan = DictionaryScan::default();
        }
        debug_assert!(
            (0..scan.len).all(|l| scan.open.binary_search(&l).is_ok() || settled(&self.types[l])),
            "a variable's type changed without dropping the dictionary scan"
        );
        for level in scan.len..self.types.len() {
            if !settled(&self.types[level]) {
                scan.open.push(level);
            }
        }
        scan.len = self.types.len();
        scan.open.clone()
    }

    /// Whether a variable of type `ty`, here, is a proof
    /// ([`stitchwort_core::value::mark_of_type`]), for its mark. Unknown
    /// if working it out runs out of budget: the mark only lets
    /// comparison skip the variable.
    pub fn mark_of_type(&self, ty: &Value) -> stitchwort_core::ProofMark {
        let g = self.g();
        let types = |l: usize| self.types.get(l).cloned();
        stitchwort_core::value::mark_of_type(&g, ty, &types, self.level() + 1_000_000)
            .unwrap_or(stitchwort_core::ProofMark::Unknown)
    }

    /// The variable binding of type `ty` at an explicit `level` makes, with
    /// its mark. For walks whose level runs ahead of the context's.
    pub fn var_at(&self, level: usize, ty: &Value) -> Value {
        Value::var_marked(level, self.mark_of_type(ty))
    }

    /// The variable the next binding of type `ty` makes, with its mark.
    pub fn fresh_var(&self, ty: &Value) -> Value {
        self.var_at(self.level(), ty)
    }

    /// The variable bound last, as the context holds it (with its mark).
    pub fn last_var(&self) -> Value {
        self.env.last().cloned().expect("a variable is bound")
    }

    /// Binds a variable that can be referred to by `name`.
    pub fn bind(&mut self, name: &str, ty: Value) {
        let before = self.identity;
        self.scope.0.push((name.to_string(), self.level()));
        self.bind_hidden(
            repeat_base(name).map_or_else(|| name.into(), Name::from),
            ty,
        );
        self.last_bind = Some((self.identity, before));
    }

    /// The identity of the context this one extends by a single named
    /// binding, the last of `scope` and `types`, if it does: what the
    /// effects memo reuses answers across (`performs_memo`).
    pub(crate) fn extends(&self) -> Option<u64> {
        self.last_bind
            .and_then(|(now, before)| (now == self.identity).then_some(before))
    }

    /// Binds a variable that can't be referred to by name.
    pub fn bind_hidden(&mut self, name: Name, ty: Value) {
        self.forget_text_fixed_from(self.level());
        let mark = self.mark_of_type(&ty);
        let level = self.level();
        self.signed.retain(|(l, _)| *l < level);
        if self.reach.len() == self.env.len() {
            self.reach.push(VarReach::Unknown);
        }
        self.env.0.push(Value::var_marked(self.level(), mark));
        self.types.0.push(ty);
        self.names.0.push(name);
        self.written.0.push(None);
        self.kinds.0.push(Icit::Explicit);
        self.lets.0.push(None);
        self.identity = fresh_identity();
    }

    /// Binds `name` (or, with `None`, a variable that can't be referred to,
    /// shown as `shown`) as a transparent local definition `value : ty`,
    /// where `ty_term` and `value` are terms in the current context. The
    /// variable takes a slot, but what it evaluates to there is `value`'s
    /// value, never a variable of its own (docs/proposals/let.md §6.1 rule
    /// 1). So nothing computed under it mentions it, and `fresh_meta`,
    /// lifting and matching, which look for slots that are their own
    /// variable, leave it out of metavariable spines and captures.
    ///
    /// A value that's cheap to compute (`unify::cheaply`: most are, being
    /// stuck on the context's variables) is computed now, once. Otherwise,
    /// as in the kernel, it's computed only when something needs it (a type
    /// that mentions the variable is compared, printed or read back), so a
    /// `let` of a large value that no type needs, like a long list in
    /// `main`, costs nothing to check (docs/proposals/let.md §A.3, "Cost at
    /// check time"). Such a *deferred* slot holds a solved metavariable
    /// applied to the context, `?d _ x₀ … xₙ`, whose solution is
    /// `_ x₀ … xₙ => value`: forcing it, as everything that looks at a value
    /// does, computes the value, again each time. It's not the slot's own
    /// variable, so the placeholder can't be taken for one (a pending slot
    /// has its own marker, stage 2's warning), and since the context is in
    /// its spine, a case split's refinement of a variable reaches the value.
    pub(crate) fn define(
        &mut self,
        name: Option<&str>,
        shown: Name,
        ty: Value,
        ty_term: Term,
        value: Term,
    ) -> Result<()> {
        let before = self.identity;
        let g = self.g();
        let v = match crate::unify::cheaply(&g, || eval(&g, self.env_for(&value), &value)) {
            Some(v) => v,
            None => self.deferred(&value)?,
        };
        self.forget_text_fixed_from(self.level());
        if let Some(name) = name {
            self.scope.0.push((name.to_string(), self.level()));
        }
        if self.reach.len() == self.env.len() {
            self.reach.push(VarReach::Unknown);
        }
        let level = self.level();
        self.signed.retain(|(l, _)| *l < level);
        self.env.0.push(v);
        self.types.0.push(ty);
        self.names.0.push(shown);
        self.written.0.push(None);
        self.kinds.0.push(Icit::Explicit);
        self.lets.0.push(Some(Rc::new(LetDef {
            ty: ty_term,
            value,
            owned: crate::queue::Owned::default(),
        })));
        self.identity = fresh_identity();
        if name.is_some() {
            self.last_bind = Some((self.identity, before));
        }
        Ok(())
    }

    /// Gives the `let` just defined ([`Ctx::define`]) the checks its value
    /// left waiting ([`crate::Elaborator::owned_by_let`]).
    pub(crate) fn own_checks(&mut self, owned: crate::queue::Owned) {
        if owned.is_empty() {
            return;
        }
        if let Some(Some(def)) = self.lets.0.last_mut() {
            *def = Rc::new(LetDef {
                ty: def.ty.clone(),
                value: def.value.clone(),
                owned,
            });
        }
    }

    /// `value`, a term in the context, computed when it's forced: see
    /// [`Ctx::define`].
    pub(super) fn deferred(&self, value: &Term) -> Result<Value> {
        let g = self.g();
        let mut solution = value.clone();
        for x in self.names.iter().rev() {
            solution = Term::Lam(
                x.clone(),
                Icit::Explicit,
                Rc::new(solution),
                ProofMark::Unknown,
            );
        }
        let solution = Term::Lam(
            "_".into(),
            Icit::Explicit,
            Rc::new(solution),
            ProofMark::Unknown,
        );
        let m = self.metas().new_meta(self.span);
        self.metas().solve_meta(m, eval(&g, &[], &solution)?);
        let spine = std::iter::once(Value::Sort(Sort::Prop))
            .chain(self.env.iter().cloned())
            .map(|v| stitchwort_core::value::Elim::App(v, Icit::Explicit))
            .collect();
        Ok(Value::Neutral(Head::Meta(m), spine))
    }

    /// Records that the latest variable is an implicit or `auto` parameter.
    pub(crate) fn set_kind(&mut self, icit: Icit) {
        if let Some(last) = self.kinds.0.last_mut() {
            *last = icit;
            self.identity = fresh_identity();
        }
    }

    /// Makes `name` refer to a local definition: `term`, in the context of
    /// the variables now in scope, of type `ty`.
    pub(crate) fn bind_local(&mut self, name: &str, term: Term, ty: Value) {
        self.bind_local_method(name, None, term, ty);
    }

    /// [`Ctx::bind_local`], for a local method if there is a `method`: dot
    /// notation on a value of its type finds it too ([`Ctx::local_method`]).
    pub(crate) fn bind_local_method(
        &mut self,
        name: &str,
        method: Option<LocalMethod>,
        term: Term,
        ty: Value,
    ) {
        self.locals.push(LocalName {
            name: name.to_string(),
            scope: self.scope.len(),
            term,
            base: self.level(),
            ty,
            method,
        });
        self.identity = fresh_identity();
    }

    /// Whether a local method of any type is called `field`.
    pub(crate) fn has_local_method(&self, field: &str) -> bool {
        let mut methods = self.locals.iter().filter_map(|l| l.method.as_ref());
        methods.any(|method| method.short == field)
    }

    /// The local method `field` on the type whose namespace key is `ns`, if
    /// one is in scope: its term in the current context, its type, and where
    /// its name is written.
    pub(crate) fn local_method(
        &self,
        ns: &str,
        field: &str,
    ) -> Result<Option<(Term, Value, Span)>> {
        let found = self.locals.iter().rev().find_map(|l| {
            let method = l.method.as_ref()?;
            (method.ns == ns && method.short == field).then_some((l, method.at))
        });
        let Some((local, at)) = found else {
            return Ok(None);
        };
        if !self
            .local_entry(&local.name)
            .is_some_and(|l| std::ptr::eq(l, local))
        {
            return Ok(None);
        }
        let term = local.term.shift(&self.g(), self.level() - local.base, 0)?;
        Ok(Some((term, local.ty.clone(), at)))
    }

    /// The local definition `name` refers to, if it does: one bound after
    /// any variable of that name. Its term (in the current context) and type.
    pub(crate) fn local(&self, name: &str) -> Result<Option<(Term, Value)>> {
        let Some(local) = self.local_entry(name) else {
            let call = self.decreasing_call(name);
            if call.is_some() {
                crate::performs_memo::read(self, name, true);
            }
            return Ok(call);
        };
        let term = local.term.shift(&self.g(), self.level() - local.base, 0)?;
        Ok(Some((term, local.ty.clone())))
    }

    /// A use of `name`, resolved by `local`: a local definition is noted as a
    /// local, but the recursive call of a definition with `decreasing` (stood
    /// in for by `%rec`) is a use of the global definition.
    pub(crate) fn note_local_use(&self, name: &AstName, ty: &Value) {
        if self.local_entry(&name.text).is_some() {
            self.e.note_local(self, name, ty);
            self.e.note_method_type(name);
        } else {
            self.e.note_name(name);
        }
    }

    /// A new binder at `level` ends the variables fixed by text patterns
    /// at that level or deeper: their scopes are over, and the level is
    /// reused by an unrelated variable (SW-3315).
    pub(super) fn forget_text_fixed_from(&self, level: usize) {
        let mut fixed = self.e.decl.text_fixed_vars.borrow_mut();
        if !fixed.is_empty() {
            fixed.retain(|(l, _)| *l < level);
        }
    }

    /// A use of the variable at `level`: remembered when a text pattern
    /// fixed its type to `Text`, so that an error at the use points at the
    /// pattern (SW-3315).
    pub(crate) fn note_text_fixed_use(&self, level: usize, at: Span) {
        let fixed = self.e.decl.text_fixed_vars.borrow();
        if fixed.is_empty() {
            return;
        }
        if let Some(&(_, pattern)) = fixed.iter().find(|(l, _)| *l == level) {
            self.e.decl.text_fixed_uses.borrow_mut().push((at, pattern));
        }
    }

    /// Every local definition that can be referred to: its name, its term in
    /// the current context, and its type (for `arithmetic`, which reads them as
    /// facts).
    pub(crate) fn visible_locals(&self) -> Result<Vec<(String, Term, Value)>> {
        let mut out = Vec::new();
        for local in &self.locals {
            if self
                .local_entry(&local.name)
                .is_some_and(|l| std::ptr::eq(l, local))
            {
                let term = local.term.shift(&self.g(), self.level() - local.base, 0)?;
                out.push((local.name.clone(), term, local.ty.clone()));
            }
        }
        Ok(out)
    }

    /// The context as it is now, for [`KeptCtx::open`].
    pub(crate) fn kept(&self) -> KeptCtx {
        KeptCtx {
            env: self.env.to_vec(),
            types: self.types.to_vec(),
            names: self.names.to_vec(),
            scope: self.scope.to_vec(),
            goal: self.goal.clone(),
        }
    }

    /// The name `level` can be referred to by, if any.
    pub(crate) fn name_of_level(&self, level: usize) -> Option<&str> {
        self.scope
            .iter()
            .rev()
            .find(|(n, l)| *l == level && self.lookup(n) == Some(level))
            .map(|(n, _)| n.as_str())
    }

    /// Whether a local definition called `name` is in scope.
    pub(crate) fn has_local(&self, name: &str) -> bool {
        self.local_entry(name).is_some()
    }

    pub(super) fn local_entry(&self, name: &str) -> Option<&LocalName> {
        let found = self
            .locals
            .iter()
            .rev()
            .find(|l| l.name == name)
            .and_then(|local| {
                let shadowed = self.scope[local.scope..].iter().any(|(n, _)| n == name);
                (!shadowed).then_some(local)
            });
        crate::performs_memo::read(self, name, found.is_some());
        found
    }

    /// Every name a variable or local definition in scope can be referred to by.
    pub(crate) fn scope_names(&self) -> Vec<String> {
        crate::performs_memo::read_all(self);
        self.scope
            .iter()
            .map(|(n, _)| n.clone())
            .chain(self.locals.iter().map(|l| l.name.clone()))
            .collect()
    }

    /// Records the type the latest variable was declared with, as written: a
    /// term in the context of the variables before it.
    pub(crate) fn set_written(&mut self, ty: crate::dot::Written) {
        if let Some(last) = self.written.0.last_mut() {
            *last = Some(ty);
            let was = self.identity;
            self.identity = fresh_identity();
            // Still one binding added, with its written type: only a read
            // of its name can see that, and the memo treats any such read
            // as one that may matter.
            if let Some((now, before)) = self.last_bind
                && now == was
            {
                self.last_bind = Some((self.identity, before));
            }
        }
    }

    /// Records what says the type of the latest variable.
    pub(crate) fn sign(&mut self, signed: Option<crate::signature_types::Signed>) {
        let level = self.level() - 1;
        self.signed.retain(|(l, _)| *l < level);
        self.signed.extend(signed.map(|signed| (level, signed)));
    }

    /// [`Ctx::sign`], where it is a parameter of the declaration, of type
    /// `ty`, and those before it are the only other variables.
    pub(crate) fn sign_parameter(&mut self, ty: &Value) {
        let signed = crate::signature_types::Signed::parameter(ty, self.level() - 1);
        self.sign(Some(signed));
    }

    /// What says the type of the variable at `level`, if a signature does.
    pub(crate) fn signed(&self, level: usize) -> Option<&crate::signature_types::Signed> {
        self.signed
            .iter()
            .find_map(|(l, signed)| (*l == level).then_some(signed))
    }

    /// Makes `name` refer to an existing variable.
    pub fn alias(&mut self, name: &str, level: usize) {
        self.scope.0.push((name.to_string(), level));
        self.identity = fresh_identity();
    }

    /// The names made since `mark` ([`Ctx::alias`], [`Ctx::bind`]) taken out
    /// of scope, for [`Ctx::restore_names`] to put back.
    pub(crate) fn suspend_names(&mut self, from: usize, to: usize) -> Vec<(String, usize)> {
        self.identity = fresh_identity();
        self.forget_scope_index();
        self.scope.0.drain(from..to).collect()
    }

    /// Puts back names [`Ctx::suspend_names`] took out, at `at`.
    pub(crate) fn restore_names(&mut self, at: usize, names: Vec<(String, usize)>) {
        self.forget_scope_index();
        self.scope.0.splice(at..at, names);
        self.identity = fresh_identity();
    }

    /// Where the next name goes, for [`Ctx::suspend_names`].
    pub(crate) fn names_len(&self) -> usize {
        self.scope.len()
    }

    /// Makes every name that now refers to the variable at `old` refer to
    /// the one at `new` instead (a generalised `match`'s copies).
    pub(crate) fn rebind(&mut self, old: usize, new: usize) {
        let names: Vec<String> = self
            .scope
            .iter()
            .filter(|(n, level)| *level == old && self.lookup(n) == Some(old))
            .map(|(n, _)| n.clone())
            .collect();
        for n in names {
            self.scope.0.push((n, new));
        }
        self.identity = fresh_identity();
    }

    /// Whether `name` now means a variable named before the first `end`
    /// names, not a later one (a `let`'s) or a local definition.
    pub(crate) fn is_bound_before(&self, name: &str, end: usize) -> bool {
        let Some(position) = self.scope_position(name) else {
            return false;
        };
        position < end
            && !self
                .locals
                .iter()
                .any(|l| l.name == name && l.scope > position)
    }

    /// The last position of `name` in `scope`. A long scope is indexed
    /// ([`ScopeIndex`]), kept as names are added, so a name is found in
    /// constant time however many `let`s came before it.
    pub(super) fn scope_position(&self, name: &str) -> Option<usize> {
        let found = self.scope_position_unnoted(name);
        crate::performs_memo::read(self, name, found.is_some());
        found
    }

    pub(super) fn scope_position_unnoted(&self, name: &str) -> Option<usize> {
        let scan = || {
            let found = self.scope.iter().rposition(|(n, _)| n == name);
            #[cfg(feature = "test-bypass")]
            crate::work_counts::scanned(self.scope.len() - found.unwrap_or(0));
            found
        };
        if self.scope.len() < INDEXED_SCOPE {
            return scan();
        }
        let mut index = self.scope_index.borrow_mut();
        let index = index.get_or_insert_with(|| ScopeIndex {
            len: 0,
            last: stitchwort_core::collections::HashMap::default(),
        });
        // Names only get added to the end between two rewrites of the
        // scope ([`Ctx::forget_scope_index`]), so the names added since the
        // index was last used are all that it lacks.
        let from = index.len;
        index.last.reserve(self.scope.len() - from);
        for (position, (n, _)) in self.scope.iter().enumerate().skip(from) {
            index.last.insert(name_hash(n), position);
        }
        index.len = self.scope.len();
        let found = match index.last.get(&name_hash(name)) {
            None => None,
            Some(&position) if self.scope[position].0 == name => Some(position),
            // Another name with the same hash is later: scanned.
            Some(_) => scan(),
        };
        debug_assert_eq!(
            found,
            self.scope.iter().rposition(|(n, _)| n == name),
            "a stale scope index for {name}"
        );
        found
    }

    /// The variable `name` refers to, unless it's a local definition bound
    /// after it ([`Ctx::local`]).
    pub(crate) fn lookup(&self, name: &str) -> Option<usize> {
        let position = self.scope_position(name)?;
        let level = self.scope[position].1;
        let shadowed = self
            .locals
            .iter()
            .any(|l| l.name == name && l.scope > position);
        (!shadowed).then_some(level)
    }

    pub fn eval(&self, term: &Term) -> Result<Value> {
        Ok(eval(&self.g(), self.env_for(term), term)?)
    }

    /// The part of the context's values that evaluating `term` needs: all
    /// of them, or, for a small term that reads its environment only by
    /// index (see [`reach`]), just the innermost slots it reads. `eval`
    /// copies the environment it's given, so in a long `let` block (one
    /// slot per line) evaluating each line's value in the whole context
    /// would be quadratic. The result is the same value either way:
    /// such a term never captures, measures or walks its environment.
    fn env_for(&self, term: &Term) -> &[Value] {
        const SMALL: usize = 32;
        let env = &self.env[..];
        if env.len() <= SMALL {
            return env;
        }
        match reach(term) {
            Some(used) if used < env.len() => &env[env.len() - used..],
            _ => env,
        }
    }

    /// Unfolded read-back, which runs out (E-RESOURCE size) where a user's
    /// hypothesis or goal unfolds past the limit: callers that only need a
    /// convertible term use [`Ctx::quote_or_written`] (SW-4336).
    pub fn quote_unfolded(&self, value: &Value) -> Result<Term> {
        Ok(quote_unfolded(&self.g(), self.level(), value)?)
    }

    /// What `read` gives, or `None` where it does more than `READ_WORDS`
    /// words of big-number work ([`stitchwort_core::budget::READ_WORDS`]),
    /// which its steps don't bound: for a read-back whose answer can then be
    /// had another way. One whose answer can't makes the read again without
    /// the bound, since a program that checks slowly must still check.
    pub(crate) fn within_words<T>(&self, read: impl FnOnce() -> Result<T>) -> Result<Option<T>> {
        let g = self.g();
        let budget = &g.machine.budget;
        let ran_out_in = budget.take_ran_out_in();
        budget.set_ran_out_in(ran_out_in);
        let read = budget.limited_words(stitchwort_core::budget::read_words(), read)?;
        if read.is_none() {
            budget.set_ran_out_in(ran_out_in);
        }
        Ok(read)
    }

    /// Whether `value`, every call as the call, is cheap to write and
    /// mentions no unknown. Computing it finds none then either: a
    /// definition is closed, so its unfolding mentions only the unknowns of
    /// its arguments, which the call shows.
    pub(crate) fn written_without_unknowns(&self, value: &Value) -> Result<bool> {
        let g = self.g();
        let read = || stitchwort_core::value::quote_as_written(&g, self.level(), value);
        let written = match crate::check::within_read_work(&g, read) {
            Err(e) if g.machine.budget.exhausted().is_some() => return Err(e.into()),
            written => written.ok().flatten(),
        };
        Ok(written.is_some_and(|t| !t.subterms().any(|(t, _)| matches!(t, Term::Meta(_)))))
    }

    /// Read-back of a small internal term (a builtin's type, a test value)
    /// that cannot be a user's hypothesis or goal ([`quote_internal`]).
    pub fn quote_internal(&self, value: &Value) -> Result<Term> {
        Ok(quote_internal(&self.g(), self.level(), value)?)
    }

    /// [`Ctx::quote_unfolded`], or the value as written ([`quote_or_written`]) where
    /// it is too large to read back unfolded: for a term the elaboration
    /// keeps, such as the type an equation is at, when a user's hypothesis
    /// or goal makes the unfolding huge (SW-4237).
    pub fn quote_or_written(&self, value: &Value) -> Result<Term> {
        Ok(quote_or_written(&self.g(), self.level(), value)?.0)
    }

    /// [`Ctx::quote_or_written`], with calls left as written from `steps` steps
    /// on, unless computing them costs less: for a part of a proof that is
    /// written several times and that the kernel reads each time. A date's text
    /// computes to half a million nodes of calendar where it is one call
    /// (SW-9431).
    pub(crate) fn quote_within(&self, steps: u64, value: &Value) -> Result<Term> {
        let g = self.g();
        let budget = &g.machine.budget;
        if let Some(term) = budget.limited_work(steps, || self.quote_or_written(value))? {
            return Ok(term);
        }
        let computed = || quote_unfolded(&g, self.level(), value).map(Some);
        Ok(stitchwort_core::value::quote_as_written_or(
            &g,
            self.level(),
            value,
            computed,
        )?)
    }

    /// [`Ctx::quote_unfolded`] for a note in a message, or `None` past
    /// [`UNFOLD_NODES`] nodes: `Parse.exactly 2^128 p` unfolds 2^128 levels
    /// deep, and a note does without a side that big (SW-2580). `None` too
    /// past the steps and big-number work of [`Ctx::within_note_work`].
    pub fn quote_for_note(&self, value: &Value) -> Option<Term> {
        let read = || Ok(quote_at_most(&self.g(), self.level(), value, UNFOLD_NODES)?);
        self.within_note_work(read)
    }

    /// What `read` gives for a message's note, or `None` where it fails or
    /// takes more than [`crate::check::READ_STEPS`] steps or `READ_WORDS`
    /// words of big-number work: the note is then left out, and the error is
    /// given without it. A node cap doesn't bound the steps: a chain of
    /// `Succ`s is read back as one number, so `(count 2^128).length` is one
    /// node however far it is computed, and each step keeps memory. Reading
    /// it for the "is opaque" note ran towards the declaration's 10 billion
    /// steps, 61 GB at 4 billion (SW-7924).
    pub(crate) fn within_note_work(
        &self,
        read: impl FnOnce() -> Result<Option<Term>>,
    ) -> Option<Term> {
        crate::check::within_read_work(&self.g(), read)
            .ok()
            .flatten()
            .flatten()
    }

    /// `side`'s normal form for a note, read back on first use ([`NoteSide`]).
    pub(crate) fn normal_of<'s>(&self, side: &'s NoteSide) -> Option<&'s Term> {
        side.normal
            .get_or_init(|| self.quote_for_note(side.value))
            .as_ref()
    }

    /// `side` with calls written as calls, for a note, read back on first
    /// use ([`NoteSide`]).
    pub(crate) fn shown_of<'s>(&self, side: &'s NoteSide) -> Option<&'s Term> {
        side.shown
            .get_or_init(|| self.quote_shown_for_note(side.value))
            .as_ref()
    }

    /// [`Ctx::quote_for_note`] with calls written as calls, one that steps
    /// at once by that step (`value::quote_shown`).
    pub fn quote_shown_for_note(&self, value: &Value) -> Option<Term> {
        let (g, level) = (self.g(), self.level());
        let read = || {
            Ok(stitchwort_core::value::quote_shown_at_most(
                &g,
                level,
                value,
                UNFOLD_NODES,
            )?)
        };
        self.within_note_work(read)
    }

    /// [`Ctx::quote_unfolded`] with calls written as calls, not their unfoldings
    /// (`value::quote_folded`): for terms the elaboration produces, such as
    /// annotations and helper types. A value too large to write out that
    /// way is written as written instead ([`quote_folded`]).
    pub fn quote_folded(&self, value: &Value) -> Result<Term> {
        Ok(quote_folded(&self.g(), self.level(), value)?)
    }

    /// Whether a `let` in scope has a value that isn't cheap to compute
    /// ([`crate::bind::cheap`]): one whose occurrences [`Ctx::share_lets`]
    /// is worth folding back.
    pub(crate) fn has_costly_lets(&self) -> bool {
        (0..self.level()).any(|l| self.costly_let(l))
    }

    pub(super) fn costly_let(&self, level: usize) -> bool {
        matches!(self.lets.get(level), Some(Some(def)) if !crate::bind::cheap(&def.value))
    }

    /// `term`, a term in the context read back as written, with each
    /// occurrence of the value of a `let` in scope folded back to its
    /// variable, as zonking does for a metavariable's solution inside the
    /// `let` (`unify::zonk_in`); `None` if there's none. In a value, a
    /// `let`'s variable is its value, so a term the program runs, read
    /// back from one, would compute the value again at each occurrence
    /// instead of sharing it.
    ///
    /// A `let`'s value is looked for in two forms: as the context holds it,
    /// with the values of the `let`s it mentions in it, latest `let` first,
    /// so that it is folded whole before its parts are (`192 * length`
    /// computed with `length`'s value is no longer `192 * length`); then as
    /// written, with those `let`s as variables, earliest first, as zonking
    /// does.
    pub(crate) fn share_lets(&self, term: &Term) -> Result<Option<Term>> {
        let _scope = stitchwort_core::open_counts::scope("share_lets");
        use crate::unify::{cheaply, refold, value_forms, worth_folding};
        let g = self.g();
        let costly: Vec<usize> = (0..self.level()).filter(|&l| self.costly_let(l)).collect();
        let forms = |l: usize, value: &dyn Fn() -> stitchwort_core::budget::Result<Value>| {
            let Some(Some(def)) = self.lets.get(l) else {
                return Vec::new();
            };
            let env: Vec<Value> = (0..l).map(Value::var_unmarked).collect();
            cheaply(&g, || {
                let ty = eval(&g, &env, &def.ty)?;
                let proof =
                    stitchwort_core::value::mark_of_type(&g, &ty, &|_| None, l + 1_000_000)?
                        .is_proof();
                value_forms(&g, l, &value()?, proof)
            })
            .unwrap_or_default()
        };
        let mut around = Vec::new();
        for &l in costly.iter().rev() {
            for normal in forms(l, &|| Ok(self.env[l].clone())) {
                if worth_folding(&g, &normal) {
                    around.push((l, l, Rc::new(normal)));
                }
            }
        }
        for &l in &costly {
            let Some(Some(def)) = self.lets.get(l) else {
                continue;
            };
            let env: Vec<Value> = (0..l).map(Value::var_unmarked).collect();
            for normal in forms(l, &|| eval(&g, &env, &def.value)) {
                if worth_folding(&g, &normal) {
                    around.push((l, l, Rc::new(normal)));
                }
            }
        }
        if around.is_empty() {
            return Ok(None);
        }
        let shared = refold(&g, term.clone(), self.level(), &around).map_err(|e| match e {
            crate::unify::ZonkError::Resource(e) => e,
            crate::unify::ZonkError::Unsolved(_) => unreachable!("refolding solves nothing"),
        })?;
        Ok((!stitchwort_core::value::same_term(&shared, term)).then_some(shared))
    }

    /// `Ok(false)` if `a` and `b` can't be made equal; an error if it ran out
    /// of resources finding out.
    #[track_caller]
    #[must_use = "`false` means the two can't be made equal"]
    pub fn unify(&self, a: &Value, b: &Value) -> Result<bool> {
        Ok(unify(&self.u_typed(), self.level(), a, b)?)
    }

    /// [`Ctx::unify`] where the two are expected to be made equal (an
    /// unknown row or divergence settled to the value a rule demands): a
    /// failure (scope, occurs check) is a mismatch, not carried on from.
    pub(crate) fn unify_settling(&self, a: &Value, b: &Value) -> Result<()> {
        if self.unify(a, b)? {
            Ok(())
        } else {
            Err(self.mismatch(b, a))
        }
    }

    /// Whether `a` and `b` are equal by computation, solving nothing, with
    /// a computation stuck on an unknown solved since either was computed
    /// taken as what it computes to now. `value::conv` reads a solved
    /// unknown as its solution wherever it meets one (`Box ?a`, with `?a`
    /// solved as `Nat` since, is `Box Nat`), but a definition's `case` that
    /// was stuck on the unknown stays the stuck call, which isn't the
    /// constructor it now computes to (SW-862, SW-5640). So where `conv`
    /// says they differ and something has been solved, both are computed
    /// again (`interfaces::refresh`) and compared once more.
    pub(crate) fn conv_now(&self, a: &Value, b: &Value) -> Result<bool> {
        let g = self.g();
        if stitchwort_core::value::conv(&g, self.level(), a, b)? {
            return Ok(true);
        }
        if self.metas().meta_trail.borrow().is_empty() {
            return Ok(false);
        }
        let a = crate::interfaces::refresh(self, a)?;
        let b = crate::interfaces::refresh(self, b)?;
        Ok(stitchwort_core::value::conv(&g, self.level(), &a, &b)?)
    }

    /// The names the variables are shown by in a message (SW-1000): each by
    /// the name it can be referred to by here, if any (a `match` arm's own
    /// name for a variable an earlier arm named otherwise), else by its own;
    /// and never two different variables alike. Of variables shown alike,
    /// those that can't be referred to get a `✝`, and those still alike are
    /// numbered, the innermost unnumbered: `x✝`, then `x✝¹`, `x✝²`
    /// outwards. With `dagger`, every variable that can't be referred to
    /// gets a `✝`, as a goal's context lists it. A compiler-made `%x` or a
    /// `_` is left as it is.
    pub(crate) fn shown_names(&self, dagger: bool) -> Vec<Name> {
        let level = self.level();
        let mut referable: Vec<Option<&str>> = vec![None; level];
        let mut seen: stitchwort_core::collections::HashSet<&str> = Default::default();
        // A repeat's hidden binder can't be written: it is shown by the
        // name it repeats, which the dagger below marks.
        let mut repeats: Vec<Option<String>> = vec![None; level];
        for (position, (n, l)) in self.scope.iter().enumerate().rev() {
            if !seen.insert(n.as_str()) {
                continue;
            }
            if let Some(base) = repeat_base(n) {
                if *l < level && referable[*l].is_none() {
                    repeats[*l] = Some(base.to_string());
                }
                continue;
            }
            let shadowed = (self.locals.iter()).any(|x| x.name == *n && x.scope > position);
            if !shadowed && *l < level && referable[*l].is_none() {
                referable[*l] = Some(n);
            }
        }
        let mut shown: Vec<Name> = (referable.iter().zip(&self.names).zip(repeats))
            .map(|((r, raw), repeat)| match (r, repeat) {
                (Some(r), _) => Name::from(*r),
                (None, Some(repeat)) => Name::from(repeat),
                (None, None) => repeat_base(raw).map_or_else(|| raw.clone(), Name::from),
            })
            .collect();
        let mut count: stitchwort_core::collections::HashMap<Name, usize> = Default::default();
        for n in &shown {
            *count.entry(n.clone()).or_default() += 1;
        }
        for l in 0..level {
            let n = &shown[l];
            if referable[l].is_some() || n.starts_with('%') || &**n == "_" || n.contains('✝') {
                continue;
            }
            if dagger || count[n] > 1 {
                shown[l] = format!("{n}✝").into();
            }
        }
        // Those still alike, numbered from the innermost out.
        let mut later: stitchwort_core::collections::HashMap<Name, usize> = Default::default();
        for l in (0..level).rev() {
            if !shown[l].ends_with('✝') {
                continue;
            }
            let k = later.entry(shown[l].clone()).or_default();
            if *k > 0 {
                shown[l] = format!("{}{}", shown[l], superscript(*k)).into();
            }
            *k += 1;
        }
        shown
    }

    /// `term`, in this context, shown as it stands with what is solved of its
    /// unknowns put in, and nothing computed: its value may be costly, or have
    /// none while an unknown is open (`2.pow 64 * _` is unfolded as often as
    /// the number says). What a waiting check is shown as is made so, since it
    /// is made for every one, whether or not a message shows it.
    pub(crate) fn show_written(&self, term: &Term) -> String {
        let (g, names) = (self.g(), self.shown_names(false));
        let solved = crate::unify::zonk_in(&self.u(), self.level(), term, &|_| true, &[]).ok();
        pretty::term_for_message_in(&g, self.e, &names, solved.as_ref().unwrap_or(term))
    }

    pub fn show(&self, value: &Value) -> String {
        let g = self.g();
        let names = self.shown_names(false);
        match self.with_taken_proofs(value) {
            Some(shown) => pretty::value_for_message_in(&g, self.e, &names, &shown),
            None => pretty::value_for_message_in(&g, self.e, &names, value),
        }
    }

    /// `value` shown ([`Ctx::show`]) with each call of a `decreasing`
    /// definition's step as the definition's body, and the value with them so
    /// if it has any ([`crate::check::steps_as_bodies`]). It is read back once
    /// for both: reading it computes the calls in it, and a failed proof may
    /// be tried, and its error made, many times.
    pub(crate) fn show_opened(&self, value: &Value) -> (String, Option<Value>) {
        let (g, level) = (self.g(), self.level());
        // A proof taken out of the goal is put back in the value, not in what
        // it is read back as.
        if !self.taken_proofs_in_scope().is_empty() {
            let opened = crate::check::steps_as_bodies(&g, level, value);
            return (self.show(opened.as_ref().unwrap_or(value)), opened);
        }
        let Ok(term) = pretty::shown(&g, level, value) else {
            return ("…".into(), None);
        };
        match crate::check::steps_as_bodies_of(&g, level, &term) {
            Some(opened) => (self.show(&opened), Some(opened)),
            None => (self.show_term(&term), None),
        }
    }

    /// [`Ctx::show`], with `Bool` facts `e = True` written in full rather
    /// than as the proposition `e` (SW-7179).
    pub fn show_full_bool(&self, value: &Value) -> String {
        let g = self.g();
        let names = self.shown_names(false);
        match self.with_taken_proofs(value) {
            Some(shown) => pretty::value_for_message_full_bool_in(&g, self.e, &names, &shown),
            None => pretty::value_for_message_full_bool_in(&g, self.e, &names, value),
        }
    }

    /// The proofs a generalised `match` (`cases`) took out of its goal that
    /// are in scope ([`crate::matching::TakenProof`]), each with the value
    /// it was written with.
    pub(super) fn taken_proofs_in_scope(&self) -> Vec<(usize, Value)> {
        let taken = self.e.decl.taken_proofs.borrow();
        let level = self.level();
        if taken.iter().all(|t| t.level >= level) {
            return Vec::new();
        }
        let g = self.g();
        taken
            .iter()
            .filter(|t| t.level < level && t.vars <= self.env.len())
            .filter_map(|t| {
                let value = eval(&g, &self.env[..t.vars], &t.term).ok()?;
                Some((t.level, value))
            })
            .collect()
    }

    /// [`Ctx::taken_proofs_in_scope`], as terms shifted into the current
    /// context, for one already read back.
    pub(super) fn taken_terms_in_scope(&self) -> Vec<(usize, Term)> {
        let taken = self.e.decl.taken_proofs.borrow();
        let level = self.level();
        if taken.iter().all(|t| t.level >= level) {
            return Vec::new();
        }
        let g = self.g();
        taken
            .iter()
            .filter(|t| t.level < level && t.vars <= level)
            .filter_map(|t| Some((t.level, t.term.shift(&g, level - t.vars, 0).ok()?)))
            .collect()
    }

    /// `value` with the proofs a generalised `match` took out of its goal
    /// written as they were (`(Some v).get (h n)`), the goal at an arm as
    /// the user wrote it: display only, the value and the term are what they
    /// were (SW-6899). `None` if no such proof is in scope, the usual case.
    pub(crate) fn with_taken_proofs(&self, value: &Value) -> Option<Value> {
        let taken = self.taken_proofs_in_scope();
        let g = self.g();
        proofs_as_written(&g, &self.env, &taken, value)
    }

    /// What [`Ctx::with_taken_proofs`] needs, kept for a goal printed later
    /// (at the end of the declaration, after the proofs are dropped from the
    /// declaration): `None` if no such proof is in scope.
    pub(crate) fn taken_display(&self) -> Option<TakenDisplay> {
        let values = self.taken_proofs_in_scope();
        let terms = self.taken_terms_in_scope();
        if values.is_empty() && terms.is_empty() {
            return None;
        }
        Some(TakenDisplay {
            level: self.level(),
            env: self.env.clone(),
            values,
            terms,
        })
    }

    /// [`Ctx::with_taken_proofs`] for a term already read back: each proof
    /// written as it was. `None` if no such proof is in scope.
    pub(super) fn with_taken_proofs_term(&self, term: &Term) -> Option<Term> {
        let taken = self.taken_terms_in_scope();
        let g = self.g();
        proofs_as_written_term(&g, self.level(), &taken, term)
    }

    /// [`Ctx::show`], but every call stays a call: the value as written,
    /// after filling in the arguments, rather than what it computes to.
    pub fn show_as_written(&self, value: &Value) -> String {
        match stitchwort_core::value::quote_as_written_shown(&self.g(), self.level(), value) {
            Ok(term) => self.show_term(&term),
            Err(_) => "…".into(),
        }
    }

    /// [`Ctx::show_as_written`], with `Bool` facts written in full
    /// ([`Ctx::show_full_bool`]).
    pub(super) fn show_as_written_full_bool(&self, value: &Value) -> String {
        match stitchwort_core::value::quote_as_written_shown(&self.g(), self.level(), value) {
            Ok(term) => self.show_term_full_bool(&term),
            Err(_) => "…".into(),
        }
    }

    /// [`Ctx::show`] for one side of an equation written `a = b`.
    pub fn show_side(&self, value: &Value) -> String {
        let g = self.g();
        let names = self.shown_names(false);
        match self.with_taken_proofs(value) {
            Some(shown) => pretty::side_for_message_in(&g, self.e, &names, &shown),
            None => pretty::side_for_message_in(&g, self.e, &names, value),
        }
    }

    /// [`Ctx::show`], but with calls unfolded: what `value` computes to,
    /// for a message that says so.
    pub fn show_unfolded(&self, value: &Value) -> String {
        self.show_computed(self.read_unfolded(value).as_ref())
    }

    /// `value` read back for [`Ctx::show_unfolded`]: `None` where that takes
    /// too much.
    pub(crate) fn read_unfolded(&self, value: &Value) -> Option<Term> {
        // A message shows a few hundred characters of the top of a value, so
        // only this many levels are read back (and [`UNFOLD_NODES`] nodes,
        // for a value that is wide rather than deep). Twice as many in an
        // error that is reported for sure: a decision is told to be what
        // `a == b` computes to only where all of it was read.
        const UNFOLD_DEPTH: usize = 12;
        let depth = match self.e.present.reported.get() {
            true => 2 * UNFOLD_DEPTH,
            false => UNFOLD_DEPTH,
        };
        let read = |depth: usize| {
            let read = || {
                Ok(stitchwort_core::value::quote_unfolded_shown_to_depth(
                    &self.g(),
                    self.level(),
                    value,
                    UNFOLD_NODES,
                    depth,
                )?)
            };
            self.within_note_work(read)
        };
        // `--full-goals` shows all of it, if that isn't too much; else the top.
        let whole = pretty::full_terms().then(|| read(usize::MAX)).flatten();
        whole.or_else(|| read(depth))
    }

    /// What [`Ctx::read_unfolded`] gave, shown.
    pub(crate) fn show_computed(&self, term: Option<&Term>) -> String {
        let Some(term) = term else {
            return "…".into();
        };
        let taken = self.with_taken_proofs_term(term);
        let term = taken.as_ref().unwrap_or(term);
        pretty::computed_for_message_in(&self.g(), self.e, &self.shown_names(false), term)
    }

    /// `shown`, or if that is a number cut off, all the digits of it: `read` is
    /// its value read back.
    pub(crate) fn number_in_full(
        &self,
        shown: String,
        read: impl FnOnce() -> Option<Term>,
    ) -> String {
        if !crate::shown::is_number(&shown, true) {
            return shown;
        }
        match read() {
            Some(term) => pretty::term_in(&self.g(), self.e, &self.shown_names(false), &term),
            None => shown,
        }
    }

    /// `d`, an error that an automatic argument of the call
    /// [`Ctx::auto_call`] can't be settled, with the note that the called
    /// definition's `@[auto.help]` gives, if it has one.
    pub(crate) fn auto_help(&self, d: Diagnostic) -> Diagnostic {
        match &self.auto_call {
            Some(crate::auto::Wanted::Call(call)) => self.help_of(call.to, d),
            _ => d,
        }
    }

    /// Whether the definition `id` has an `@[auto.help]`.
    pub(crate) fn has_help(&self, id: stitchwort_core::DefId) -> bool {
        self.e.tables.auto_helps.get(&id).is_some()
    }

    /// `d`, an error about an argument of a call of `id`, with the note that
    /// the definition's `@[auto.help]` gives, if it has one.
    pub(crate) fn help_of(&self, id: stitchwort_core::DefId, d: Diagnostic) -> Diagnostic {
        match self.e.tables.auto_helps.get(&id) {
            Some(help) => d.with_note(help.as_str()),
            None => d,
        }
    }

    /// `d` with the "is opaque" notes (docs/proposals/opaque-definitions.md
    /// §6.10) for the opaque definitions left folded in `values`, the sides
    /// of a failed comparison. Error path only.
    pub fn with_opaque_notes(&self, d: Diagnostic, values: &[&Value]) -> Diagnostic {
        let sides: Vec<NoteSide> = values.iter().map(|v| NoteSide::new(v)).collect();
        self.with_opaque_notes_in(d, &sides)
    }

    /// [`Ctx::with_opaque_notes`] over sides already (or yet to be) read back.
    pub(crate) fn with_opaque_notes_in(&self, d: Diagnostic, sides: &[NoteSide]) -> Diagnostic {
        let g = self.g();
        if self.e.only_tested() || crate::opaque::none_opaque(&g) {
            return d;
        }
        let terms: Vec<Term> = sides
            .iter()
            .filter_map(|s| self.normal_of(s).cloned())
            .collect();
        let ids = crate::opaque::declined_in(&g, &terms);
        crate::opaque::opaque_notes(self.e, &ids)
            .into_iter()
            .fold(d, Diagnostic::with_note)
    }

    /// `d` with a note for each hypothesis `h: e = C` (`C` a constructor)
    /// whose `e` occurs inside a function in `values`, as they compute
    /// (SW-882): `byComputing` and `cases` compute and split, but don't rewrite with
    /// `h`, so `anyRemoved (ys => ok x && …) rest` keeps its `ok x` though
    /// `step: ok x = True` is in scope. `rewrite h` reaches it, since `e`
    /// can't mention the function's parameter. If `e` is a `match`'s
    /// scrutinee, the occurrence came in after the `match` refined the goal
    /// (from a lemma's statement, or a term written in the branch). Error
    /// path only.
    pub(crate) fn with_unused_equation_notes(
        &self,
        d: Diagnostic,
        values: &[&Value],
    ) -> Diagnostic {
        let sides: Vec<NoteSide> = values.iter().map(|v| NoteSide::new(v)).collect();
        self.with_unused_equation_notes_in(d, &sides)
    }

    /// [`Ctx::with_unused_equation_notes`] over sides already (or yet to be)
    /// read back.
    pub(crate) fn with_unused_equation_notes_in(
        &self,
        mut d: Diagnostic,
        sides: &[NoteSide],
    ) -> Diagnostic {
        let g = self.g();
        let level = self.level();
        // Not inside a proof the compiler made of a decision's: it holds the
        // test of an `if` already taken to its branch, which no `rewrite`
        // would reach or need to.
        let hay: Vec<Term> = (sides.iter().filter_map(|s| self.normal_of(s)))
            .map(|t| crate::carry::without_made_proofs(&g, t, level).unwrap_or_else(|_| t.clone()))
            .collect();
        if hay.is_empty() {
            return d;
        }
        for l in (0..level).rev() {
            let Some(name) = self.name_of_level(l) else {
                continue;
            };
            // A split's own hypothesis (`%case1`) can't be written: one of
            // the same proposition that can be is the name to offer.
            let name = match name.starts_with('%') {
                false => name,
                true => {
                    let same = |m: &usize| {
                        stitchwort_core::value::conv(&g, level, &self.types[*m], &self.types[l])
                            .unwrap_or(false)
                    };
                    let written = (0..level).rev().filter(|m| *m != l).find(|m| {
                        self.name_of_level(*m)
                            .is_some_and(|n| !n.starts_with('%') && !n.starts_with('_'))
                            && same(m)
                    });
                    match written.and_then(|m| self.name_of_level(m)) {
                        Some(name) => name,
                        None => continue,
                    }
                }
            };
            let Ok(Value::Eq(_, lhs, rhs)) = force(&g, self.types[l].clone()) else {
                continue;
            };
            if !matches!(
                force(&g, (*rhs).clone()),
                Ok(Value::Ctor(..) | Value::Nat(_))
            ) {
                continue;
            }
            let Some(needle) = self.quote_for_note(&lhs) else {
                continue;
            };
            if matches!(needle.strip_loc(), Term::Ctor(..) | Term::Nat(_)) {
                continue;
            }
            let under_binder = |t: &Term| {
                t.subterms().any(|(sub, under)| {
                    under > 0 && crate::matching::same_shifted(&needle, sub, under, 0)
                })
            };
            if !hay.iter().any(under_binder) {
                continue;
            }
            let shown = pretty::term_for_message_in(&g, self.e, &self.shown_names(false), &needle);
            let ty = self.show(&self.types[l]);
            let matched = self.scrutinees.iter().any(|(base, s, ..)| {
                s.shift(&g, level - base, 0)
                    .is_ok_and(|s| crate::matching::same(&s, &needle))
            });
            let why = if matched {
                format!(
                    " This `{shown}` came in after the `match` on it (from a lemma's statement \
                     or a term written in the branch), so the `match` didn't replace it."
                )
            } else {
                String::new()
            };
            d = d.with_note(format!(
                "`{shown}` is inside a function here, where `{name}: {ty}` isn't used: `byComputing` \
                 and `cases` compute, but don't rewrite with a hypothesis.{why} `rewrite \
                 {name} then …` does, as `{shown}` doesn't mention the function's parameter"
            ));
        }
        d
    }

    /// [`Ctx::show`], with the arguments the compiler fills in.
    pub fn show_hidden(&self, value: &Value) -> String {
        let g = self.g();
        let names = self.shown_names(false);
        match self.with_taken_proofs(value) {
            Some(shown) => pretty::value_for_message_hidden_in(&g, self.e, &names, &shown),
            None => pretty::value_for_message_hidden_in(&g, self.e, &names, value),
        }
    }

    /// [`Ctx::show`], with each move of a computation to another order of
    /// its row's abilities shown ([`pretty::value_for_message_moves_in`]).
    pub fn show_moves(&self, value: &Value) -> String {
        let g = self.g();
        let names = self.shown_names(false);
        match self.with_taken_proofs(value) {
            Some(shown) => pretty::value_for_message_moves_in(&g, self.e, &names, &shown),
            None => pretty::value_for_message_moves_in(&g, self.e, &names, value),
        }
    }

    /// `term`, showing what `also` says besides
    /// ([`pretty::term_for_message_showing_in`]).
    pub(super) fn show_term_showing(
        &self,
        term: &Term,
        also: pretty::Unprinted,
        full_bool: bool,
    ) -> String {
        let g = self.g();
        let names = self.shown_names(false);
        pretty::term_for_message_showing_in(&g, self.e, &names, term, also, full_bool)
    }

    /// [`Ctx::show_hidden`], with `Bool` facts written in full
    /// ([`Ctx::show_full_bool`]).
    pub fn show_hidden_full_bool(&self, value: &Value) -> String {
        let g = self.g();
        let names = self.shown_names(false);
        match self.with_taken_proofs(value) {
            Some(shown) => {
                pretty::value_for_message_hidden_full_bool_in(&g, self.e, &names, &shown)
            }
            None => pretty::value_for_message_hidden_full_bool_in(&g, self.e, &names, value),
        }
    }

    /// Whether `a` and `b` differ only in arguments the compiler fills in,
    /// as shown (calls folded) or as computed. Error path only.
    pub fn differ_only_in_hidden(&self, a: &Value, b: &Value) -> bool {
        self.differ_only_in_hidden_in(&NoteSide::new(a), &NoteSide::new(b))
    }

    /// [`Ctx::differ_only_in_hidden`] over sides already (or yet to be) read back.
    pub(crate) fn differ_only_in_hidden_in(&self, a: &NoteSide, b: &NoteSide) -> bool {
        let g = self.g();
        [
            (self.shown_of(a), self.shown_of(b)),
            (self.normal_of(a), self.normal_of(b)),
        ]
        .iter()
        .any(|pair| match pair {
            (Some(x), Some(y)) => pretty::differ_only_in_hidden(&g, x, y),
            _ => false,
        })
    }

    /// Where what `a` and `b` compute to first differ, as a note. Error
    /// path only.
    pub fn first_difference_note(&self, a: &Value, b: &Value) -> Option<String> {
        self.first_difference(a, b).map(difference_note)
    }

    /// [`Self::first_difference_note`], but nothing when the parts that
    /// differ are the whole sides, which the message has shown already.
    pub fn first_difference_inside_note(&self, a: &Value, b: &Value) -> Option<String> {
        let found = self.first_difference(a, b)?;
        if found.left == self.show(a) && found.right == self.show(b) {
            return None;
        }
        Some(difference_note(found))
    }

    /// Where what `a` and `b` compute to first differ, when that is below
    /// their outermost layer and printed apart. Error path only.
    pub(super) fn first_difference(&self, a: &Value, b: &Value) -> Option<pretty::Difference> {
        let found = match self.read_for_difference(a, b) {
            Some((x, y)) => {
                pretty::first_difference_in(&self.g(), self.e, &self.shown_names(false), &x, &y)?
            }
            // Too large to read back whole.
            None => crate::shown_apart::first_apart(self, a, b)?,
        };
        if found.left == found.right || found.left == "…" || found.right == "…" {
            return None;
        }
        Some(found)
    }

    /// Where what `a` and `b` compute to first differ, when that is in how a
    /// computation was moved between rows of abilities. Error path only.
    pub(crate) fn moves_apart(&self, a: &Value, b: &Value) -> Option<pretty::MovesApart> {
        let (x, y) = self.read_for_difference(a, b)?;
        pretty::moves_apart_in(&self.g(), self.e, &self.shown_names(false), &x, &y)
    }

    /// Where `a` and `b` first differ, as written or as computed, when that is
    /// in a computation that only one of them moves to more abilities. Error
    /// path only.
    pub(super) fn moved_on_one_side(&self, a: &Value, b: &Value) -> Option<pretty::MovedOnOneSide> {
        let names = self.shown_names(false);
        let moved =
            |x: &Term, y: &Term| pretty::moved_on_one_side_in(&self.g(), self.e, &names, x, y);
        // As written first, and with only the types' own names unfolded: the
        // program has its name there, and what it computes to may be too large
        // to read back.
        let folded = |a: &Value, b: &Value| {
            let (left, right) = (NoteSide::new(a), NoteSide::new(b));
            moved(self.shown_of(&left)?, self.shown_of(&right)?)
        };
        if let Some(found) = folded(a, b) {
            return Some(found);
        }
        let g = self.g();
        if let (Ok(a), Ok(b)) = (force(&g, a.clone()), force(&g, b.clone()))
            && let Some(found) = folded(&a, &b)
        {
            return Some(found);
        }
        let (x, y) = self.read_for_difference(a, b)?;
        moved(&x, &y)
    }

    /// What `a` and `b` compute to, for comparing the two.
    pub(super) fn read_for_difference(&self, a: &Value, b: &Value) -> Option<(Term, Term)> {
        let g = self.g();
        let level = self.level();
        // Read back only this deep: `Parse.exactly 2^128 p` unfolds 2^128
        // levels deep (SW-2580). Deeper parts are `…` on both sides, which
        // compare alike, so a difference is only found above the depth.
        const DIFFERENCE_DEPTH: usize = 256;
        let shown = |v| {
            let read = || {
                Ok(stitchwort_core::value::quote_unfolded_shown_to_depth(
                    &g,
                    level,
                    v,
                    UNFOLD_NODES,
                    DIFFERENCE_DEPTH,
                )?)
            };
            self.within_note_work(read)
        };
        Some((shown(a)?, shown(b)?))
    }

    /// `d` with a note saying the sides are different updates, for two
    /// sides that print alike but whose values, as shown or computed, call
    /// two different helpers of updates (each prints as `{ x | f = s }`).
    /// Error path only.
    pub fn with_alike_updates_note(&self, d: Diagnostic, values: &[&Value]) -> Diagnostic {
        let sides: Vec<NoteSide> = values.iter().map(|v| NoteSide::new(v)).collect();
        self.with_alike_updates_note_in(d, &sides)
    }

    /// [`Ctx::with_alike_updates_note`] over sides already (or yet to be)
    /// read back.
    pub(crate) fn with_alike_updates_note_in(
        &self,
        d: Diagnostic,
        sides: &[NoteSide],
    ) -> Diagnostic {
        let mut helpers: Vec<stitchwort_core::DefId> = Vec::new();
        for side in sides {
            let terms = [self.shown_of(side), self.normal_of(side)];
            for term in terms.iter().flatten() {
                for (t, _) in term.subterms() {
                    if let Term::Def(id) = t
                        && self.e.tables.update_shown.contains_key(id)
                        && !helpers.contains(id)
                    {
                        helpers.push(*id);
                    }
                }
            }
        }
        if helpers.len() < 2 {
            return d;
        }
        d.with_note(
            "these are different updates that print alike: each `{ x | f = s }` is made into a \
             hidden function of its own, and two are equal only when they replace the same \
             fields with the same values and neither calls the definition it's written in \
             (here they may differ in a part shown as `…`, or one may be in a recursive \
             definition); to prove something about both, name the update as a `def` and use \
             it in both places",
        )
    }
}

/// How many of the innermost slots evaluating `term` reads (one more than
/// its largest variable index; 0 if it has none), when it's small and made
/// only of forms whose evaluation reads its environment by index and keeps
/// none of it: variables, globals, metavariables, literals, applications,
/// constructors and types applied, equations, projections, annotations and
/// locations. `None` for anything else: a binder (a closure keeps its
/// environment, and walks over values such as `unknowns_met` look inside
/// it), a case (whose tree works with levels), `J` or a
/// quotient form (a stuck one keeps its environment), or a term past the
/// size limit, which isn't worth walking.
fn reach(term: &Term) -> Option<usize> {
    const LIMIT: usize = 256;
    let mut used = 0;
    let mut todo = vec![term];
    let mut walked = 0;
    while let Some(t) = todo.pop() {
        walked += 1;
        if walked > LIMIT {
            return None;
        }
        match t {
            Term::Var(ix) => used = used.max(ix + 1),
            Term::Def(_)
            | Term::Meta(_)
            | Term::Nat(_)
            | Term::Chars(_)
            | Term::Sort(_)
            | Term::Refl => {}
            Term::Data(_, args) | Term::Ctor(_, _, args) => todo.extend(args.iter().map(|a| &**a)),
            Term::App(f, a, _) => todo.extend([&**f, &**a]),
            Term::Ann(e, _) | Term::Loc(_, e) | Term::Proj(_, _, e) => todo.push(e),
            Term::Eq(ty, x, y) => {
                todo.extend(ty.as_deref());
                todo.extend([&**x, &**y]);
            }
            Term::Pi(..)
            | Term::Lam(..)
            | Term::Let(..)
            | Term::Case(..)
            | Term::NumCase(..)
            | Term::J(..)
            | Term::Quot(..) => return None,
        }
    }
    Some(used)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn app(f: Term, a: Term) -> Term {
        Term::App(Rc::new(f), Rc::new(a), Icit::Explicit)
    }

    #[test]
    fn reach_counts_the_innermost_slots_read() {
        assert_eq!(reach(&Term::Refl), Some(0));
        assert_eq!(reach(&Term::Var(0)), Some(1));
        assert_eq!(reach(&app(Term::Var(1), Term::Var(4))), Some(5));
    }

    #[test]
    fn reach_gives_up_on_binders_and_large_terms() {
        let lam = Term::Lam(
            "x".into(),
            Icit::Explicit,
            Rc::new(Term::Var(0)),
            ProofMark::Unknown,
        );
        assert_eq!(reach(&app(Term::Var(0), lam)), None);
        let long = (0..300).fold(Term::Var(0), |t, _| app(t, Term::Refl));
        assert_eq!(reach(&long), None);
    }
}
