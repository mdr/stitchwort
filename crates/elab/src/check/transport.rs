use super::*;

impl<'e> Ctx<'e> {
    /// SW-1538: `term`, a proof of `found`, rewritten along a `match`'s
    /// named equation `h: e = s` where one of `found` and `expected` has the
    /// scrutinee `e` and the other the branch's value of `s`. The `match`
    /// refines the goal and the hypotheses but not the type of a term
    /// written in the branch (a lemma's result, or `h` itself), and not a
    /// goal that comes to mention `e` only later (after a `rewrite`), so
    /// either can meet the other form; without this, only `rewrite h at t
    /// in t` (or `rfl` for `h`) fixes the mismatch. Proofs only, so nothing
    /// that runs is transported. `None` when no such equation fits.
    pub(crate) fn along_match_equation(
        &mut self,
        term: &Term,
        found: &Value,
        expected: &Value,
    ) -> Result<Option<Term>> {
        // Only on the way to a mismatch: anything that fails here but for
        // running out of resources leaves that mismatch to be reported.
        if (self.scrutinees.is_empty() && self.uncomputed_scrutinees.is_empty())
            || !crate::rewrite::is_proof_type(self, found).unwrap_or(false)
        {
            return Ok(None);
        }
        self.note_equation_wanted(&[found, expected]);
        let mut ran_out = !self.uncomputed_scrutinees.is_empty();
        if self.scrutinees.iter().any(|s| s.4.is_some()) {
            let attempt = crate::undo::attempt(self, |cx| {
                cx.along_match_equation_now(term, found, expected, &mut ran_out)
            });
            match attempt {
                Ok(Some(Some(built))) => return Ok(Some(built)),
                Ok(_) => {}
                // A side too large to read back unfolded.
                Err(e) if crate::undo::recoverable(self, &e) => {
                    let g = self.g();
                    let noted = g.machine.budget.take_too_large();
                    let built = self.along_equation_as_written(term, found, expected)?;
                    if built.is_none() {
                        g.machine.budget.set_too_large(noted);
                        return Err(e);
                    }
                    return Ok(built);
                }
                Err(e) => return Err(e),
            }
        }
        match ran_out {
            true => self.along_equation_as_written(term, found, expected),
            false => Ok(None),
        }
    }

    /// [`Ctx::along_match_equation`] where the scrutinee is too large to
    /// compute, or comparing what it computes to with how it is written ran
    /// out, as for a write to a table of nine columns (SW-8622): the
    /// scrutinee is replaced where the side shows it as the equation does,
    /// and nothing is said of copies that a call hides. The transport checks
    /// both sides, so a copy missed only leaves the mismatch.
    #[inline(never)]
    fn along_equation_as_written(
        &mut self,
        term: &Term,
        found: &Value,
        expected: &Value,
    ) -> Result<Option<Term>> {
        let g = self.g();
        let level = self.level();
        let mut equations: Vec<(usize, Span)> = (self.scrutinees.iter())
            .chain(&self.uncomputed_scrutinees)
            .filter_map(|(_, _, span, _, equation)| Some(((*equation)?, *span)))
            .collect();
        // The innermost first.
        equations.sort_unstable_by_key(|&(equation, _)| std::cmp::Reverse(equation));
        let mut budget = crate::rewrite::search_budget(self);
        let snapshot = crate::undo::Snapshot::take(self);
        let built = g
            .machine
            .budget
            .limited(&mut budget, || -> Result<Option<Term>> {
                for (equation, span) in equations {
                    let built = crate::undo::attempt(self, |cx| {
                        let Value::Eq(carrier, lhs_value, rhs_value) =
                            force(&g, cx.types[equation].clone())?
                        else {
                            return Ok(None);
                        };
                        let (lhs, rhs) =
                            (cx.quote_folded(&lhs_value)?, cx.quote_folded(&rhs_value)?);
                        let along = Along {
                            term,
                            carrier: &carrier,
                            lhs_value: &lhs_value,
                            lhs: &lhs,
                            rhs: &rhs,
                            equation,
                        };
                        for (forward, source, value_side) in
                            [(true, found, expected), (false, expected, found)]
                        {
                            let written = cx.quote_folded(source)?;
                            if !crate::matching::occurs(&lhs, &written) {
                                continue;
                            }
                            let generalised =
                                abstract_needle(&g, &written, level, &lhs, 1, &Term::Var(0))?;
                            let sides = (&generalised, &written);
                            let built = crate::undo::attempt(cx, |cx| {
                                cx.transport_along(&along, forward, sides, source, value_side)
                            })?;
                            if let Some(Some(built)) = built {
                                return Ok(Some(built));
                            }
                        }
                        Ok(None)
                    })?;
                    if let Some(Some(built)) = built {
                        let outcome = crate::matching::AsWritten::Unconfirmed;
                        crate::matching::report_transport(outcome, span);
                        return Ok(Some(built));
                    }
                }
                Ok(None)
            });
        match built {
            Ok(Some(built)) => Ok(built),
            // Out of its own steps, or too large to read back: neither undoes
            // anything.
            Ok(None) => {
                snapshot.restore(self);
                Ok(None)
            }
            Err(e) if crate::undo::recoverable(self, &e) => {
                crate::undo::recovered(self);
                snapshot.restore(self);
                Ok(None)
            }
            Err(e) => Err(e),
        }
    }

    /// The scrutinees of the unnamed `match`es whose alternatives are being
    /// checked, those the `match` left uncomputed after the others.
    pub(crate) fn unnamed_scrutinees(&self) -> Vec<ArmScrutinee> {
        (self.scrutinees.iter())
            .chain(&self.unread_scrutinees)
            .filter(|s| s.4.is_none())
            .cloned()
            .collect()
    }

    /// Notes, for each enclosing unnamed `match` whose scrutinee occurs in
    /// one of `sides` (as types hold them), that an arm wanted its equation:
    /// if the arms fail, the `match` checks them again with a hidden one
    /// (`matching::in_arms_or_equation`, match-refinement.md R2).
    pub(crate) fn note_equation_wanted(&self, sides: &[&Value]) {
        self.note_unread_equation_wanted(sides);
        if self.scrutinees.iter().all(|s| s.4.is_some()) {
            return;
        }
        let g = self.g();
        let level = self.level();
        // Within READ_STEPS each: a side too large or too slow to compute
        // only isn't searched.
        let quoted: Vec<Term> = (sides.iter())
            .filter_map(|side| {
                within_read_steps(&g, || quote_unfolded(&g, level, side)).unwrap_or_else(|_| {
                    crate::undo::recovered(self);
                    None
                })
            })
            .collect();
        let mut taken: Option<Vec<Term>> = None;
        let mut wanted = self.e.decl.equation_wanted.borrow_mut();
        for (base, needle, span, _, equation) in &self.scrutinees {
            if equation.is_some() || wanted.contains(span) {
                continue;
            }
            let Ok(needle) = needle.shift(&g, level - base, 0) else {
                continue;
            };
            let in_one =
                |sides: &[Term]| (sides.iter()).any(|t| crate::matching::occurs(&needle, t));
            if in_one(&quoted) {
                wanted.push(*span);
                continue;
            }
            let taken = taken.get_or_insert_with(|| {
                (quoted.iter().filter_map(|t| self.with_fields_taken(t))).collect()
            });
            if in_one(taken) && self.may_use_fields_taken() {
                wanted.push(*span);
            }
        }
    }

    /// `side`, read back here, with the fields of the records written out in
    /// it taken (`matching/fields.rs`), as a scrutinee's equation is looked
    /// for where it isn't found without. `None` if there are none, or if this
    /// check may not look so, or has noted already that one is there.
    fn with_fields_taken(&self, side: &Term) -> Option<Term> {
        if !crate::unfold_path::late_enabled()
            || !self.e.decl.cases_followed.may_take_fields()
            || self.e.decl.last_check.noted_fields()
            || !crate::matching::has_field_to_take(side)
        {
            return None;
        }
        crate::matching::fields_taken(self, side).ok()
    }

    /// Whether a scrutinee found so is to be used: only in the last check of
    /// the body ([`crate::last_check`]), for which it is else noted. The `match`
    /// around is then made again without if it fails.
    fn may_use_fields_taken(&self) -> bool {
        let may = self.e.decl.last_check.uses_fields();
        if may {
            crate::unfold_path::note_late(self);
            self.e.decl.cases_followed.note_fields();
        }
        may
    }

    /// [`Ctx::note_equation_wanted`] for the unnamed scrutinees the `match`
    /// left uncomputed ([`Ctx::unread_scrutinees`]): compared as written,
    /// each side and the scrutinee read back folded, within [`READ_STEPS`]
    /// each. A read that takes more, or fails, only means the scrutinee
    /// isn't noted.
    pub(super) fn note_unread_equation_wanted(&self, sides: &[&Value]) {
        if self.unread_scrutinees.iter().all(|s| s.4.is_some()) {
            return;
        }
        let g = self.g();
        let level = self.level();
        let read = |value: &Value| -> Option<Term> {
            match within_read_steps(&g, || quote_folded(&g, level, value)) {
                Ok(read) => read,
                Err(_) => {
                    crate::undo::recovered(self);
                    None
                }
            }
        };
        let mut quoted: Option<Vec<Term>> = None;
        for (base, term, span, _, equation) in &self.unread_scrutinees {
            if equation.is_some() || self.e.decl.equation_wanted.borrow().contains(span) {
                continue;
            }
            let needle = within_read_steps(&g, || -> Result<Term> {
                let value = self.eval(&term.shift(&g, level - base, 0)?)?;
                Ok(quote_folded(&g, level, &value)?)
            });
            let Some(needle) = needle.unwrap_or_else(|_| {
                crate::undo::recovered(self);
                None
            }) else {
                continue;
            };
            let quoted =
                quoted.get_or_insert_with(|| sides.iter().filter_map(|s| read(s)).collect());
            if quoted.iter().any(|t| crate::matching::occurs(&needle, t)) {
                self.e.decl.equation_wanted.borrow_mut().push(*span);
            }
        }
    }

    /// The normal form, here, of a scrutinee of [`Ctx::unread_scrutinees`]
    /// (`term`, elaborated at level `base`), as [`crate::matching`]'s
    /// occurrence test would have computed it, within [`READ_STEPS`].
    /// `None` if it takes more, or fails, or if it isn't stuck (a literal or
    /// a constructor's value): rewriting every copy of that in the goal
    /// could reach into a type, as an index, and make the motive ill-typed.
    pub(super) fn unread_normal(&self, base: usize, term: &Term) -> Option<Term> {
        let g = self.g();
        let level = self.level();
        let read = within_read_steps(&g, || -> Result<Option<Term>> {
            let value = force(&g, self.eval(&term.shift(&g, level - base, 0)?)?)?;
            if !matches!(value, Value::Neutral(..)) {
                return Ok(None);
            }
            Ok(Some(quote_unfolded(&g, level, &value)?))
        });
        read.map(Option::flatten).unwrap_or_else(|_| {
            crate::undo::recovered(self);
            None
        })
    }

    /// `prove(goal)`, where `goal` is `expected` with an enclosing
    /// `match`'s scrutinee `e` rewritten to the arm's value `p` along the
    /// `match`'s equation, carried back to a proof of `expected`: for a
    /// closer (`byComputing`) whose goal still has `e` once computed, a
    /// copy that a definition uncovered only once the `match` had replaced
    /// another (match-refinement.md R3). Each round rewrites every `e` the
    /// goal shows, and may let it compute to show another; at most
    /// [`REFINE_ROUNDS`] rounds, then `E-MATCH-ROUNDS`. `None` if no
    /// enclosing `match` with an equation has its scrutinee in the goal, or
    /// if `prove` still fails on the rewritten goal; whatever was solved is
    /// then undone. Tried only after `prove` failed on `expected` itself.
    pub(crate) fn refined_again(
        &mut self,
        expected: &Value,
        prove: &dyn Fn(&mut Ctx, &Value) -> Result<Term>,
    ) -> Result<Option<Term>> {
        if self.scrutinees.is_empty() && self.unread_scrutinees.is_empty() {
            return Ok(None);
        }
        self.note_equation_wanted(&[expected]);
        if (self.scrutinees.iter())
            .chain(&self.unread_scrutinees)
            .all(|s| s.4.is_none())
        {
            return Ok(None);
        }
        let attempt = crate::undo::transaction(self, |cx| {
            let mut goal = expected.clone();
            // Each round's rewrite and the goal it rewrote.
            let mut rounds: Vec<(ScrutineeRewrite, Value)> = Vec::new();
            while let Some((rewrite, rewritten)) = cx.rewrite_scrutinee(&goal)? {
                if rounds.len() == REFINE_ROUNDS {
                    return Err(rounds_error(cx, rewrite.span));
                }
                rounds.push((rewrite, goal));
                goal = rewritten;
                let Some(mut term) = crate::undo::attempt(cx, |cx| prove(cx, &goal))? else {
                    continue;
                };
                let mut proved = goal;
                for (rewrite, before) in rounds.into_iter().rev() {
                    let Some(back) = cx.carry_back(&rewrite, &term, &before, &proved)? else {
                        return Ok(None);
                    };
                    term = back;
                    proved = before;
                }
                return Ok(Some(term));
            }
            Ok(None)
        });
        match attempt {
            Err(e) if !crate::undo::fatal(&e) && e.code != "E-MATCH-ROUNDS" => Ok(None),
            other => other,
        }
    }

    /// One round of [`Ctx::refined_again`]: `goal` with the innermost
    /// enclosing scrutinee that has an equation and occurs in it rewritten
    /// to the arm's value, and how.
    pub(super) fn rewrite_scrutinee(
        &mut self,
        goal: &Value,
    ) -> Result<Option<(ScrutineeRewrite, Value)>> {
        let g = self.g();
        let level = self.level();
        let goal_term = quote_unfolded(&g, level, goal)?;
        // Those whose normal form the `match` has first, as before; then
        // those it left uncomputed, read back here.
        let candidates: Vec<(usize, Term, Span, usize, bool)> =
            (self.scrutinees.iter().rev())
                .map(|(base, needle, span, _, equation)| {
                    (*base, needle.clone(), *span, *equation, false)
                })
                .chain((self.unread_scrutinees.iter().rev()).map(
                    |(base, term, span, _, equation)| (*base, term.clone(), *span, *equation, true),
                ))
                .filter_map(|(base, t, span, equation, unread)| {
                    Some((base, t, span, equation?, unread))
                })
                .collect();
        let with_taken = match candidates.is_empty() {
            true => None,
            false => self.with_fields_taken(&goal_term),
        };
        // First in the goal as it was read.
        let places = (std::iter::once((&goal_term, false)))
            .chain(with_taken.as_ref().map(|t| (t, true)))
            .flat_map(|place| candidates.iter().map(move |c| (place, c)));
        for ((goal_term, taken), (base, needle, span, equation, unread)) in places {
            let (span, equation) = (span, *equation);
            let needle = match unread {
                false => needle.shift(&g, level - base, 0).ok(),
                true => self.unread_normal(*base, needle),
            };
            let Some(needle) = needle else {
                continue;
            };
            if !crate::matching::occurs(&needle, goal_term) || taken && !self.may_use_fields_taken()
            {
                continue;
            }
            let Value::Eq(carrier, lhs_value, rhs_value) = force(&g, self.types[equation].clone())?
            else {
                continue;
            };
            let generalised = abstract_needle(&g, goal_term, level, &needle, 1, &Term::Var(0))?;
            let rhs = quote_unfolded(&g, level, &rhs_value)?;
            let rewritten = self.eval(&Term::app(
                Term::Lam(
                    "y".into(),
                    Icit::Explicit,
                    Rc::new(generalised.clone()),
                    ProofMark::Unknown,
                ),
                rhs.clone(),
            ))?;
            let rewrite = ScrutineeRewrite {
                carrier: (*carrier).clone(),
                lhs: quote_unfolded(&g, level, &lhs_value)?,
                lhs_value: (*lhs_value).clone(),
                rhs,
                equation,
                generalised,
                goal_term: goal_term.clone(),
                span: *span,
            };
            return Ok(Some((rewrite, rewritten)));
        }
        Ok(None)
    }

    /// `term`, a proof of `proved` (`before` rewritten by `rewrite`),
    /// carried back along the equation to a proof of `before`.
    pub(super) fn carry_back(
        &mut self,
        rewrite: &ScrutineeRewrite,
        term: &Term,
        before: &Value,
        proved: &Value,
    ) -> Result<Option<Term>> {
        let along = Along {
            term,
            carrier: &rewrite.carrier,
            lhs_value: &rewrite.lhs_value,
            lhs: &rewrite.lhs,
            rhs: &rewrite.rhs,
            equation: rewrite.equation,
        };
        self.transport_along(
            &along,
            false,
            (&rewrite.generalised, &rewrite.goal_term),
            before,
            proved,
        )
    }

    /// [`Ctx::along_match_equation`], its errors not yet turned into `None`.
    ///
    /// Each side that may have the scrutinee is tried as written first
    /// (goal-as-written.md stage 3, SW-1562): the side and the scrutinee
    /// read back folded, an occurrence found by computation, so a lemma
    /// stated with the scrutinee in another form than its normal form
    /// (up to eta, as after a `match` refined the goal as written) still
    /// fits. That result is used only where it agrees with the usual test's
    /// on everything the usual test finds ([`crate::matching::transport_target`]);
    /// otherwise, and if its transport doesn't fit, the usual test follows,
    /// unchanged: the scrutinee's normal form, found syntactically in the
    /// side's normal form. `ran_out` is set where the first of these didn't
    /// finish.
    pub(super) fn along_match_equation_now(
        &mut self,
        term: &Term,
        found: &Value,
        expected: &Value,
        ran_out: &mut bool,
    ) -> Result<Option<Term>> {
        let g = self.g();
        let level = self.level();
        let found_term = quote_unfolded(&g, level, found)?;
        let expected_term = quote_unfolded(&g, level, expected)?;
        let scrutinees = self.scrutinees.clone();
        for (base, needle, span, _, equation) in scrutinees.iter().rev() {
            let Some(equation) = *equation else { continue };
            let Ok(needle) = needle.shift(&g, level - base, 0) else {
                continue;
            };
            let Value::Eq(carrier, lhs_value, _) = force(&g, self.types[equation].clone())? else {
                continue;
            };
            let Value::Eq(_, lhs, rhs) = force(&g, self.types[equation].clone())? else {
                continue;
            };
            let (lhs, rhs) = (
                quote_unfolded(&g, level, &lhs)?,
                quote_unfolded(&g, level, &rhs)?,
            );
            let along = Along {
                term,
                carrier: &carrier,
                lhs_value: &lhs_value,
                lhs: &lhs,
                rhs: &rhs,
                equation,
            };
            // `forward`: `found` has the scrutinee, `expected` its value.
            // Both may mention it (a goal that computed to it again), so
            // each way is tried where its side does.
            for forward in [true, false] {
                let (source, source_value, value_side) = match forward {
                    true => (&found_term, found, expected),
                    false => (&expected_term, expected, found),
                };
                // The usual test's generalisation of this side: the variable
                // for the scrutinee one past the context.
                let todays = match abstract_needle(&g, source, level, &needle, 1, &Term::Var(0)) {
                    Ok(todays) => todays,
                    Err(e) if crate::undo::fatal(&e) => return Err(e),
                    Err(_) => continue,
                };
                let todays_found = crate::matching::occurs(&needle, source);
                // As written first. Its errors, but for running out of
                // resources, are a fall-back to the usual test, as is a
                // transport from it that doesn't fit.
                let written = crate::undo::attempt(self, |cx| {
                    crate::matching::transport_target(
                        cx,
                        &lhs_value,
                        &carrier,
                        source_value,
                        &todays,
                        todays_found,
                    )
                })?;
                match written {
                    Some(Ok((generalised, outcome))) => {
                        let built = crate::undo::attempt(self, |cx| {
                            let codomain = cx.quote_folded(source_value)?;
                            cx.transport_along(
                                &along,
                                forward,
                                (&generalised, &codomain),
                                source_value,
                                value_side,
                            )
                        })?
                        .flatten();
                        if built.is_some() {
                            crate::matching::report_transport(outcome, *span);
                            crate::matching::note_kept_as_written(outcome);
                            return Ok(built);
                        }
                        crate::matching::report_transport(
                            crate::matching::AsWritten::Unchecked,
                            *span,
                        );
                    }
                    Some(Err(outcome)) => {
                        *ran_out |= matches!(outcome, crate::matching::AsWritten::Failed);
                        crate::matching::report_transport(outcome, *span);
                    }
                    None => {
                        *ran_out = true;
                        crate::matching::report_transport(crate::matching::AsWritten::Failed, *span)
                    }
                }
                if !todays_found {
                    continue;
                }
                let built = crate::undo::attempt(self, |cx| {
                    cx.transport_along(&along, forward, (&todays, source), source_value, value_side)
                })?
                .flatten();
                if built.is_some() {
                    return Ok(built);
                }
            }
        }
        Ok(None)
    }

    /// `along.term` rewritten along the equation `along.equation: lhs =
    /// rhs`, from `scrutinee_side` to `value_side` (forward: `along.term`
    /// proves `scrutinee_side`) or back. `generalised` is `scrutinee_side`
    /// with the occurrences to rewrite replaced by a variable one past the
    /// context, and `codomain` is `scrutinee_side` itself, both read back
    /// (folded or not, as the caller found them); `value_side` must be
    /// `generalised` with `rhs` there. `None` if it doesn't fit; whatever was
    /// solved is then undone.
    pub(super) fn transport_along(
        &mut self,
        along: &Along,
        forward: bool,
        (generalised, codomain): (&Term, &Term),
        scrutinee_side: &Value,
        value_side: &Value,
    ) -> Result<Option<Term>> {
        let g = self.g();
        let level = self.level();
        crate::undo::transaction(self, |cx| {
            let with = |side: &Term| -> Term {
                Term::app(
                    Term::Lam(
                        "y".into(),
                        Icit::Explicit,
                        Rc::new(generalised.clone()),
                        ProofMark::Unknown,
                    ),
                    side.clone(),
                )
            };
            let trail = cx.metas().meta_trail.borrow().len();
            if !cx.unify(&cx.eval(&with(along.lhs))?, scrutinee_side)?
                || !cx.unify(&cx.eval(&with(along.rhs))?, value_side)?
            {
                return Ok(None);
            }
            // Matching the two sides must not solve an unknown: one
            // in `expected` (a lemma's `_` predicate, say) would be
            // solved from the branch's value, not the scrutinee
            // (`_ x = True` against `True = True` gives `x => True`),
            // where the comparison before this one would have waited
            // for something else to fix it (SW-1600).
            if cx.metas().meta_trail.borrow().len() != trail {
                return Ok(None);
            }
            // The kernel's `J motive base h`, with `h: lhs = rhs`, has
            // type `motive rhs h`, and `base` has type `motive lhs refl`.
            // Backward, the motive is `T y → T lhs`, from the identity.
            // `generalised` has `y` one past the context; under `p` too, it
            // is one further out.
            let at_y = generalised.shift(&g, 1, 0)?;
            let (body, base) = match forward {
                true => (at_y, along.term.clone()),
                false => {
                    let at_lhs = codomain.shift(&g, 3, 0)?;
                    let id = Term::Lam(
                        "x".into(),
                        Icit::Explicit,
                        Rc::new(Term::Var(0)),
                        ProofMark::Unknown,
                    );
                    (
                        Term::Pi(
                            "x".into(),
                            Icit::Explicit,
                            Rc::new(at_y),
                            Rc::new(at_lhs),
                            ProofMark::Unknown,
                        ),
                        id,
                    )
                }
            };
            // `body` was quoted before the matching above, which may
            // have solved unknowns in it; one still unsolved can't be
            // checked, so the mismatch stands rather than the motive
            // going in unchecked.
            let Ok(body) = cx.e.zonk(&body, level + 2) else {
                return Ok(None);
            };
            // Replacing every occurrence can leave a type that no
            // longer checks (a proof about the scrutinee inside it):
            // then this isn't a rewrite, and the mismatch stands.
            let mut kcx = crate::rewrite::kernel_context(cx)?;
            kcx.bind(
                "y".into(),
                along.carrier.clone(),
                cx.mark_of_type(along.carrier),
            );
            let y = kcx.last_var();
            kcx.bind(
                "p".into(),
                Value::Eq(
                    Rc::new(along.carrier.clone()).into(),
                    Rc::new(along.lhs_value.clone()).into(),
                    Rc::new(y).into(),
                ),
                ProofMark::Proof,
            );
            // Glued: only whether it checks is kept.
            crate::kernel::check_type(&mut kcx, &body)?;
            let motive = Term::Lam(
                "y".into(),
                Icit::Explicit,
                Rc::new(Term::Lam(
                    "p".into(),
                    Icit::Explicit,
                    Rc::new(body),
                    ProofMark::Unknown,
                )),
                ProofMark::Unknown,
            );
            let proof = Term::Var(level - 1 - along.equation);
            let j = Term::transport(motive, base, proof, ProofMark::Unknown);
            Ok(Some(match forward {
                true => j,
                false => Term::app(j, along.term.clone()),
            }))
        })
    }

    /// Whether `term`, with `needle` replaced by the variable at `var`,
    /// computes to `refined` (quoted, as `needle` is, at the current level).
    pub(crate) fn refines_to(
        &self,
        needle: &Term,
        var: usize,
        term: &Term,
        refined: &Term,
    ) -> bool {
        let g = self.g();
        let level = self.level();
        let hook = |t: &Term, under: usize| {
            crate::matching::same_shifted(needle, t, under, 0)
                .then(|| Term::Var(level + under - 1 - var))
        };
        let Ok(replaced) =
            crate::lift::replace_with(&g, term, level, &|l| Ok(Term::Var(level - 1 - l)), &hook)
        else {
            return false;
        };
        let Ok(value) = self.eval(&replaced) else {
            return false;
        };
        quote_unfolded(&g, level, &value).is_ok_and(|t| crate::matching::same(&t, refined))
    }
}

/// [`Ctx::refined_again`] gave up after [`REFINE_ROUNDS`] rounds.
pub(super) fn rounds_error(cx: &Ctx, span: Span) -> Diagnostic {
    cx.error(
        "E-MATCH-ROUNDS",
        "this goal keeps uncovering the `match`'s scrutinee",
        format!(
            "after {REFINE_ROUNDS} rewrites along the `match`'s equation, the goal still \
             computes to one with the scrutinee in it"
        ),
    )
    .with_label(span, "the `match` whose scrutinee this is")
    .with_note(
        "each rewrite of the scrutinee to this arm's value let the goal compute further and \
         uncover another copy. Prove a lemma about the definition that keeps uncovering it, or \
         `rewrite` along the equation by hand where it is needed",
    )
}

/// How many times [`Ctx::refined_again`] rewrites a goal along a `match`'s
/// equation before giving up: two rounds were enough in every case
/// match-refinement.md §4 (R3) looked at.
pub(super) const REFINE_ROUNDS: usize = 8;

/// A goal with a scrutinee in it, generalised over it, and the equation to
/// rewrite it along ([`Ctx::rewrite_scrutinee`]).
pub(super) struct ScrutineeRewrite {
    carrier: Value,
    lhs_value: Value,
    lhs: Term,
    rhs: Term,
    equation: usize,
    /// The goal with the scrutinee replaced by a variable one past the
    /// context.
    generalised: Term,
    /// The goal, read back.
    goal_term: Term,
    /// Where the scrutinee is written.
    span: Span,
}

/// What [`Ctx::transport_along`] rewrites, and along which equation.
pub(super) struct Along<'a> {
    /// The proof whose type mismatches.
    term: &'a Term,
    /// The equation `lhs = rhs`, `lhs` the scrutinee and `rhs` the
    /// variable standing for it: its type, and its sides (`lhs` also as a
    /// value), and its level.
    carrier: &'a Value,
    lhs_value: &'a Value,
    lhs: &'a Term,
    rhs: &'a Term,
    equation: usize,
}

/// `term` (in a context of `level` variables) with each occurrence of
/// `needle` replaced by `with`, in a context of `extra` more variables.
pub(crate) fn abstract_needle(
    g: &Ev,
    term: &Term,
    level: usize,
    needle: &Term,
    extra: usize,
    with: &Term,
) -> Result<Term> {
    let hook = |t: &Term, under: usize| {
        crate::matching::same_shifted(needle, t, under, 0)
            .then(|| with.shift(g, under, 0).ok())
            .flatten()
    };
    crate::lift::replace_with(
        g,
        term,
        level,
        &|l| Ok(Term::Var(level + extra - 1 - l)),
        &hook,
    )
}

/// The two sides of the goal's `=` as they were written, if the type being
/// checked is the definition's declared type (or what remains of it after
/// its parameters) and its sides evaluate to `a` and `b`.
pub(super) fn written_sides(cx: &Ctx, a: &Value, b: &Value) -> Option<(String, String)> {
    let (level, goal) = cx.goal.as_ref()?;
    if *level != cx.level() {
        return None;
    }
    let Term::Eq(_, ga, gb) = goal.strip_loc() else {
        return None;
    };
    let same = |t: &Term, v: &Value| -> Option<bool> {
        let value = cx.eval(t).ok()?;
        cx.unify(&value, v).ok()
    };
    if !same(ga, a)? || !same(gb, b)? {
        return None;
    }
    // In a `match` arm the goal's term still names the scrutinee the arm
    // refined (`beats m m` in the `Rock` arm), so its sides are shown
    // from their values, which the arm has substituted into.
    let level = cx.level();
    let refined = (0..level).any(|at| {
        cx.lets.get(at).is_some_and(|l| l.is_none())
            && cx
                .env
                .get(at)
                .is_some_and(|v| !matches!(v, Value::Neutral(..)))
            && (ga.mentions(level - 1 - at) || gb.mentions(level - 1 - at))
    });
    if refined {
        let shown = |t: &Term| Some(cx.show_as_written(&cx.eval(t).ok()?));
        return Some((shown(ga)?, shown(gb)?));
    }
    let show = |t: &Term| pretty::term_for_message_in(&cx.g(), cx.e, &cx.shown_names(false), t);
    Some((show(ga), show(gb)))
}

/// Whether `byComputing` proves `a = b` once the dictionaries whose types are known
/// by now are found: a side computed over one still to be found is stuck on
/// it (`List.all Finite.all p = True` in `Finite.check p byComputing x`), as in
/// [`compare`]. Only reached where `byComputing` would otherwise fail.
#[inline(never)]
pub(crate) fn refl_after_instances(cx: &mut Ctx, a: &Value, b: &Value) -> Result<bool> {
    if cx.e.tables.interfaces.is_empty() || !cx.e.solve_ready_instances()? {
        return Ok(false);
    }
    let a = crate::interfaces::refresh(cx, a)?;
    let b = crate::interfaces::refresh(cx, b)?;
    crate::undo::unify(cx, &a, &b)
}

/// SW-1538: inside a generalised `match`, `a = b` that the `match`'s
/// equation states, where `byComputing` fails because the goal came to mention the
/// scrutinee only after the `match` refined it (after a `rewrite`, say): the
/// equation proves it. Unnamed, the note says to name it.
pub(super) fn match_equation_note(cx: &Ctx, a: &NoteSide, b: &NoteSide) -> Option<String> {
    let g = cx.g();
    let level = cx.level();
    // Compared as normal forms, so that building the note solves nothing.
    let read = |v: &Value| cx.quote_for_note(v);
    let (ta, tb) = (cx.normal_of(a)?, cx.normal_of(b)?);
    let same = crate::matching::same;
    cx.scrutinees
        .iter()
        .rev()
        .find_map(|(base, needle, _, var, equation)| {
            let needle = needle.shift(&g, level - base, 0).ok()?;
            let value = read(cx.env.get(*var)?)?;
            // The sides are the scrutinee and this branch's value of it.
            let forward = same(ta, &needle) && same(tb, &value);
            let backward = same(tb, &needle) && same(ta, &value);
            if !forward && !backward {
                return None;
            }
            let Some(eq) = equation else {
                let value = cx.refined_value(*var)?;
                return Some(format!(
                    "this branch of the `match` knows the scrutinee is `{value}`; name the \
                 `match`'s equation, `match h: … with`, and pass `h`, which says so"
                ));
            };
            let name = &cx.names[*eq];
            if **name == *crate::matching::TESTED {
                let (shown, to) = match forward {
                    true => ("proves it", "h"),
                    false => ("proves it the other way round", "Eq.flipped h"),
                };
                return Some(format!(
                    "the `match`'s equation {shown}: name it, `match h: … with`, and pass `{to}`"
                ));
            }
            Some(match forward {
                true => format!("the `match`'s equation `{name}` proves it: pass `{name}`"),
                false => format!(
                    "the `match`'s equation `{name}` proves it the other way round: pass \
                 `Eq.flipped {name}`"
                ),
            })
        })
}

/// Inside a named `match`, a side of a failed `byComputing` that still
/// holds the scrutinee the `match` replaced (a copy that appeared once the
/// replacement let a definition compute): the `match`'s equation says what it
/// is in this branch, and `rewrite` along it removes the copy (SW-3755).
/// [`match_equation_note`] covers sides that are the scrutinee and its
/// value, and [`match_not_inside_note`] a scrutinee that isn't visible.
pub(super) fn match_equation_in_side_note(cx: &Ctx, sides: &[NoteSide; 2]) -> Option<String> {
    let g = cx.g();
    let level = cx.level();
    // Calls written as calls too: the copy is `spare n`, which computing
    // unfolds.
    let normals: Vec<&Term> = (sides.iter())
        .flat_map(|s| [cx.normal_of(s), cx.shown_of(s)])
        .flatten()
        .collect();
    cx.scrutinees
        .iter()
        .rev()
        .find_map(|(base, needle, _, _, equation)| {
            let eq = (*equation)?;
            let needle = needle.shift(&g, level - base, 0).ok()?;
            if matches!(needle.strip_loc(), Term::Var(_)) {
                return None;
            }
            // Or the scrutinee as its equation has it, `numbered xs`, which
            // the goal shows where the part it computes to isn't the whole of
            // what the `match` is on (`(numbered xs).snd`).
            let held = |needle: &Term| normals.iter().any(|t| crate::matching::occurs(needle, t));
            let (needle, when) = match held(&needle) {
                true => (needle, "after computing "),
                false => {
                    let Value::Eq(_, whole, _) = force(&g, cx.types[eq].clone()).ok()? else {
                        return None;
                    };
                    let whole = (cx.quote_shown_for_note(&whole)).filter(|whole| {
                        !matches!(whole.strip_loc(), Term::Var(_)) && held(whole)
                    })?;
                    (whole, "")
                }
            };
            let (name, ty) = (&cx.names[eq], cx.show(&cx.types[eq]));
            let shown = pretty::term_for_message_in(&g, cx.e, &cx.shown_names(false), &needle);
            // The compiler's own name for the equation of an unnamed `match`.
            let (equation, uses) = match **name == *crate::matching::TESTED {
                true => (
                    format!("its equation says what it is in this branch (`{ty}`)"),
                    "so name the equation, `match h: … with`, and use it, `rewrite h then …`"
                        .to_string(),
                ),
                false => (
                    format!("its equation `{name}: {ty}` says what it is in this branch"),
                    format!("and `rewrite {name} then …` uses it"),
                ),
            };
            Some(format!(
                "a side still holds the `match`'s scrutinee {when}(as `{shown}`), \
                 which the `match` didn't replace: {equation}, {uses}"
            ))
        })
}

/// Whether `note` is [`stuck_side_note`]'s.
pub(crate) fn is_stuck_side_note(note: &str) -> bool {
    [
        "the left side is stuck on `",
        "the right side is stuck on `",
    ]
    .iter()
    .any(|p| note.starts_with(p))
}

/// The note for sides of an `E-REFL` where a call is stuck on a variable
/// the other side isn't stuck on (`choose b p` against `p`): they differ at
/// the outermost layer, where the first-difference note doesn't look.
pub(super) fn stuck_side_note(cx: &Ctx, a: &Value, b: &Value) -> Option<String> {
    let g = cx.g();
    // A call stuck on a proof whose index isn't the constructor's: its
    // variable (a record that eta took apart) isn't what it waits for.
    let proof_index = |v: &Value| {
        let (proof, found, built) = stitchwort_core::value::stuck_on_proof_index(&g, v)?;
        let show = |v: &Value| {
            let term = cx.quote_for_note(v)?;
            Some(pretty::term_for_message_in(
                &g,
                cx.e,
                &cx.shown_names(false),
                &term,
            ))
        };
        Some((show(&proof)?, show(&found)?, show(&built)?))
    };
    let note = |side: &str, (proof, found, built): (String, String, String)| {
        format!(
            "the {side} side is stuck on the proof `{proof}`: its `match` takes its branch \
             only where the proof's index is `{built}`, and here it is `{found}`"
        )
    };
    match (proof_index(a), proof_index(b)) {
        (Some(x), None) if stitchwort_core::value::stuck_on_variable(&g, b).is_none() => {
            return Some(note("left", x));
        }
        (None, Some(y)) if stitchwort_core::value::stuck_on_variable(&g, a).is_none() => {
            return Some(note("right", y));
        }
        _ => {}
    }
    let (sa, sb) = (
        stitchwort_core::value::stuck_on_variable(&g, a),
        stitchwort_core::value::stuck_on_variable(&g, b),
    );
    if sa == sb {
        return None;
    }
    let names = cx.shown_names(false);
    // What a side waits for, and whether that is a field read: for a type
    // with eta, a `match` on the variable changes nothing, as the call waits
    // for the field.
    let waits_on = |side: &Value, level: Option<usize>| -> Option<(String, bool, Option<usize>)> {
        if let Some(field) = stitchwort_core::value::stuck_on_field(&g, side) {
            let term = cx.quote_for_note(&field)?;
            return Some((
                pretty::term_for_message_in(&g, cx.e, &names, &term),
                true,
                None,
            ));
        }
        Some((names.get(level?)?.to_string(), false, level))
    };
    let hint = |(v, field, level): &(String, bool, Option<usize>)| {
        if let Some(note) = level.and_then(|l| already_split_note(cx, l, v)) {
            format!("it can't compute further until `{v}` is known; {note}")
        } else if *field {
            format!(
                "it can't compute further until the field `{v}` is known; its type has eta, so \
                 a `match` on the value it is read from changes nothing"
            )
        } else {
            format!(
                "it can't compute further until `{v}` is known; a `match` on `{v}` (or `cases {v}`) splits it"
            )
        }
    };
    match (waits_on(a, sa), waits_on(b, sb)) {
        (Some((x, false, _)), Some((y, false, _))) => Some(format!(
            "the left side is stuck on `{x}` and the right side on `{y}`: neither can compute \
             further until its variable is known; a `match` (or `cases`) on one splits it"
        )),
        (Some(x), Some(y)) => Some(format!(
            "the left side is stuck on `{}` and the right side on `{}`: neither can compute \
             further until that is known",
            x.0, y.0
        )),
        (Some(x), None) if sb.is_none() => {
            Some(format!("the left side is stuck on `{}`: {}", x.0, hint(&x)))
        }
        (None, Some(y)) if sa.is_none() => Some(format!(
            "the right side is stuck on `{}`: {}",
            y.0,
            hint(&y)
        )),
        _ => None,
    }
}

/// What to say instead of "a `match` on `v` splits it" when an enclosing
/// `match` has already split a call on the variable `v` (at `var_level`):
/// splitting `v` again isn't what unsticks the side. Its equation, if
/// the `match` is named, is what to use.
pub(super) fn already_split_note(cx: &Ctx, var_level: usize, v: &str) -> Option<String> {
    let g = cx.g();
    let level = cx.level();
    cx.scrutinees
        .iter()
        .rev()
        .find_map(|(base, needle, _, _, equation)| {
            let needle = needle.shift(&g, level - base, 0).ok()?;
            let (head, args) = needle.strip_loc().spine();
            let Term::Var(i) = head.strip_loc() else {
                return None;
            };
            if args.is_empty() || level.checked_sub(1 + i) != Some(var_level) {
                return None;
            }
            let shown = pretty::term_for_message_in(&g, cx.e, &cx.shown_names(false), &needle);
            Some(match equation {
                Some(eq) => {
                    let name = &cx.names[*eq];
                    format!(
                        "the enclosing `match` split `{shown}`, not `{v}`; its equation `{name}` \
                     says what `{shown}` is in this arm, and only that: use it where `{shown}` \
                     appears"
                    )
                }
                None => format!("the enclosing `match` already split `{shown}`, not `{v}`"),
            })
        })
}

/// SW-3678: a side is stuck on a variable inside a generalised `match` on an
/// expression. The `match` replaces the expression only where the goal shows
/// it, as written or computed; a copy that exists only inside a stuck
/// definition's own `match` (on a part its patterns bind) is out of reach.
pub(super) fn match_not_inside_note(cx: &Ctx, sides: &[NoteSide; 2]) -> Option<String> {
    let g = cx.g();
    let level = cx.level();
    let (base, needle, ..) = cx
        .scrutinees
        .iter()
        .rev()
        .find(|(_, needle, ..)| !matches!(needle.strip_loc(), Term::Var(_)))?;
    let needle = needle.shift(&g, level - base, 0).ok()?;
    // A copy still visible in a computed side was meant to be replaced: the cause
    // is something else.
    if sides
        .iter()
        .filter_map(|s| cx.normal_of(s))
        .any(|t| crate::matching::occurs(&needle, t))
    {
        return None;
    }
    let shown = pretty::term_for_message_in(&g, cx.e, &cx.shown_names(false), &needle);
    Some(format!(
        "the `match` on `{shown}` replaces it only where the goal shows it, as written or \
         computed, not inside a call that is stuck: a record pattern that destructures the \
         value, or a helper lemma taking the matched part as a variable, reaches the inner \
         `match`"
    ))
}
