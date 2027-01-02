//! `reify`, `induct` and `match`, clause lambdas, and the alternative
//! patterns used by their arms.

use super::*;

impl<'t> Parser<'t> {
    /// Whether `reify` starts here as the keyword it is after `match`
    /// (D1148): followed by the computation, not by `with` or `,` (where it
    /// is an ordinary name).
    pub(super) fn reify_ahead(&self) -> bool {
        matches!(self.peek(), Some(Tok::Lower(name)) if name == "reify")
            && !matches!(
                self.peek_at(1),
                Some(Tok::KwWith | Tok::Comma | Tok::Colon) | None
            )
    }

    /// `match reify t with | return x => … | op arg, k => …`, after `match`
    /// and `reify` (docs/proposals/proof-reification.md §3 (iii)).
    pub(super) fn reify_expr(&mut self, start: u32) -> Result<()> {
        self.expr_inline()?;
        if self.peek() == Some(&Tok::Comma) {
            return Err(error(
                self.here(),
                "`match reify` takes one computation, with nothing else to match",
            )
            .into());
        }
        self.expect(Tok::KwWith, "`with`")?;
        self.handler_clauses()?;
        self.node(start, NodeKind::Reify);
        Ok(())
    }

    /// Whether `induct` starts here as the keyword it is after `match`: followed
    /// by the call, not by `with`, `,` or `:` (where it is an ordinary name).
    pub(super) fn induct_ahead(&self) -> bool {
        matches!(self.peek(), Some(Tok::Lower(name)) if name == "induct")
            && !matches!(
                self.peek_at(1),
                Some(Tok::KwWith | Tok::Comma | Tok::Colon) | None
            )
    }

    /// `match induct (f args) with | eqK x y ih => … | …`, or `with ?` to list
    /// the cases, after `match` and `induct` (docs/proposals/function-equations.md §5.3).
    pub(super) fn induct_expr(&mut self, start: u32) -> Result<()> {
        self.expr_inline()?;
        if self.peek() == Some(&Tok::Comma) {
            return Err(error(
                self.here(),
                "`match induct` takes one call, with nothing else to match",
            )
            .into());
        }
        self.expect(Tok::KwWith, "`with`")?;
        // `?`: the cases are listed, none written yet.
        if self.peek() == Some(&Tok::Question) {
            self.bump();
            self.node(start, NodeKind::Induct);
            return Ok(());
        }
        let mut alts = 0;
        // Alternatives on their own lines line up, as a match's do.
        let mut column = None;
        while self.peek() == Some(&Tok::Pipe) {
            let token = &self.tokens[self.pos];
            if token.line_start {
                match column {
                    None => column = Some(token.column),
                    Some(c) if c != token.column => break,
                    Some(_) => {}
                }
            }
            let arm = self.mark();
            // `| eq1 x | eq3 y => body`: cases that share a proof.
            loop {
                self.bump();
                self.lower("the name of a case of `f.induct`")?;
                loop {
                    match self.peek() {
                        Some(Tok::Lower(_)) => {
                            self.lower("a name")?;
                        }
                        Some(Tok::Underscore) => {
                            self.bump();
                        }
                        _ => break,
                    }
                }
                if self.peek() != Some(&Tok::Pipe) {
                    break;
                }
            }
            self.expect_fat_arrow("`=>`")?;
            let depth = self.depth_before[arm as usize];
            let around = self.arm_around.replace((Arms::Cases, depth));
            let body = self.expr();
            self.arm_around = around;
            body?;
            self.node(arm, NodeKind::InductArm);
            alts += 1;
        }
        if alts == 0 {
            return Err(self
                .unexpected("`|` and an alternative named after a case")
                .into());
        }
        self.node(start, NodeKind::Induct);
        Ok(())
    }

    /// `match e, h : e2 with | p, q => body | …`
    pub(super) fn match_expr(&mut self, start: u32) -> Result<()> {
        if self.induct_ahead() {
            self.bump();
            return self.induct_expr(start);
        }
        if self.reify_ahead() {
            self.bump();
            return self.reify_expr(start);
        }
        if self.peek() == Some(&Tok::Pipe) {
            return self.clause_lambda(start, MatchKind::Clause);
        }
        if self.some_bar_ahead() {
            self.bump();
            return self.clause_lambda(start, MatchKind::ClauseSome);
        }
        let mut scrutinees = 0;
        loop {
            let scrutinee = self.mark();
            let named =
                matches!(self.peek(), Some(Tok::Lower(_))) && self.peek_at(1) == Some(&Tok::Colon);
            if named {
                self.lower("a name")?;
                self.bump();
            }
            if named && self.reify_ahead() {
                return Err(
                    Diagnostic::error("E-PARSE", "`match reify` can't name an equation")
                        .with_label(
                            self.tokens[start as usize].span.to(self.here()),
                            "`h:` names an equation here",
                        )
                        .with_note(
                            "both sides would be computations, whose type has no spelling; in each \
                     clause the goal already says what the computation did",
                        )
                        .into(),
                );
            }
            self.expr_inline()?;
            self.node(scrutinee, NodeKind::Scrutinee);
            scrutinees += 1;
            if !self.eat(&Tok::Comma) {
                break;
            }
        }
        self.expect(Tok::KwWith, "`with`")?;
        let mut alts = 0;
        // Alternatives on their own lines line up, as a handler's clauses do.
        let mut column = None;
        while self.peek() == Some(&Tok::Pipe) {
            let token = &self.tokens[self.pos];
            if token.line_start {
                match column {
                    None => column = Some(token.column),
                    Some(c) if c != token.column => break,
                    Some(_) => {}
                }
            }
            let arm = self.mark();
            let bar = self.bump().span;
            let patterns = self.mark();
            let depth = self.depth_before[arm as usize];
            let around = (self.arm_around)
                .filter(|(_, at)| alts > 0 && *at == depth)
                .map(|(arms, _)| arms);
            if let Some(arms @ (Arms::Operations | Arms::Cases)) = around
                && let Some(d) = self.clause_of_the_arms_around(arms)
            {
                return Err(d.into());
            }
            let mut n = 1;
            self.alt_pattern()?;
            while self.eat(&Tok::Comma) {
                self.alt_pattern()?;
                n += 1;
            }
            if n != scrutinees {
                let m = scrutinees;
                let mut e = error(
                    bar.to(self.prev_span()),
                    format!(
                        "this alternative has {n} pattern{}, but the `match` has {m} scrutinee{}",
                        if n == 1 { "" } else { "s" },
                        if m == 1 { "" } else { "s" },
                    ),
                );
                // `| Rock, () | Paper, ()` on one line: the second `|` is
                // read as an or-pattern's.
                if self.or_with_absurd(patterns) {
                    e = e.with_note(
                        "an absurd alternative ends at its `()`: start the next `|` on a new line",
                    );
                } else if around == Some(Arms::Patterns(n)) || n == 1 && around == Some(Arms::Cases)
                {
                    e = e.with_note(super::NESTED_MATCH_NOTE);
                } else if let Some(note) = self.or_rows((patterns, self.mark()), m) {
                    e = e.with_note(note);
                }
                return Err(e.into());
            }
            let absurd = self.absurd_since(patterns);
            self.guard()?;
            let around = (self.arm_around).replace((Arms::Patterns(scrutinees), depth));
            let body = self.arm_body(absurd, "`=>`");
            self.arm_around = around;
            body?;
            self.node(arm, NodeKind::Arm);
            alts += 1;
        }
        if alts == 0 {
            return Err(self.unexpected("`|` and an alternative").into());
        }
        self.node(start, NodeKind::Match);
        Ok(())
    }

    /// The error for an arm of a `match` in one of `arms`, next after its `|`,
    /// that can only be the next of those: in a clause of a `handle` or a
    /// `match reify`, `return x => …`, or `op p, k => …` with an operation's
    /// name; in a case of a `match induct`, `eq2 x rest => …`. No pattern starts
    /// with either.
    #[cold]
    #[inline(never)]
    fn clause_of_the_arms_around(&self, arms: Arms) -> Option<Diagnostic> {
        let token = self.tokens.get(self.pos)?;
        let clause = match &token.tok {
            Tok::KwReturn if arms == Arms::Operations => "`return`".to_string(),
            // A variable, which is all that else starts so, stands alone.
            Tok::Lower(name)
                if name.contains('.')
                    || !matches!(
                        self.peek_at(1),
                        Some(
                            Tok::Comma
                                | Tok::Arrow
                                | Tok::FatArrow
                                | Tok::Pipe
                                | Tok::KwIf
                                | Tok::PlusPlus
                        ) | None
                    ) =>
            {
                match arms {
                    Arms::Cases => format!("the case `{name}`"),
                    _ => format!("the operation `{name}`"),
                }
            }
            _ => return None,
        };
        let d = error(
            token.span,
            format!("this arm, for {clause}, belongs to the inner `match`, which can't have it"),
        );
        Some(d.with_note(super::NESTED_MATCH_NOTE))
    }

    /// The note for an arm whose patterns, the tokens `from..to`, are read as an
    /// or-pattern in the middle of a row, and were meant as whole rows of
    /// `columns` patterns with a `|` between them (`[], _ | _, []`).
    #[cold]
    #[inline(never)]
    fn or_rows(&self, (from, to): (u32, u32), columns: usize) -> Option<String> {
        let outside = self.depth_before[from as usize];
        let mut rows = Vec::new();
        let (mut start, mut count) = (from, 1);
        for at in from..=to {
            let token = self.tokens.get(at as usize).filter(|_| at < to);
            if token.is_some() && self.depth_before[at as usize] != outside {
                continue;
            }
            match token.map(|t| &t.tok) {
                Some(Tok::Comma) => count += 1,
                None | Some(Tok::Pipe) => {
                    if count != columns {
                        return None;
                    }
                    let span = self.tokens_span((start, at));
                    let text = (self.source).get(span.start as usize..span.end as usize)?;
                    rows.push(text.split_whitespace().collect::<Vec<_>>().join(" "));
                    (start, count) = (at + 1, 1);
                }
                Some(_) => {}
            }
        }
        (rows.len() > 1).then(|| super::rows_note(&rows))
    }

    /// Whether one of the patterns read since token `from` is an
    /// or-pattern with an absurd pattern among its alternatives: a pattern
    /// of its own, one no other mark since `from` holds.
    #[cold]
    #[inline(never)]
    pub(super) fn or_with_absurd(&self, from: u32) -> bool {
        let marks: Vec<&Mark> = self.marks.iter().filter(|m| m.start >= from).collect();
        marks.iter().any(|or| {
            or.kind == NodeKind::PatternOr
                && !marks.iter().any(|outer| {
                    outer.start <= or.start
                        && or.end <= outer.end
                        && (outer.start, outer.end) != (or.start, or.end)
                })
                && self.absurd_in(or.start, or.end)
        })
    }

    /// Whether `some |` is next, after `match`: the keyword of the partial
    /// clause lambda. `some` is a name anywhere else, so `match some with`
    /// still matches on a variable called `some`.
    pub(super) fn some_bar_ahead(&self) -> bool {
        matches!(self.peek(), Some(Tok::Lower(word)) if word == "some")
            && self.peek_at(1) == Some(&Tok::Pipe)
    }

    /// Whether `matches |` is next: the Boolean clause lambda. Not a record
    /// update `{matches | field = e}`, whose `|` is followed by a field.
    pub(super) fn matches_bar_ahead(&self) -> bool {
        matches!(self.peek(), Some(Tok::Lower(word)) if word == "matches")
            && self.peek_at(1) == Some(&Tok::Pipe)
            && !(matches!(self.peek_at(2), Some(Tok::Lower(_)))
                && self.peek_at(3) == Some(&Tok::Equals))
    }

    /// `match | p, q => e | …`, after `match` (or `match some`, or the
    /// `matches` word): a lambda over a `match` on its parameters, which the
    /// alternatives' patterns are for (docs/proposals/partial-lambdas.md).
    /// For `ClauseSome` each result is wrapped in `Some` and for
    /// `ClauseMatches` an alternative may leave its result out, which is
    /// `True`.
    #[inline(never)]
    pub(super) fn clause_lambda(&mut self, start: u32, kind: MatchKind) -> Result<()> {
        // The first alternative's pattern count, and the tokens where its
        // patterns start, its first pattern ends and they all end.
        let mut first: Option<(usize, u32, u32, u32)> = None;
        let mut column = None;
        while self.peek() == Some(&Tok::Pipe) {
            let token = &self.tokens[self.pos];
            if token.line_start {
                match column {
                    None => column = Some(token.column),
                    Some(c) if c != token.column => break,
                    Some(_) => {}
                }
            }
            let arm = self.mark();
            let bar = self.bump().span;
            let patterns = self.mark();
            let mut n = 1;
            self.alt_pattern()?;
            let first_end = self.mark();
            while self.eat(&Tok::Comma) {
                self.alt_pattern()?;
                n += 1;
            }
            match first {
                Some((m, start, one, all)) if m != n => {
                    let rows = (self.or_rows((patterns, self.mark()), m))
                        .or_else(|| self.or_rows((start, all), n));
                    let e = error(
                        bar.to(self.prev_span()),
                        format!(
                            "this alternative has {n} pattern{}, but the first has {m}",
                            if n == 1 { "" } else { "s" },
                        ),
                    )
                    .with_label(
                        self.lowered_pattern_span((start, one)),
                        format!("the first alternative has {m}"),
                    )
                    .with_note(
                        "every alternative of a clause lambda has one pattern for each parameter",
                    );
                    return Err(match rows {
                        Some(note) => e.with_note(note),
                        None => e,
                    }
                    .into());
                }
                Some(_) => {}
                None => first = Some((n, patterns, first_end, self.mark())),
            }
            let absurd = self.absurd_since(patterns);
            self.guard()?;
            if kind == MatchKind::ClauseMatches && self.peek() != Some(&Tok::FatArrow) {
            } else if kind == MatchKind::Clause {
                self.arm_body(absurd, "`=>`")?;
            } else {
                self.expect_fat_arrow("`=>`")?;
                self.expr()?;
            }
            self.node(arm, NodeKind::Arm);
        }
        if first.is_none() {
            return Err(self.unexpected("`|` and an alternative").into());
        }
        self.node(start, NodeKind::ClauseLambda);
        Ok(())
    }

    /// A pattern of a `match` alternative: what may stand inside brackets in
    /// an equation, so a constructor's arguments need no parentheses
    /// (`Cons x Nil`); or several, `p | q`.
    pub(super) fn alt_pattern(&mut self) -> Result<()> {
        let start = self.mark();
        self.alt_pattern_one()?;
        self.alternatives(start, Self::alt_pattern_one)
    }

    /// One pattern of a `match` alternative.
    ///
    /// Depth: one frame for each `++` in the alternative, so at most as many
    /// as its tokens.
    pub(super) fn alt_pattern_one(&mut self) -> Result<()> {
        if self.ctor_ahead() {
            let start = self.mark();
            self.ctor_name()?;
            self.ctor_args(start, |t| {
                matches!(
                    t,
                    Some(
                        Tok::Comma
                            | Tok::Arrow
                            | Tok::FatArrow
                            | Tok::Pipe
                            | Tok::KwIf
                            | Tok::PlusPlus
                            // After the last pattern of a `matches | A` in brackets.
                            | Tok::RParen
                            | Tok::RBracket
                            | Tok::RBrace
                    ) | None
                )
            })?;
            return self.pattern_append(start, Self::alt_pattern_one);
        }
        self.tuple_component_expected("a pattern of a `match` arm")
    }

    /// After a pattern from token `start`, `++ q`: a text pattern's fixed
    /// start and the pattern for the rest (docs/proposals/text-patterns.md
    /// §4.2), with `q` parsed by `next`, so that `"a" ++ "b" ++ rest` nests
    /// to the right as the expression does. Only a text literal can be the
    /// start: a suffix or a middle part would need a search.
    pub(super) fn pattern_append(
        &mut self,
        start: u32,
        next: fn(&mut Self) -> Result<()>,
    ) -> Result<()> {
        if self.peek() != Some(&Tok::PlusPlus) {
            return Ok(());
        }
        let literal = self.pos == start as usize + 1
            && matches!(self.tokens[start as usize].tok, Tok::Str(_));
        if !literal {
            let left = self.tokens[start as usize]
                .span
                .to(self.tokens[self.pos - 1].span);
            let d = Diagnostic::error(
                "E-TEXT-PATTERN",
                "a text pattern can only take a fixed start",
            )
            .with_label(
                left,
                "only a text literal can stand before `++` in a pattern",
            );
            // `Some "a" ++ rest` groups as `(Some "a") ++ rest`, as the
            // expression does.
            if matches!(self.tokens[self.pos - 1].tok, Tok::Str(_))
                && matches!(
                    self.tokens[start as usize].tok,
                    Tok::Upper(_) | Tok::Lower(_)
                )
            {
                let ctor = self.text_at(start);
                return Err(d
                    .with_note(format!(
                        "a constructor's arguments end before `++`, as in an expression; to match \
                         an argument of `{ctor}` that starts with a text, write it in brackets: \
                         `{ctor} (\"…\" ++ rest)`"
                    ))
                    .into());
            }
            return Err(d
                .with_note(
                    "a pattern can match a text that starts a certain way, `\"--\" ++ rest`; to \
                     match one that ends a certain way or has a part in the middle, bind it to a \
                     variable and test it in a guard: `| t if t.endsWith \".sw\" => …`, or \
                     take it apart with `Text.stripSuffix` or `Text.splitOn`",
                )
                .into());
        }
        self.bump();
        next(self)?;
        self.node(start, NodeKind::PatternAppend);
        Ok(())
    }

    /// Whether a `|` between alternatives of an or-pattern is next: one on
    /// the same line, since a `|` that starts a line starts the next arm.
    pub(super) fn or_bar_ahead(&self) -> bool {
        self.peek() == Some(&Tok::Pipe) && !self.tokens[self.pos].line_start
    }

    /// After a pattern from token `start`, `| q | …`, each further
    /// alternative parsed by `next`; nothing more if no `|` follows. (That
    /// no alternative binds a variable is the lowering's check.)
    pub(super) fn alternatives(
        &mut self,
        start: u32,
        next: fn(&mut Self) -> Result<()>,
    ) -> Result<()> {
        if !self.or_bar_ahead() {
            return Ok(());
        }
        while self.or_bar_ahead() {
            self.bump();
            next(self)?;
        }
        self.node(start, NodeKind::PatternOr);
        Ok(())
    }
}
