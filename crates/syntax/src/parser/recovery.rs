//! Finishing a parse, snapshots, error reporting and recovery after a syntax
//! error, and bracket-closing.

use super::*;

impl<'t> Parser<'t> {
    pub(super) fn finish(&self) -> Result<()> {
        if self.pos < self.tokens.len() {
            let error = self.unexpected(self.end_phrase());
            // Haskell's `deriving` and Lean's `deriving instance` have no
            // Stitchwort spelling: the instances are made with the type.
            if self.text_at(self.pos as u32) == "deriving" {
                return Err(error
                    .with_note(
                        "there's no `deriving`: a declared type gets `==`, `<` and `${…}` derived \
                         when its fields have them (and `Finite` when they're all finite), \
                         so delete this line",
                    )
                    .into());
            }
            Err(error.into())
        } else {
            Ok(())
        }
    }

    /// What [`Self::recover_to`] goes back to, taken before a recovery point
    /// tries the construct it may recover from.
    pub(super) fn snapshot(&self) -> Snapshot {
        Snapshot { modes: self.modes }
    }

    /// Undoes what a construct that failed left behind, before the parser
    /// carries on past it: the modes it set and didn't put back. The
    /// position stays where the error left it, for the recovery point to
    /// move on from.
    pub(super) fn recover_to(&mut self, snapshot: Snapshot) {
        self.modes = snapshot.modes;
    }

    /// Records a syntax error the parser carries on from.
    pub(super) fn report(&mut self, point: RecoveryPoint, error: Diagnostic) {
        let at = error.primary_span().unwrap_or(Span::NOWHERE);
        self.recovered.push(Recovery { point, at });
        self.errors.push(error);
    }

    /// R1 (docs/proposals/syntax-error-recovery.md §2.2): `expected` was
    /// wanted where the line or the declaration ended. Reported, and
    /// nothing is read: the construct being parsed lacks that part, which
    /// the lowering reads as a missing expression.
    #[cold]
    #[inline(never)]
    pub(super) fn ran_out(&mut self, expected: &str) -> Result<()> {
        let error = match self.pos.checked_sub(1).map(|last| self.tokens[last].span) {
            Some(last) => self.ran_out_after(Span::point(self.file, last.end), expected),
            None => self.unexpected(expected),
        };
        self.report(RecoveryPoint::RanOut, error);
        self.ran_out_at = Some(self.pos);
        Ok(())
    }

    /// Ends the bracketed construct of kind `kind` that started at token
    /// `start`, whose closer `tok` is next. A closer that isn't there
    /// because the contents ran out at an R1 gap (nothing read since) is no
    /// second error: the gap is the one error, and the unclosed bracket is
    /// an `Error` node, not a `kind` node, so that a declaration holding it
    /// is failed and nothing is checked against a bracket that was never
    /// closed (SW-3289).
    pub(super) fn close_bracket(
        &mut self,
        start: u32,
        tok: Tok,
        what: &str,
        kind: NodeKind,
    ) -> Result<()> {
        if self.peek() != Some(&tok) && self.bracket_ran_out() {
            self.node(start, NodeKind::Error);
            return Ok(());
        }
        self.expect(tok, what)?;
        self.node(start, kind);
        Ok(())
    }

    /// Whether the bracket being parsed was left open by an R1 gap at the
    /// current position, with nothing read since: the one error is the gap,
    /// so the bracket needs no second error for a closer that isn't there.
    pub(super) fn bracket_ran_out(&self) -> bool {
        self.modes.recover && self.ran_out_at == Some(self.pos)
    }

    /// The error of R1 at `at`, the end of the last token read, which is
    /// where the text ran out (usually where the cursor is). A line at the
    /// block's column that ended it gets a second label, and a note says
    /// why; another stop (a `calc` step, a guard's `=>`) is the error as
    /// without recovery, at the token that stopped it.
    pub(super) fn ran_out_after(&self, at: Span, expected: &str) -> Diagnostic {
        let Some(token) = self.tokens.get(self.pos) else {
            return self.with_unclosed_bracket(error(
                at,
                format!("expected {expected}, but reached {}", self.end_phrase()),
            ));
        };
        let ends_line = self
            .modes
            .limit
            .is_some_and(|l| token.line_start && token.column <= l);
        if !ends_line {
            return self.unexpected(expected);
        }
        let diagnostic = error(at, format!("expected {expected}, but the line ends here"))
            .with_label(token.span, "this line starts a new statement")
            .with_note(format!(
                "the line starting with {} (in column {}) is at or left of the enclosing \
                 block's column ({}), so it starts a new statement",
                self.spelled(token),
                token.column + 1,
                self.modes.limit.map_or(0, |l| l + 1)
            ));
        let diagnostic = self.with_unclosed_bracket(diagnostic);
        if self.is_infix_only(&token.tok) {
            diagnostic.with_note(
                "to continue the expression on the line above, indent this line further than \
                 the block's column",
            )
        } else {
            diagnostic
        }
    }

    /// R6: parses a top-level definition's body (from its `:=` or first
    /// `|`) with `body`, recovering from any syntax error in it or after it
    /// that nothing inside caught. The error is reported, and the rest of
    /// the declaration is an `Error` node from where the body's expression
    /// or its arms start, so what finished before the error nests in it:
    /// inside the `Body` node after `:=`, or in place of the arms. The
    /// definition is then a definition whose body is missing, never a
    /// primitive (one with no body at all). `body` doesn't mark the `Body`
    /// after `:=`, which ends where the error's node does.
    pub(super) fn recovering_body(
        &mut self,
        body: impl FnOnce(&mut Self) -> Result<bool>,
    ) -> Result<bool> {
        let snapshot = self.snapshot();
        let at = self.pos;
        let colon = self.tokens[at].tok == Tok::ColonEq;
        self.modes.recover = true;
        let parsed = body(self).and_then(|read| self.finish().map(|()| read));
        self.modes.recover = snapshot.modes.recover;
        let read = match parsed {
            Ok(read) => read,
            Err(error) if error.is_resource() => return Err(error),
            Err(error) => {
                self.recover_to(snapshot);
                // One error a place: an `R1` gap may have left what came
                // after it nothing to stand on.
                if self.errors.last().and_then(Diagnostic::primary_span) != error.primary_span() {
                    self.report(RecoveryPoint::Body, *error);
                }
                let from = at + usize::from(colon);
                self.pos = self.tokens.len();
                if from < self.pos {
                    self.node(from as u32, NodeKind::Error);
                }
                true
            }
        };
        if colon {
            self.node(at as u32, NodeKind::Body);
        }
        Ok(read)
    }

    /// `result`, the outcome of parsing a whole declaration or expression,
    /// unless an error was recovered from on the way: then the first such
    /// error, which comes before anything `result` holds, since the parser
    /// only moves forward. Taken out of [`Self::errors`]; any others stay.
    /// The entry points that return one error go through this, so they stop
    /// at the first syntax error whether or not the parser recovered from it.
    pub(super) fn strict<T>(&mut self, result: Result<T>) -> Result<T> {
        if self.errors.is_empty() {
            result
        } else {
            Err(Box::new(self.errors.remove(0)))
        }
    }
}
