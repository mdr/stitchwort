//! Lambdas and their bounded or annotated parameters.

use super::*;

impl<'t> Parser<'t> {
    /// `x (a, b) => body`, once `lambda_ahead` has said this is one, from
    /// token `start`, as a `kind`: a `Lambda`, or an `Exists` whose
    /// keyword `start` is. Out of line, so that `expr_inline`, which every
    /// nested expression recurses through, keeps a small stack frame.
    #[inline(never)]
    pub(super) fn lambda(&mut self, start: u32, kind: NodeKind) -> Result<()> {
        let mut params = 0;
        loop {
            let first = self.mark();
            // A parameter that is a name is its token, and a pattern is its
            // own node; the others are `LambdaParam`s.
            match self.peek() {
                Some(Tok::Lower(_)) => {
                    self.lower("a name")?;
                }
                Some(Tok::Underscore) => {
                    self.bump();
                }
                // `∃ (x ∈ c)`, `∃ ((x: T) ∈ c)`: a bounded binder.
                Some(Tok::LParen) if kind == NodeKind::Exists && self.bounded_param_ahead() => {
                    self.bounded_param()?;
                }
                // `(x: A)`, `(x y: A)`: parameters with a written type, as in
                // a definition's header.
                Some(Tok::LParen) if self.annotated_param_ahead() => {
                    if let Some(default) = self.header_param_parts()?.default {
                        return Err(lambda_default(self.lowered_span(default)).into());
                    }
                    self.node(first, NodeKind::LambdaParam);
                }
                // `[a: Type]`, `[auto h: P]`, `[auto P]`: implicit and auto
                // parameters, as in a header (§4.3, D91).
                Some(Tok::LBracket)
                    if self.implicit_group_at(self.pos) || self.nameless_auto_at(self.pos) =>
                {
                    self.header_param_parts()?;
                    self.node(first, NodeKind::LambdaParam);
                }
                // `((a, b): A)`: a pattern with a written type.
                Some(Tok::LParen) if self.annotated_pattern_ahead() => {
                    self.bump();
                    self.pattern()?;
                    self.expect(Tok::Colon, "`:`")?;
                    self.binder_type()?;
                    self.expect(Tok::RParen, "`)`")?;
                    self.node(first, NodeKind::PatternTyped);
                }
                Some(Tok::LParen)
                    if kind == NodeKind::Exists && self.bounded_misuse(false).is_some() =>
                {
                    return Err(self.bounded_misuse(false).expect("just found").into());
                }
                Some(Tok::LParen | Tok::LBrace) => self.pattern()?,
                _ => break,
            }
            params += 1;
        }
        if params == 0 {
            return Err(self.unexpected("a parameter name").into());
        }
        self.expect_fat_arrow("`=>`")?;
        self.expr()?;
        self.node(start, kind);
        Ok(())
    }

    /// Whether a `(` here opens an annotated parameter, `(x: A)` or
    /// `(x y: A)`, rather than a pattern.
    pub(super) fn annotated_param_ahead(&self) -> bool {
        let mut i = 1;
        while matches!(self.peek_at(i), Some(Tok::Lower(_))) {
            i += 1;
        }
        i > 1 && self.peek_at(i) == Some(&Tok::Colon)
    }

    /// Whether a `(` here opens a bounded binder of a `∀` or `∃`, `(x y ∈
    /// c)` or `((x y: T) ∈ c)` (docs/proposals/bounded-quantifiers.md, D3841,
    /// D3842). Neither is a valid binder otherwise, so no other reading is
    /// taken from them.
    pub(super) fn bounded_param_ahead(&self) -> bool {
        let names_from = |mut i: usize| {
            let start = i;
            while matches!(self.peek_at(i), Some(Tok::Lower(w)) if !w.contains('.')) {
                i += 1;
            }
            (i > start).then_some(i)
        };
        if self.peek() != Some(&Tok::LParen) {
            return false;
        }
        if self.peek_at(1) == Some(&Tok::LParen) {
            let Some(close) = self.matching.get(self.pos + 1).copied() else {
                return false;
            };
            if close == NO_PARTNER {
                return false;
            }
            let after = close as usize - self.pos + 1;
            return names_from(2).is_some_and(|i| self.peek_at(i) == Some(&Tok::Colon))
                && self.peek_at(after) == Some(&Tok::KwIn);
        }
        names_from(1).is_some_and(|i| self.peek_at(i) == Some(&Tok::KwIn))
    }

    /// `(x y ∈ c)` or `((x y: T) ∈ c)`, once [`Self::bounded_param_ahead`]
    /// has said this is one: a `BoundedParam`, holding the names (or the
    /// typed group, a `LambdaParam`), the `∈` and the range.
    pub(super) fn bounded_param(&mut self) -> Result<()> {
        let first = self.mark();
        self.bump();
        if self.peek() == Some(&Tok::LParen) {
            let group = self.mark();
            if let Some(default) = self.header_param_parts()?.default {
                return Err(error(
                    self.lowered_span(default),
                    "a bounded binder's variable can't have a default",
                )
                .into());
            }
            self.node(group, NodeKind::LambdaParam);
        } else {
            while matches!(self.peek(), Some(Tok::Lower(_))) {
                self.lower("a name")?;
            }
        }
        self.expect(Tok::KwIn, "`∈`")?;
        self.expr()?;
        self.expect(Tok::RParen, "`)`")?;
        self.node(first, NodeKind::BoundedParam);
        Ok(())
    }

    /// At a `(` after `∀` (`forall`) or `∃`, a bounded binder written in a
    /// form it doesn't take: another relation, `(n < 10)`, or a pattern,
    /// `((a, b) ∈ pairs)`. Neither text means anything today.
    pub(super) fn bounded_misuse(&self, forall: bool) -> Option<Diagnostic> {
        let close = match self.matching.get(self.pos).copied() {
            Some(NO_PARTNER) | None => return None,
            Some(close) => close as usize,
        };
        let (quantifier, connective) = if forall {
            ("∀", "→")
        } else {
            ("∃", "∧")
        };
        let mut i = self.pos + 1;
        while i < close && matches!(&self.tokens[i].tok, Tok::Lower(w) if !w.contains('.')) {
            i += 1;
        }
        let relation = matches!(
            self.tokens[i].tok,
            Tok::NotIn
                | Tok::Subset
                | Tok::Superset
                | Tok::Lt
                | Tok::Le
                | Tok::Gt
                | Tok::Ge
                | Tok::NotEq
                | Tok::Equals
        );
        if i > self.pos + 1 && relation {
            return Some(
                Diagnostic::error(
                    "E-PARSE",
                    "a variable after a quantifier is bounded with `∈`, and only `∈`",
                )
                .with_label(self.tokens[i].span, "only `∈` can bound a variable here")
                .with_note(format!(
                    "`{quantifier} (x ∈ xs) => P` is `{quantifier} (x: _) => x ∈ xs \
                     {connective} P`; write any other condition out, as in `{quantifier} (n: \
                     Nat) => n < 10 {connective} P`"
                )),
            );
        }
        // `((a, b) ∈ pairs)`: an `∈` at the top level of the bracket.
        let mut j = self.pos + 1;
        while j < close {
            match &self.tokens[j].tok {
                Tok::KwIn if j > self.pos + 1 => {
                    let pattern = self.tokens[self.pos + 1].span.to(self.tokens[j - 1].span);
                    return Some(
                        error(
                            pattern,
                            "a bounded binder's variables are names, not a pattern",
                        )
                        .with_note(format!(
                            "name the element and take it apart in the body, \
                                 `{quantifier} (pair ∈ pairs) => P pair.fst pair.snd`, or \
                                 write it out: `{quantifier} (a: A) (b: B) => (a, b) ∈ pairs \
                                 {connective} P a b`"
                        )),
                    );
                }
                Tok::LParen | Tok::LBracket | Tok::LBrace => match self.matching[j] {
                    NO_PARTNER => return None,
                    inner => j = inner as usize + 1,
                },
                _ => j += 1,
            }
        }
        None
    }

    /// Whether a `(` here opens a pattern with a written type, `((a, b): A)`:
    /// a bracketed group with a `:` at its top level and no comma before it.
    pub(super) fn annotated_pattern_ahead(&self) -> bool {
        let close = match self.matching[self.pos] {
            NO_PARTNER => return false,
            close => close as usize,
        };
        let mut i = self.pos + 1;
        while i < close {
            match &self.tokens[i].tok {
                Tok::Colon => return i > self.pos + 1,
                Tok::Comma => return false,
                Tok::LParen | Tok::LBracket | Tok::LBrace => match self.matching[i] {
                    NO_PARTNER => return false,
                    inner => i = inner as usize + 1,
                },
                _ => i += 1,
            }
        }
        false
    }
}
