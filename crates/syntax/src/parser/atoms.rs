//! Atoms: names, literals, brackets, field access and calls, signed and
//! negated atoms.

use super::*;

impl<'t> Parser<'t> {
    /// An atom followed by any field accesses, `p.address.city`. The `.` is
    /// written with no space on either side.
    ///
    /// At the head of an application (`head`), an uppercase name followed by
    /// braces is `C { f = e, … }`: named construction or a record argument,
    /// as `C` is declared (`ctor_fields_expr`). As an argument (`f C { … }`)
    /// `app` takes it (`brace_argument`).
    pub(super) fn atom(&mut self, head: bool) -> Result<()> {
        let section = self.peek() == Some(&Tok::Dot);
        let start = self.mark();
        let upper = matches!(self.peek(), Some(Tok::Upper(_)));
        // Whether what has been read is a name or a field, which `()`
        // written against it calls; in brackets, `(f)()`, it may be one.
        let paren = self.peek() == Some(&Tok::LParen);
        let mut callable = matches!(self.peek(), Some(Tok::Lower(_) | Tok::Upper(_) | Tok::Dot));
        self.atom_base(start)?;
        if upper && head && self.peek() == Some(&Tok::LBrace) {
            self.ctor_fields_expr()?;
            callable = false;
        }
        loop {
            if self.unit_call() && (callable || paren && self.callable_paren(start)) {
                let open = self.mark();
                self.bump();
                self.bump();
                self.node(open, NodeKind::Unit);
                self.node(start, NodeKind::App);
            }
            if !(self.peek() == Some(&Tok::Dot) && !self.section_at(self.pos)) {
                break;
            }
            let dot = self.tokens[self.pos].span;
            let field = match self.tokens.get(self.pos + 1) {
                Some(Token {
                    tok: Tok::Lower(text) | Tok::Upper(text),
                    span,
                    ..
                }) if (!text.contains('.')
                    || text.starts_with(|c: char| c.is_ascii_uppercase()))
                    && self.peek_at(1).is_some() =>
                {
                    (text, *span)
                }
                _ => {
                    return Err(error(dot, "expected a field name after `.`")
                        .with_note("`.` is for field access, as in `p.name`")
                        .into());
                }
            };
            if self.prev_span().end != dot.start || dot.end != field.1.start {
                if self.prev_span().end != dot.start
                    && let Some(diagnostic) = self.untyped_constructor()
                {
                    // `f .Rejected`, or `xs .Distinct` for `xs.Distinct`.
                    return Err(diagnostic
                        .with_note(format!(
                            "for a function of the value before it, leave out the space: `….{}`",
                            field.0
                        ))
                        .into());
                }
                return Err(
                    error(dot, "field access is written without spaces around the `.`")
                        .with_note(format!("write `….{}`", field.0))
                        .into(),
                );
            }
            self.pos += 2;
            self.node(start, NodeKind::FieldAccess);
            callable = true;
        }
        // At the head of an application, `app` marks the section, around
        // the arguments.
        if section && !head {
            self.node(start, NodeKind::Section);
        }
        Ok(())
    }

    /// Whether the bracketed atom from token `first` to here holds a name or
    /// a field access, which `()` written against it calls: `(f)()`.
    #[cold]
    #[inline(never)]
    pub(super) fn callable_paren(&self, first: u32) -> bool {
        let is_paren = |m: &&Mark| (m.start, m.end) == (first, self.pos as u32);
        if !self
            .marks
            .last()
            .is_some_and(|m| m.kind == NodeKind::Paren && is_paren(&m))
        {
            return false;
        }
        let (mut start, mut end) = (first + 1, self.pos as u32 - 1);
        loop {
            if end == start + 1 {
                return matches!(
                    self.tokens[start as usize].tok,
                    Tok::Lower(_) | Tok::Upper(_)
                );
            }
            let outer = self
                .marks
                .iter()
                .rev()
                .find(|m| (m.start, m.end) == (start, end))
                .map(|m| m.kind);
            match outer {
                Some(NodeKind::FieldAccess) => return true,
                Some(NodeKind::Paren) => (start, end) = (start + 1, end - 1),
                _ => return false,
            }
        }
    }

    /// `.name`, starting a method section: the start of its body.
    #[inline(never)]
    pub(super) fn section_start(&mut self) -> Result<()> {
        if let Some(diagnostic) = self.untyped_constructor() {
            return Err(diagnostic.into());
        }
        let start = self.mark();
        let dot = self.bump().span;
        match self.tokens.get(self.pos) {
            Some(Token {
                tok: Tok::Lower(text),
                span,
                ..
            }) if span.start == dot.end && !text.contains('.') && self.peek().is_some() => {}
            _ => {
                return Err(error(dot, "expected a name right after `.`")
                    .with_note("`.name args` is a method section, the function `x => x.name args`")
                    .into());
            }
        }
        self.pos += 1;
        self.node(start, NodeKind::FieldAccess);
        Ok(())
    }

    /// `"a${x}b${y}c"`: text pieces and interpolations.
    pub(super) fn interpolated_str(&mut self) -> Result<()> {
        let open = self.mark();
        self.bump();
        loop {
            // The lexer ends every text piece but the last with a `${`.
            let interpolation = self.mark();
            match self.peek() {
                Some(Tok::InterpOpen) => self.bump(),
                _ => return Err(self.unexpected("`${`").into()),
            };
            self.expr()?;
            match self.peek() {
                Some(Tok::InterpClose) => self.bump(),
                _ => return Err(self.unexpected("`}`").into()),
            };
            self.node(interpolation, NodeKind::Interpolation);
            if let Some(Tok::StrMid(_)) = self.peek() {
                self.bump();
            }
            match self.peek() {
                Some(Tok::StrEnd(_)) => {
                    self.bump();
                    break;
                }
                Some(Tok::InterpOpen) => {}
                _ => return Err(self.unexpected("`${` or the end of the text").into()),
            }
        }
        self.node(open, NodeKind::Interpolated);
        Ok(())
    }

    /// `-` at the start of an atom: a negative numeral (`-1`, the base of
    /// `-1.abs`), or an argument minus (`f -x`), which negates one atom with
    /// its dots and `()` calls, as any argument takes them.
    #[inline(never)]
    pub(super) fn negative_atom(&mut self) -> Result<()> {
        self.deeper()?;
        let numeral = negative_numeral(self.tokens, self.pos);
        if !argument_minus(self.tokens, self.pos) && !numeral {
            return Err(self.unexpected_name("an expression").into());
        }
        let start = self.mark();
        self.bump();
        if numeral {
            // The number `negative_numeral` saw, read here rather than by
            // `atom_base`, so that `atom` stays its only caller.
            self.bump();
        } else {
            self.atom(false)?;
        }
        self.node(start, NodeKind::Prefix);
        Ok(())
    }

    /// An argument `!` (`f !x`): the `!` and one atom with its dots and `()`
    /// calls, as any argument takes them.
    #[inline(never)]
    pub(super) fn bang_atom(&mut self) -> Result<()> {
        self.deeper()?;
        if !argument_bang(self.tokens, self.pos) {
            return Err(self.unexpected_name("an expression").into());
        }
        let start = self.mark();
        self.bump();
        self.atom(false)?;
        self.node(start, NodeKind::Prefix);
        Ok(())
    }

    /// An atom without its dots and `()` calls, starting at token `start`,
    /// the next. Always inlined, into `atom` and `brace_argument`: every
    /// level of a nested expression (`((…(0)…))`) goes through `atom` and
    /// this, and as two functions their frames don't share slots. Without
    /// the attribute, when 7a14ec83 gave it a second caller it stopped
    /// being inlined, and each level took about 780 bytes more of the
    /// stack (SW-875).
    #[inline(always)]
    pub(super) fn atom_base(&mut self, start: u32) -> Result<()> {
        match self.peek() {
            Some(Tok::Minus) => return self.negative_atom(),
            Some(Tok::Bang) => return self.bang_atom(),
            Some(Tok::Lower(_)) => {
                self.lower_q("an expression")?;
            }
            Some(Tok::Upper(_)) => {
                self.upper_q("an expression")?;
            }
            Some(
                Tok::Num(_)
                | Tok::Float(_)
                | Tok::Str(_)
                | Tok::Char(_)
                | Tok::Underscore
                | Tok::Question
                | Tok::Prop,
            ) => {
                self.bump();
            }
            Some(Tok::StrStart(_)) => return self.interpolated_str(),
            Some(Tok::KwInclude) => {
                self.bump();
                match self.peek() {
                    Some(Tok::Str(_)) => {
                        self.bump();
                        self.node(start, NodeKind::Include);
                    }
                    _ => {
                        return Err(self
                            .unexpected("a path in quotes, as in `include \"inputs/day04.txt\"`")
                            .into());
                    }
                }
            }
            Some(Tok::KwArithmetic) => {
                self.bump();
                // `arithmetic [e1, e2]`: extra facts, by term.
                if self.peek() == Some(&Tok::LBracket) {
                    self.fact_list()?;
                    self.node(start, NodeKind::Omega);
                }
            }
            Some(Tok::KwAlgebra) => {
                self.bump();
                // `algebra [h1, h2]`: hypotheses, by term.
                if self.peek() == Some(&Tok::LBracket) {
                    self.fact_list()?;
                    self.node(start, NodeKind::Ring);
                }
            }
            Some(Tok::KwCases) if self.bare_cases() => {
                self.bump();
            }
            Some(Tok::TypeU) => {
                self.bump();
                if let Some(Tok::Num(n)) = self.peek() {
                    let end = self.bump().span;
                    if u32::try_from(n).ok().is_none_or(|l| l > MAX_UNIVERSE_LEVEL) {
                        return Err(error(end, "universe level is too large")
                            .with_note(format!(
                                "the largest universe is `Type {MAX_UNIVERSE_LEVEL}`"
                            ))
                            .into());
                    }
                    self.node(start, NodeKind::Universe);
                }
            }
            Some(Tok::LParen) if self.peek_at(1) == Some(&Tok::RParen) => {
                self.bump();
                self.bump();
                self.node(start, NodeKind::Unit);
            }
            // `(x := e)`: an explicit argument by name
            // (docs/proposals/named-arguments.md §4.1).
            Some(Tok::LParen)
                if matches!(self.peek_at(1), Some(Tok::Lower(_)))
                    && self.peek_at(2) == Some(&Tok::ColonEq) =>
            {
                self.bump();
                self.lower("a name")?;
                self.bump();
                self.expr()?;
                self.close_bracket(start, Tok::RParen, "`)`", NodeKind::NamedArg)?;
            }
            Some(Tok::LParen) if self.operator_section_ahead() => return self.operator_section(),
            Some(Tok::LParen) => {
                self.bump();
                self.expr()?;
                if self.peek() == Some(&Tok::Comma) {
                    return self.tuple_expr(start);
                }
                if self.eat(&Tok::Colon) {
                    self.expr()?;
                    if self.peek() == Some(&Tok::Comma) {
                        return Err(self.tuple_annotation().into());
                    }
                    self.close_bracket(start, Tok::RParen, "`)`", NodeKind::Annotation)?;
                    return Ok(());
                }
                self.close_bracket(start, Tok::RParen, "`)`", NodeKind::Paren)?;
            }
            Some(Tok::LBracket)
                if matches!(self.peek_at(1), Some(Tok::Lower(_) | Tok::KwDecreasing))
                    && self.peek_at(2) == Some(&Tok::ColonEq) =>
            {
                self.bump();
                // `[decreasing := p]`: the proof a recursive call of a
                // definition with `decreasing` needs.
                if self.peek() == Some(&Tok::KwDecreasing) {
                    self.bump();
                } else {
                    self.lower("a name")?;
                }
                self.bump();
                self.expr()?;
                self.expect(Tok::RBracket, "`]`")?;
                self.node(start, NodeKind::NamedArg);
            }
            Some(Tok::LBracket) => {
                self.list_expr(start)?;
            }
            Some(Tok::LBrace) => return self.record_expr(),
            Some(Tok::Dot) => return self.section_start(),
            // A keyword as a lambda's parameter: `(test => …)`.
            None if self.modes.recover => return self.ran_out("an expression"),
            _ if self.peek_at(1) == Some(&Tok::FatArrow) => {
                return Err(self.unexpected_name("an expression").into());
            }
            _ => return Err(self.unexpected("an expression").into()),
        }
        Ok(())
    }
}
