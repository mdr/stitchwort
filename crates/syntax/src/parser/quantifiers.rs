//! Function types, `exists`, `forall`, implicit binders, and the inline
//! expression level with its sequences and `↔`.

use super::*;

impl<'t> Parser<'t> {
    /// `(x : A) -> B` or `[x : A] -> B`. Out of line, as `if_expr` is.
    #[inline(never)]
    pub(super) fn pi_expr(&mut self, start: u32, implicit: bool) -> Result<()> {
        let binder = if implicit {
            self.implicit_binder()?
        } else {
            self.binder()?
        };
        if let Some(first) = binder.attribute {
            return Err(misplaced_attributes(&first, "a function type's parameter").into());
        }
        self.expect(Tok::Arrow, "`->`")?;
        self.result_type()?;
        self.node(start, NodeKind::FunctionType);
        Ok(())
    }

    /// `let x := e; body` as an expression. Out of line, as the others are.
    #[inline(never)]
    pub(super) fn expression_let(&mut self) -> Result<()> {
        let start = self.mark();
        self.let_statement()?;
        self.let_body()?;
        self.node(start, NodeKind::LetExpr);
        Ok(())
    }

    pub(super) fn expr_inline(&mut self) -> Result<()> {
        let start = self.mark();
        if self.eat(&Tok::KwHandle) {
            return self.handle(start);
        }
        if self.peek() == Some(&Tok::KwLet) {
            return self.expression_let();
        }
        if self.eat(&Tok::KwMatch) {
            return self.match_piped(start);
        }
        if self.eat(&Tok::KwCalc) {
            return self.calc_expr(start);
        }
        if self.eat(&Tok::KwRewrite) {
            return self.rewrite_expr(start);
        }
        if self.eat(&Tok::KwCases) {
            return self.cases_expr(start);
        }
        if self.peek() == Some(&Tok::KwByWalking) {
            return self.walk_expr(start);
        }
        if self.peek() == Some(&Tok::KwByFacts) {
            return self.facts_expr(start);
        }
        if self.lambda_ahead()? {
            return self.lambda(start, NodeKind::Lambda);
        }
        if let Some(colon) = self.lambda_result_type_ahead() {
            return Err(lambda_result_type(self.tokens[colon].span).into());
        }
        if self.at_quantifier() {
            return self.quantifier();
        }
        if self.eat(&Tok::KwIf) {
            return self.if_expr(start);
        }
        let implicit = self.is_implicit_binder();
        if implicit || self.is_pi_binder() {
            return self.pi_expr(start, implicit);
        }
        // A method section at the start takes the expression up to a `->`
        // or `;` (D1192): its `Section` is marked here, around it.
        let section = self.peek() == Some(&Tok::Dot);
        if section {
            self.modes.section_head = Some(self.pos);
        }
        self.cmp_expr()?;
        if matches!(self.peek(), Some(Tok::AndAnd | Tok::OrOr)) {
            self.logic_chain(start)?;
        }
        if self.peek() == Some(&Tok::Iff) {
            self.iff(start)?;
        }
        if section && self.modes.section_closed != Some(start as usize) {
            self.node(start, NodeKind::Section);
        }
        if self.peek() == Some(&Tok::Arrow) {
            self.bump();
            self.result_type()?;
            self.node(start, NodeKind::Arrow);
            return Ok(());
        }
        if self.peek() == Some(&Tok::Semi) && self.sequence_ahead() {
            return self.sequence(start);
        }
        Ok(())
    }

    /// Whether the `;` at the current token continues a sequence `a; b`
    /// rather than ending a `let`'s value (`let x := a; body`): it does
    /// unless a `let`'s value is being parsed and the `;` isn't inside
    /// brackets opened since that `let`.
    #[inline(never)]
    pub(super) fn sequence_ahead(&self) -> bool {
        let Some(start) = self.modes.let_value else {
            return true;
        };
        let depth = self.tokens[start..self.pos]
            .iter()
            .fold(0i64, |d, t| match t.tok {
                Tok::LBracket | Tok::LParen | Tok::LBrace => d + 1,
                Tok::RBracket | Tok::RParen | Tok::RBrace => d - 1,
                _ => d,
            });
        depth > 0
    }

    /// `a; b`, after `a`, which starts at token `start`: run `a`, then give
    /// `b`'s value (SW-888, D1700).
    /// The same tree as the block lines `a` and `b`, so `a; b; c` is
    /// `Seq(a, Seq(b, c))` and `a; let x := e; b` binds `x` for `b`. The
    /// rest runs as far as an expression can, as an expression `let`'s body
    /// does.
    #[inline(never)]
    pub(super) fn sequence(&mut self, start: u32) -> Result<()> {
        let semi = self.bump().span;
        let at_end = self
            .peek()
            .is_none_or(|t| matches!(t, Tok::RParen | Tok::RBracket | Tok::RBrace | Tok::Comma));
        if at_end {
            let message =
                "`;` needs an expression after it: `(a; b)` runs `a`, then gives `b`'s value";
            // The next line is the block's next line, which needs no `;`.
            let note = if self.tokens.get(self.pos).is_some_and(|t| t.line_start) {
                "the next line starts a new line of the block: leave out the `;` at the end of this one"
            } else {
                "`;` goes between two expressions: leave out a `;` at the end"
            };
            return Err(error(semi, message).with_note(note).into());
        }
        self.expr()?;
        self.node(start, NodeKind::Seq);
        Ok(())
    }

    /// `p <-> q`, after `p`, which starts at token `start` (D1202). Looser
    /// than `&&` and `||`, tighter than `->`, and not associative, as in
    /// Rocq. The right
    /// side may be an `exists` or a `forall`. Out of line, as `logic_chain`
    /// is.
    #[inline(never)]
    pub(super) fn iff(&mut self, start: u32) -> Result<()> {
        self.bump();
        if self.at_quantifier() {
            self.quantifier()?;
        } else {
            let right = self.mark();
            self.cmp_expr()?;
            if matches!(self.peek(), Some(Tok::AndAnd | Tok::OrOr)) {
                self.logic_chain(right)?;
            }
        }
        if self.peek() == Some(&Tok::Iff) {
            let written = self.spelled(&self.tokens[self.pos]);
            return Err(
                Diagnostic::error("E-PARSE", format!("{written} doesn't chain"))
                    .with_label(self.here(), format!("a second {written}"))
                    .with_note(format!(
                        "`p {0} q {0} r` could mean either grouping: add brackets",
                        written.trim_matches('`')
                    ))
                    .into(),
            );
        }
        self.node(start, NodeKind::Iff);
        Ok(())
    }

    /// `exists (x: T) => P`, at the `exists`: `Exists T ((x: T) => P)`
    /// (D1203). What follows is a lambda, its type left out where it can be
    /// inferred (`exists k => P k`); several parameters nest, so
    /// `exists (a b: Nat) => P` is `exists (a: Nat) => exists (b: Nat) => P`.
    #[inline(never)]
    pub(super) fn exists_expr(&mut self) -> Result<()> {
        let keyword = self.mark();
        self.bump();
        if !self.lambda_ahead()? {
            let note = if self.bounded_param_ahead() {
                BOUNDED_ARROW
            } else {
                "\"there exists\" is written `exists (x: T) => P`"
            };
            return Err(self
                .unexpected("a parameter and `=>` after `exists`")
                .with_note(note)
                .into());
        }
        self.lambda(keyword, NodeKind::Exists)
    }

    /// Whether an `exists` or a `forall` starts here.
    pub(super) fn at_quantifier(&self) -> bool {
        matches!(self.peek(), Some(Tok::KwExists | Tok::KwForall))
    }

    /// `exists …` or `forall …`, at the keyword.
    #[inline(never)]
    pub(super) fn quantifier(&mut self) -> Result<()> {
        if self.peek() == Some(&Tok::KwForall) {
            self.forall_expr()
        } else {
            self.exists_expr()
        }
    }

    /// `forall (x: T) => P`, at the `forall`: the function type `(x: T) ->
    /// P`, the same term (D3458). The parameters are a lambda's without
    /// patterns: `(x y: T)`, `[a: Type]`, `[auto h: P]`, `[auto P]`, or a
    /// bare name, its type inferred (`forall n => n + 0 = n`). Each group is
    /// one function type, as `(x y: T) -> P` is. The body runs to the end of
    /// the expression, as an `exists`'s does.
    #[inline(never)]
    pub(super) fn forall_expr(&mut self) -> Result<()> {
        let written = self.spelled(&self.tokens[self.pos]);
        let keyword = self.mark();
        self.bump();
        let mut groups = 0;
        let mut bounded = false;
        loop {
            let first = self.mark();
            match self.peek() {
                Some(Tok::Lower(w)) if !w.contains('.') => {
                    self.lower("a name")?;
                }
                Some(Tok::Underscore) => {
                    self.bump();
                }
                Some(Tok::LParen) if self.bounded_param_ahead() => {
                    self.bounded_param()?;
                    bounded = true;
                }
                Some(Tok::LParen) if self.annotated_param_ahead() => {
                    if let Some(default) = self.header_param_parts()?.default {
                        return Err(error(
                            self.lowered_span(default),
                            "a `forall` parameter can't have a default",
                        )
                        .with_note(
                            "defaults belong to a definition's parameters: `def f (x: Nat := 0)`",
                        )
                        .into());
                    }
                    self.node(first, NodeKind::LambdaParam);
                }
                Some(Tok::LBracket)
                    if self.implicit_group_at(self.pos) || self.nameless_auto_at(self.pos) =>
                {
                    self.header_param_parts()?;
                    self.node(first, NodeKind::LambdaParam);
                }
                Some(Tok::LParen) if self.bounded_misuse(true).is_some() => {
                    return Err(self.bounded_misuse(true).expect("just found").into());
                }
                _ => break,
            }
            groups += 1;
        }
        if groups == 0 || self.peek() != Some(&Tok::FatArrow) {
            let expected = if groups == 0 {
                format!("a parameter after {written}")
            } else {
                format!("`=>` after the parameters of {written}")
            };
            let note = if self.peek() == Some(&Tok::Comma) {
                "\"for all\" is written `forall (x: T) => P` or `∀ (x: T) => P`: `=>` follows \
                 the parameters, not `,`"
            } else if bounded && self.peek() == Some(&Tok::Arrow) {
                BOUNDED_ARROW
            } else {
                "\"for all\" is written `forall (x: T) => P` or `∀ (x: T) => P`: its \
                 parameters are names or bracketed groups, `(x y: T)` or `[a: Type]`, then `=>`"
            };
            return Err(self.unexpected(&expected).with_note(note).into());
        }
        self.bump();
        self.expr()?;
        self.node(keyword, NodeKind::Forall);
        Ok(())
    }

    /// `[ name+ :` starts an implicit binder, as does `[auto` followed by an
    /// uppercase name (`[auto Ord a] -> …`, an auto parameter without a
    /// name); `[a, b]` is a list literal.
    pub(super) fn is_implicit_binder(&self) -> bool {
        if self.peek() != Some(&Tok::LBracket) {
            return false;
        }
        if self.nameless_auto_at(self.pos) {
            return true;
        }
        let mut i = self.pos + 1;
        // Past attributes, `[@[js.name "n"] count: Nat]`.
        while self.tokens.get(i).map(|t| &t.tok) == Some(&Tok::At)
            && let Some(&close) = self.matching.get(i + 1)
            && close != NO_PARTNER
        {
            i = close as usize + 1;
        }
        let first_name = i;
        while let Some(Token {
            tok: Tok::Lower(_), ..
        }) = self.tokens.get(i)
        {
            i += 1;
        }
        i > first_name && self.tokens.get(i).map(|t| &t.tok) == Some(&Tok::Colon)
    }

    /// Whether the `[` at token `i` opens an auto binder without a name,
    /// `[auto Ord a]`: `auto` followed by an uppercase name.
    pub(super) fn nameless_auto_at(&self, i: usize) -> bool {
        matches!(self.tokens.get(i + 1).map(|t| &t.tok), Some(Tok::Lower(w)) if w == "auto")
            && matches!(self.tokens.get(i + 2).map(|t| &t.tok), Some(Tok::Upper(_)))
    }

    /// `[x y : A]`, or `[auto x : P]`, or `[auto P]`.
    pub(super) fn implicit_binder(&mut self) -> Result<BinderRead> {
        let mark = self.mark();
        let binder = self.implicit_binder_parts()?;
        self.node(mark, NodeKind::Binder);
        Ok(binder)
    }

    pub(super) fn implicit_binder_parts(&mut self) -> Result<BinderRead> {
        if self.nameless_auto_at(self.pos) {
            self.bump();
            let auto = self.bump().span;
            let ty = self.mark();
            self.expr()?;
            let ty = (ty, self.mark());
            self.expect(Tok::RBracket, "`]`")?;
            return Ok(BinderRead {
                attribute: None,
                auto: true,
                nameless: true,
                first_name: auto,
                ty,
                default: None,
            });
        }
        self.expect(Tok::LBracket, "`[`")?;
        let attribute = self.attributes()?;
        let first = self.lower("a name")?;
        let mut names = 1;
        let mut second = None;
        while let Some(Tok::Lower(_)) = self.peek() {
            let name = self.lower("a name")?;
            second.get_or_insert(name.span);
            names += 1;
        }
        // `auto` is only special as the first word of a binder with names after it.
        let auto = names > 1 && name_text(first) == "auto";
        self.expect(Tok::Colon, "`:`")?;
        let ty = self.mark();
        self.binder_type()?;
        let ty = (ty, self.mark());
        self.expect(Tok::RBracket, "`]`")?;
        Ok(BinderRead {
            attribute,
            auto,
            nameless: false,
            first_name: if auto {
                second.unwrap_or(first.span)
            } else {
                first.span
            },
            ty,
            default: None,
        })
    }

    /// Whether a lambda starts here: a run of one or more parameters followed
    /// by `=>` (docs/proposals/lambda-syntax.md §5.1). A parameter is a
    /// lower-case name (unqualified), `_`, or a bracketed group (`(`, `{`, or
    /// `[` opening an implicit binder), which the scan skips in one step with
    /// the bracket table. The run continues while the next token isn't a
    /// stop, and the `=>` after it isn't one either. Nothing is consumed.
    /// An implicit group is `[a: Type]`, `[auto h: P]` or `[auto P]` (§4.3).
    #[inline(never)]
    pub(super) fn lambda_ahead(&self) -> Result<bool> {
        let mut i = self.pos;
        let mut count = 0;
        while i < self.tokens.len() && !self.is_stop(i) {
            match &self.tokens[i].tok {
                Tok::Lower(w) if !w.contains('.') => i += 1,
                Tok::Underscore => i += 1,
                Tok::LParen | Tok::LBrace => match self.matching[i] {
                    NO_PARTNER => return Ok(false),
                    close => i = close as usize + 1,
                },
                Tok::LBracket if self.implicit_group_at(i) || self.nameless_auto_at(i) => {
                    match self.matching[i] {
                        NO_PARTNER => return Ok(false),
                        close => i = close as usize + 1,
                    }
                }
                _ => break,
            }
            count += 1;
        }
        Ok(count > 0
            && i < self.tokens.len()
            && self.tokens[i].tok == Tok::FatArrow
            && !self.is_stop(i))
    }

    /// The `:` of a lambda written with a result type, `(x: A): B => body`:
    /// a run of parameters ending in a bracketed one, then `:`, then a `=>`
    /// later in the expression, before the bracket around it closes. Nothing
    /// is consumed.
    #[inline(never)]
    pub(super) fn lambda_result_type_ahead(&self) -> Option<usize> {
        let mut i = self.pos;
        let mut bracketed_last = false;
        while i < self.tokens.len() && !self.is_stop(i) {
            match &self.tokens[i].tok {
                Tok::Lower(w) if !w.contains('.') => {
                    i += 1;
                    bracketed_last = false;
                }
                Tok::Underscore => {
                    i += 1;
                    bracketed_last = false;
                }
                Tok::LParen | Tok::LBracket => match self.matching[i] {
                    NO_PARTNER => return None,
                    close => {
                        i = close as usize + 1;
                        bracketed_last = true;
                    }
                },
                _ => break,
            }
        }
        if !bracketed_last || self.tokens.get(i).map(|t| &t.tok) != Some(&Tok::Colon) {
            return None;
        }
        let colon = i;
        i += 1;
        // Quantifiers met so far whose `=>` hasn't come: each takes one, so
        // `(e): ∃ (y: T) => P` is an annotation, and `(x: A): ∃ (y: T) => P
        // => body` a lambda with a result type.
        let mut quantifiers = 0;
        while i < self.tokens.len() && !self.is_stop(i) {
            match &self.tokens[i].tok {
                Tok::KwExists | Tok::KwForall => {
                    quantifiers += 1;
                    i += 1;
                }
                Tok::FatArrow if quantifiers > 0 => {
                    quantifiers -= 1;
                    i += 1;
                }
                Tok::FatArrow => return Some(colon),
                // A closer here ends the bracket the expression is in, so a
                // `=>` after it belongs to an enclosing lambda.
                Tok::ColonEq | Tok::RParen | Tok::RBracket | Tok::RBrace => return None,
                Tok::LParen | Tok::LBracket | Tok::LBrace => match self.matching[i] {
                    NO_PARTNER => return None,
                    close => i = close as usize + 1,
                },
                _ => i += 1,
            }
        }
        None
    }

    /// Whether the `[` at token `i` opens an implicit binder: `[name+ :`
    /// (this covers `[auto name :`), or `[name+]`, one missing its type,
    /// which `header_param` reports when it ends a lambda's run.
    pub(super) fn implicit_group_at(&self, i: usize) -> bool {
        let mut j = i + 1;
        while matches!(
            self.tokens.get(j),
            Some(Token {
                tok: Tok::Lower(_),
                ..
            })
        ) {
            j += 1;
        }
        j > i + 1
            && matches!(
                self.tokens.get(j),
                Some(Token {
                    tok: Tok::Colon | Tok::RBracket,
                    ..
                })
            )
    }

    /// `( name+ : ... ) ->`
    pub(super) fn is_pi_binder(&self) -> bool {
        if self.peek() != Some(&Tok::LParen) {
            return false;
        }
        let mut i = self.pos + 1;
        let first_name = i;
        while let Some(Token {
            tok: Tok::Lower(_), ..
        }) = self.tokens.get(i)
        {
            i += 1;
        }
        if i == first_name || self.tokens.get(i).map(|t| &t.tok) != Some(&Tok::Colon) {
            return false;
        }
        match self.matching[self.pos] {
            NO_PARTNER => false,
            close => self.tokens.get(close as usize + 1).map(|t| &t.tok) == Some(&Tok::Arrow),
        }
    }
}
