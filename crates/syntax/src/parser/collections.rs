//! Tuples, records and list literals (comprehensions, spreads, `for`
//! items), and the elements they share.

use super::*;

impl<'t> Parser<'t> {
    /// The rest of `(a, b, c)` after its first component, which starts at
    /// `span`. Its own function, so the stack frame of the parser's
    /// recursive functions stays small (the nesting limit is measured in
    /// stack).
    #[inline(never)]
    pub(super) fn tuple_expr(&mut self, start: u32) -> Result<()> {
        let mut items = 1;
        while self.eat(&Tok::Comma) {
            if self.peek() == Some(&Tok::RParen) && items >= 2 {
                break;
            }
            self.expr()?;
            items += 1;
        }
        if self.peek() == Some(&Tok::Colon) {
            return Err(self.tuple_annotation().into());
        }
        self.close_bracket(start, Tok::RParen, "`)`", NodeKind::Tuple)
    }

    /// The same for patterns.
    #[inline(never)]
    pub(super) fn tuple_pattern(&mut self, start: u32) -> Result<()> {
        let mut items = 1;
        while self.eat(&Tok::Comma) {
            if self.peek() == Some(&Tok::RParen) && items >= 2 {
                break;
            }
            self.tuple_item()?;
            items += 1;
        }
        self.expect_after_pattern(Tok::RParen, "`)`")?;
        self.node(start, NodeKind::PatternTuple);
        Ok(())
    }

    /// A component of a tuple pattern, or several, `p | q`.
    pub(super) fn tuple_item(&mut self) -> Result<()> {
        let start = self.mark();
        self.tuple_component()?;
        self.alternatives(start, Self::tuple_component)
    }

    /// An element of a list pattern, or several, `p | q`.
    pub(super) fn list_item(&mut self) -> Result<()> {
        let start = self.mark();
        self.list_component()?;
        self.alternatives(start, Self::list_component)
    }

    /// A component of a list pattern: a constructor's arguments run to the
    /// next `,` or `]`; `-k` is allowed, as in a tuple.
    ///
    /// Depth: one frame for each `++` in the component, so at most as many as
    /// the pattern's tokens.
    pub(super) fn list_component(&mut self) -> Result<()> {
        let start = self.mark();
        if self.ctor_ahead() {
            self.ctor_name()?;
            self.ctor_args(start, |t| {
                matches!(
                    t,
                    Some(Tok::Comma | Tok::RBracket | Tok::Pipe | Tok::PlusPlus) | None
                )
            })?;
            return self.pattern_append(start, Self::list_component);
        }
        self.tuple_component()
    }

    /// A component of a tuple pattern: a pattern, or `-k`, which the
    /// tuple's brackets already delimit (`(-1, 0)`, `(0, -1)`).
    pub(super) fn tuple_component(&mut self) -> Result<()> {
        self.tuple_component_expected("a pattern")
    }

    /// [`Self::tuple_component`] where the caller names what it expects
    /// instead of a pattern, as a `let` expects `:=` after its pattern.
    pub(super) fn tuple_component_expected(&mut self, expected: &str) -> Result<()> {
        self.deeper()?;
        let start = self.mark();
        if self.ctor_ahead() {
            // A constructor's arguments run to the next `,` or `)`:
            // `(Some x, Some y)`.
            self.ctor_name()?;
            self.ctor_args(start, |t| {
                matches!(
                    t,
                    Some(Tok::Comma | Tok::RParen | Tok::Pipe | Tok::PlusPlus) | None
                )
            })?;
            return self.pattern_append(start, Self::tuple_component);
        }
        if self.peek() != Some(&Tok::Minus) {
            self.pattern_expected(expected)?;
            return self.pattern_append(start, Self::tuple_component);
        }
        self.bump();
        let Some(Tok::Num(_)) = self.peek() else {
            return Err(self.unexpected("a number").into());
        };
        self.bump();
        self.node(start, NodeKind::PatternNegative);
        Ok(())
    }

    /// `(a, b : T)`, or `(a : T, b)`: an annotation inside a tuple.
    pub(super) fn tuple_annotation(&self) -> Diagnostic {
        error(
            self.here(),
            "an annotation can't be written inside a tuple without brackets",
        )
        .with_note(
            "to annotate one component, write `(a, (b: T))`; to annotate the pair, write \
             `((a, b): T)`",
        )
    }

    /// `C { f = e, g }` at the head of an application: braces right after an
    /// uppercase name, already read. Whether they name `C`'s fields or are a
    /// record passed to it depends on how `C` is declared, which the
    /// elaborator knows (docs/proposals/brace-syntax-review.md §5).
    #[inline(never)]
    pub(super) fn ctor_fields_expr(&mut self) -> Result<()> {
        let ctor = self.mark() - 1;
        self.record_expr()?;
        self.node(ctor, NodeKind::CtorFields);
        Ok(())
    }

    /// `f C { … }`: braces right after an uppercase name that is an argument
    /// of `f`.
    #[inline(never)]
    pub(super) fn brace_argument(&mut self) -> Result<()> {
        let ctor = self.mark();
        self.atom_base(ctor)?;
        self.record_expr()?;
        self.node(ctor, NodeKind::CtorFields);
        Ok(())
    }

    /// `{ name = e, age }` (a literal; `age` is punned) or `{ base | age = e }`
    /// (an update). A literal's fields are in the order written.
    pub(super) fn record_expr(&mut self) -> Result<()> {
        let start = self.mark();
        self.expect(Tok::LBrace, "`{`")?;
        self.record_body(start)
    }

    /// The span of the `}` closing the `{` at token `start`, if the braces
    /// look like an ability row before its result type: they start with a
    /// capital name, and something a type can start with follows on the same
    /// line.
    #[cold]
    fn row_before_type(&self, start: u32) -> Option<Span> {
        let start = start as usize;
        if !matches!(self.tokens.get(start + 1)?.tok, Tok::Upper(_)) {
            return None;
        }
        let mut depth = 0usize;
        for (i, token) in self.tokens.iter().enumerate().skip(start + 1) {
            match token.tok {
                Tok::LParen | Tok::LBracket | Tok::LBrace => depth += 1,
                Tok::RParen | Tok::RBracket | Tok::RBrace if depth > 0 => depth -= 1,
                Tok::RBrace => {
                    let next = self.tokens.get(i + 1)?;
                    return (!next.line_start && opens_atom(&next.tok)).then_some(token.span);
                }
                _ => {}
            }
        }
        None
    }

    /// The closing brace of the `{` at token `start`, if it reads as a row
    /// of abilities given to a type, `Routes {State Nat}`: it follows a
    /// capitalised name on the same line, and holds names, the first of
    /// them capitalised.
    fn row_as_argument(&self, start: u32) -> Option<Span> {
        let start = start as usize;
        let open = self.tokens.get(start)?;
        let before = self.tokens.get(start.checked_sub(1)?)?;
        if open.line_start || !matches!(before.tok, Tok::Upper(_)) {
            return None;
        }
        let close = *self.matching.get(start)?;
        if close == NO_PARTNER {
            return None;
        }
        let inside = self.tokens.get(start + 1..close as usize)?;
        let row = matches!(inside.first()?.tok, Tok::Upper(_))
            && inside
                .iter()
                .all(|t| matches!(t.tok, Tok::Upper(_) | Tok::Lower(_) | Tok::Comma));
        row.then(|| self.tokens[close as usize].span)
    }

    pub(super) fn record_body(&mut self, start: u32) -> Result<()> {
        if self.peek() == Some(&Tok::RBrace) {
            self.bump();
            self.node(start, NodeKind::Record);
            return Ok(());
        }
        let literal = matches!(self.peek(), Some(Tok::Lower(_)))
            && matches!(
                self.peek_at(1),
                Some(Tok::Equals | Tok::Comma | Tok::RBrace)
            );
        // A `{` with its contents on the following lines is how a proof
        // block from another language is written: point that out rather
        // than only saying that a record update needs a `|`.
        let block = self
            .tokens
            .get(start as usize + 1)
            .is_some_and(|token| token.line_start);
        if !literal {
            self.expr()?;
            // The `{` at the end of a line: the contents ran out before the
            // `|` that starts an update's fields, so the brace is left open
            // ([`Self::close_bracket`]).
            if self.peek() != Some(&Tok::Pipe) && self.bracket_ran_out() {
                self.node(start, NodeKind::Error);
                return Ok(());
            }
            if matches!(self.peek(), Some(Tok::RBrace | Tok::Comma))
                && let Some(close) = self.row_before_type(start)
            {
                return Err(Diagnostic::error("E-PARSE", ROW_AS_RECORD)
                    .with_label(
                        self.tokens[start as usize].span.to(close),
                        "read as a record",
                    )
                    .with_note(ROW_AS_RECORD_NOTE)
                    .into());
            }
            if self.peek() != Some(&Tok::Pipe) {
                if let Some(close) = self.row_as_argument(start) {
                    return Err(Diagnostic::error(
                        "E-PARSE",
                        "a row of abilities can't be a type's argument",
                    )
                    .with_label(
                        self.tokens[start as usize].span.to(close),
                        "this `{…}` is a row of abilities",
                    )
                    .with_note(
                        "abilities belong to a function's arrow, `A → {…} B`: write the \
                         function that performs them and give it that type",
                    )
                    .with_note(
                        "a value whose type would need the row, such as a list of a service's \
                         routes, goes in that function's body with `let` and no type: `let routes \
                         := […]`",
                    )
                    .into());
                }
                let mut diagnostic = self.unexpected("`|` and the fields to update");
                if block {
                    diagnostic = diagnostic.with_note(
                        "braces make a record or a record update; a proof block is written by \
                         indentation, with each `let …` on its own line before the term",
                    );
                }
                return Err(diagnostic.into());
            }
            self.bump();
        }
        let mut fields = 0;
        loop {
            if self.peek() == Some(&Tok::RBrace) && fields > 0 {
                break;
            }
            let name = self.mark();
            self.lower("a field name")?;
            if self.eat(&Tok::Equals) {
                self.expr()?;
                self.node(name, NodeKind::RecordField);
            }
            fields += 1;
            if !self.eat(&Tok::Comma) {
                break;
            }
        }
        self.close_bracket(start, Tok::RBrace, "`,` or `}`", NodeKind::Record)?;
        Ok(())
    }

    /// A list literal, at its `[`. The first `..` spread's (or guarded
    /// item's) tokens, if it has one. A literal whose only item is a
    /// `for … => item` (with a trailing comma or not) is a lone
    /// comprehension, the `Comprehension` node it has always been, so its
    /// term is unchanged; among other items the `for` is a `GuardedItem`
    /// (docs/proposals/collection-literals.md §5.4).
    #[inline(never)]
    pub(super) fn list_expr(&mut self, start: u32) -> Result<Option<(u32, u32)>> {
        self.bump();
        let mut spread = None;
        let mut items = 0;
        let mut first_for = false;
        if self.peek() != Some(&Tok::RBracket) {
            loop {
                let item = self.mark();
                if self.list_expr_item()? {
                    spread.get_or_insert((item, self.mark()));
                }
                if items == 0 {
                    first_for = self
                        .tokens
                        .get(item as usize)
                        .is_some_and(|t| t.tok == Tok::KwFor);
                }
                items += 1;
                let alone = self.peek() == Some(&Tok::RBracket)
                    || (self.peek() == Some(&Tok::Comma)
                        && self.peek_at(1) == Some(&Tok::RBracket));
                if items == 1 && first_for && alone {
                    self.eat(&Tok::Comma);
                    let item = self.marks.pop();
                    debug_assert!(item.is_some_and(|m| m.kind == NodeKind::GuardedItem));
                    self.close_bracket(start, Tok::RBracket, "`]`", NodeKind::Comprehension)?;
                    return Ok(None);
                }
                if !self.eat(&Tok::Comma) || self.peek() == Some(&Tok::RBracket) {
                    break;
                }
            }
        }
        self.close_bracket(start, Tok::RBracket, "`,` or `]`", NodeKind::List)?;
        Ok(spread)
    }

    /// `for p in xs, let q := e, if c => item` among a list literal's
    /// items, at its `for`: a comprehension (docs/proposals/comprehensions.md)
    /// whose results are joined in at that place, or, alone in its brackets,
    /// the whole list. Its qualifiers are `Generator`, `Let` and `Guard`
    /// nodes, the first always a generator. Each runs to the next `,` or to
    /// the `=>` before the item, read as an arm's guard is, so `x in xs => e`
    /// doesn't read `xs => e` as a lambda. The item is an element or a
    /// spread, as after a guarded `if`, and not another guarded item: a
    /// condition goes among the qualifiers.
    #[inline(never)]
    pub(super) fn for_item(&mut self) -> Result<()> {
        let start = self.mark();
        self.bump();
        let outer = std::mem::replace(&mut self.modes.in_list, false);
        let qualifiers = self.comprehension_qualifiers();
        self.modes.in_list = outer;
        qualifiers?;
        self.expect(Tok::FatArrow, "`,` or `=>` and the result")?;
        let result = self.mark();
        let marks = self.marks.len();
        let saved = self.modes.item_start.replace(self.pos);
        let item = self.element_or_spread();
        self.modes.item_start = saved;
        item?;
        if self.marks[marks..]
            .iter()
            .any(|m| m.kind == NodeKind::GuardedItem && m.start == result)
        {
            let at = self.tokens[result as usize]
                .span
                .to(self.tokens[self.pos - 1].span);
            return Err(
                error(at, "a comprehension's result can't be a guarded item")
                    .with_note(
                        "its condition goes among the qualifiers, after the generator whose names \
                     it uses: `[for x in xs, if c => x]`",
                    )
                    .into(),
            );
        }
        self.node(start, NodeKind::GuardedItem);
        Ok(())
    }

    pub(super) fn comprehension_qualifiers(&mut self) -> Result<()> {
        let mut first = true;
        loop {
            match self.peek() {
                Some(Tok::KwIf | Tok::KwLet) if first => {
                    return Err(error(
                        self.here(),
                        "a comprehension starts with a generator, `x in xs`",
                    )
                    .with_note(
                        "`if c` and `let x := e` come after the generator whose names they \
                         use: `[for x in xs, if c => x]`",
                    )
                    .into());
                }
                Some(Tok::KwIf) => self.guard()?,
                Some(Tok::KwLet) => {
                    let at = self.pos;
                    let saved = self.modes.guard_start.replace(self.pos);
                    let statement = self.let_statement();
                    self.modes.guard_start = saved;
                    statement?;
                    if let Some(arrow) = self.bind_arrow(at) {
                        return Err(error(
                            arrow,
                            "a comprehension's `let` is written `let x := e`: `<-` binds only \
                             in a block",
                        )
                        .with_note("to take each element of a list, write a generator, `x in xs`")
                        .into());
                    }
                }
                _ => self.generator()?,
            }
            first = false;
            if !self.eat(&Tok::Comma) {
                return Ok(());
            }
        }
    }

    /// `p in xs`, or `some p in xs`, keeping only the elements `p` matches:
    /// a comprehension's generator. `some in xs` binds a name `some`.
    pub(super) fn generator(&mut self) -> Result<()> {
        let start = self.mark();
        if matches!(self.peek(), Some(Tok::Lower(w)) if w == "some")
            && self.peek_at(1) != Some(&Tok::KwIn)
        {
            self.bump();
        }
        let pattern = self.mark();
        if self.ctor_ahead() {
            self.ctor_name()?;
            self.ctor_args(pattern, |t| matches!(t, Some(Tok::KwIn) | None))?;
        } else {
            self.tuple_component_expected("a pattern, as in `x in xs`")?;
        }
        self.expect(Tok::KwIn, "`in` and the list to take the elements from")?;
        let saved = self.modes.guard_start.replace(self.pos);
        let source = self.expr();
        self.modes.guard_start = saved;
        source?;
        self.node(start, NodeKind::Generator);
        Ok(())
    }

    /// An element, a `..xs` spread (docs/proposals/list-spread.md): a
    /// list joined in at that place, or a guarded item `if c => x`, which
    /// is a spread of `[x]` or nothing. Whether it was a spread or guarded.
    pub(super) fn list_expr_item(&mut self) -> Result<bool> {
        let outer = self.modes;
        self.modes.in_list = true;
        self.modes.item_start = Some(self.pos);
        let start = self.mark();
        let marks = self.marks.len();
        let item = if self.peek() == Some(&Tok::KwFor) {
            self.for_item().map(|()| true)
        } else {
            self.element_or_spread()
        };
        self.modes.in_list = outer.in_list;
        self.modes.item_start = outer.item_start;
        let spread = item.map_err(|e| self.let_item(start, e))?;
        Ok(spread
            || self.marks[marks..]
                .iter()
                .any(|m| m.kind == NodeKind::GuardedItem && m.start == start))
    }

    /// The error for a list item that failed to parse, which `let` starts:
    /// if a `,` or `=>` came before the `;` an expression `let` needs, it
    /// was meant as a comprehension's `let`, which can't start an item.
    #[cold]
    pub(super) fn let_item(&self, start: u32, e: Box<Diagnostic>) -> Box<Diagnostic> {
        let start = start as usize;
        if self.tokens.get(start).map(|t| &t.tok) != Some(&Tok::KwLet) {
            return e;
        }
        let mut depth = 0i64;
        for token in &self.tokens[start + 1..] {
            match token.tok {
                Tok::LBracket | Tok::LParen | Tok::LBrace => depth += 1,
                Tok::RBracket | Tok::RParen | Tok::RBrace if depth == 0 => return e,
                Tok::RBracket | Tok::RParen | Tok::RBrace => depth -= 1,
                Tok::Semi if depth == 0 => return e,
                Tok::Comma | Tok::FatArrow if depth == 0 => {
                    return error(
                        self.tokens[start].span,
                        "a list item can't start with `let`",
                    )
                    .with_note(
                        "an item there only when a condition holds starts with `if`: `[a, if c \
                         => x]`; to name a value for an item, bind it before the list: `let y \
                         := e; [a, if y > 0 => y]`",
                    )
                    .into();
                }
                _ => {}
            }
        }
        e
    }

    /// An element, or a `..xs` spread. Whether it was a spread.
    pub(super) fn element_or_spread(&mut self) -> Result<bool> {
        if self.peek() != Some(&Tok::DotDot) {
            if self.peek() == Some(&Tok::Question)
                && matches!(self.peek_at(1), Some(Tok::Lower(_) | Tok::Upper(_)))
                && self.tokens[self.pos].span.end == self.tokens[self.pos + 1].span.start
            {
                let at = self.tokens[self.pos]
                    .span
                    .to(self.tokens[self.pos + 1].span);
                return Err(error(at, "`?` before an item doesn't make it optional")
                    .with_note(
                        "`?` is a hole, so `?x` would be a hole applied to `x`; to include an \
                         `Option` in a list when it holds a value, spread it: `[a, ..opt, b]`",
                    )
                    .into());
            }
            self.expr()?;
            return Ok(false);
        }
        let dots = self.mark();
        self.bump();
        if matches!(self.peek(), Some(Tok::Comma | Tok::RBracket)) {
            return Err(error(self.here(), "expected a list after `..`, as in `[x, ..xs]`").into());
        }
        self.expr()?;
        self.node(dots, NodeKind::Spread);
        Ok(true)
    }

    /// The facts of `arithmetic [..]`, `algebra [..]` and the like: a list of terms
    /// with no spread.
    pub(super) fn fact_list(&mut self) -> Result<()> {
        if let Some((dots, end)) = self.list_expr(self.mark())? {
            if matches!(self.tokens[dots as usize].tok, Tok::KwIf | Tok::KwFor) {
                let at = self.tokens[dots as usize]
                    .span
                    .to(self.tokens[end as usize - 1].span);
                return Err(error(at, "a list of facts can't have a guarded item")
                    .with_note("this list is the facts to use, one term each")
                    .into());
            }
            let at = self.tokens[dots as usize]
                .span
                .to(self.lowered_span((dots + 1, end)));
            return Err(error(at, "a list of facts can't have a `..` spread")
                .with_note("this list is the facts to use, one term each; `..` builds a list value")
                .into());
        }
        Ok(())
    }
}
