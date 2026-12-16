//! Expressions that start a line, which are blocks: statements, `let`, local
//! definitions and `let … else`.

use super::*;

impl<'t> Parser<'t> {
    /// An expression, or a block if it starts on a new line.
    pub(super) fn expr(&mut self) -> Result<()> {
        self.deeper()?;
        if let Some(token) = self.tokens.get(self.pos)
            && token.line_start
            && self.pos > 0
            && self.modes.allow != Some(self.pos)
            && !self.ends_construct(self.pos)
        {
            match self.modes.limit {
                None => return self.block(token.column, true),
                Some(limit) if token.column > limit => return self.block(token.column, true),
                // R1: a statement line at the block's column after `:=` or
                // an operator is the next statement, and the line above ran
                // out, unless it is an expression `let` (`let x := e; body`).
                Some(limit)
                    if token.column == limit
                        && self.modes.recover
                        && matches!(token.tok, Tok::KwLet | Tok::KwDef | Tok::KwTheorem)
                        && !self.line_has_semicolon(self.pos, limit) =>
                {
                    return self.ran_out("an expression");
                }
                // A line at the block's own column after a line ending in an
                // operator: it continues that line.
                Some(limit) if token.column == limit => return self.block(token.column, false),
                Some(_) => {}
            }
        }
        self.expr_inline()
    }

    /// Whether the line starting at token `start` has a `;` before the next
    /// line at or left of `limit`, in brackets or not.
    pub(super) fn line_has_semicolon(&self, start: usize, limit: u32) -> bool {
        (self.tokens[start..].iter())
            .enumerate()
            .take_while(|(k, t)| *k == 0 || !(t.line_start && t.column <= limit))
            .any(|(_, t)| t.tok == Tok::Semi)
    }

    /// Lines at `column`, each a statement, the last being the result. With
    /// `many` false, just one line.
    pub(super) fn block(&mut self, column: u32, many: bool) -> Result<()> {
        let saved = (self.modes.limit, self.modes.allow);
        // A new block's lines may be sequences, even inside a `let`'s value;
        // a line continuing the one before (`many` false) stays in it.
        let let_value = self.modes.let_value;
        if many {
            self.modes.let_value = None;
        }
        self.modes.limit = Some(column);
        let start = self.mark();
        let mut lines = 0;
        let mut last = Line::Expr;
        let block_line = self.modes.block_line;
        let result = loop {
            let before = self.pos;
            self.modes.allow = Some(self.pos);
            self.modes.block_line = many.then_some(self.pos);
            match self.statement() {
                Ok(line) => {
                    last = line;
                    lines += 1;
                }
                Err(e) => break Err(e),
            }
            // A statement that read nothing (R1 reporting a gap at a stop)
            // leaves the same line at the block's column, and reading it
            // again would report the same gap forever (SW-3285).
            if self.pos == before
                || !(many && self.starts_line_at(column))
                || self.ends_blocks()
                // A `let`'s value that starts below ends at an `else`
                // lined up with it: the `let … else`'s.
                || (let_value.is_some()
                    && (self.tokens.get(self.pos)).is_some_and(|t| t.tok == Tok::KwElse))
            {
                break Ok(());
            }
        };
        (self.modes.limit, self.modes.allow) = saved;
        self.modes.let_value = let_value;
        self.modes.block_line = block_line;
        result?;
        if lines > 1 {
            self.node(start, NodeKind::Block);
        }
        match last {
            Line::Expr => Ok(()),
            Line::Let(span) => {
                Err(error(span, "a block must end with an expression, not `let`").into())
            }
            Line::Def(span) => Err(error(
                span,
                "a block must end with an expression, not a local `def` or `theorem`",
            )
            .into()),
        }
    }

    /// Whether the next token can't start a line of a block, but ends it, and
    /// the blocks around it, for an enclosing construct: a `|` (the next arm
    /// of a definition), `where`, `:=`, `decreasing` or `unfolding` (after a
    /// type that's a block), or a `,` or closing bracket (the bracket's: a
    /// block that is an item of `[` written on the next line ends at a `]`
    /// lined up with it).
    pub(super) fn ends_blocks(&self) -> bool {
        self.tokens.get(self.pos).is_some_and(|t| {
            matches!(
                t.tok,
                Tok::Pipe
                    | Tok::KwWhere
                    | Tok::ColonEq
                    | Tok::KwDecreasing
                    | Tok::KwUnfolding
                    | Tok::Comma
                    | Tok::RParen
                    | Tok::RBracket
                    | Tok::RBrace
            )
        })
    }

    pub(super) fn statement(&mut self) -> Result<Line> {
        let start = self.mark();
        match self.peek() {
            Some(Tok::KwLet) => {
                let span = self.let_statement()?;
                // `let x := e; body` on a line is the expression `let`.
                if self.peek() == Some(&Tok::Semi) {
                    self.let_body()?;
                    self.node(start, NodeKind::LetExpr);
                    Ok(Line::Expr)
                } else if self.peek() == Some(&Tok::KwElse) {
                    self.let_else(start)?;
                    Ok(Line::Let(span))
                } else {
                    Ok(Line::Let(span))
                }
            }
            Some(Tok::KwDef | Tok::KwTheorem) => self.local_def(start),
            // `@[tailrec] def go …`: the `def` may be on the next line, at
            // the block's column.
            Some(Tok::At) => {
                let first = self.attributes()?;
                if self
                    .modes
                    .limit
                    .is_some_and(|column| self.starts_line_at(column))
                {
                    self.modes.allow = Some(self.pos);
                }
                if !matches!(self.peek(), Some(Tok::KwDef | Tok::KwTheorem)) {
                    let first = first.expect("an attribute");
                    return Err(misplaced_attributes(
                        &first,
                        "a statement that isn't a local definition",
                    )
                    .into());
                }
                self.local_def(start)
            }
            Some(Tok::KwExport) => Err(error(
                self.here(),
                "local definitions can't be exported: only top-level ones are",
            )
            .into()),
            Some(Tok::KwOpaque) => Err(error(
                self.here(),
                "local definitions can't be `opaque`: only top-level ones can",
            )
            .into()),
            _ => {
                self.expr_inline()?;
                Ok(Line::Expr)
            }
        }
    }

    /// A local `def` or `theorem`, written as at top level, but with a body.
    /// `mark` is where it starts, at its attributes if it has any.
    #[inline(never)]
    pub(super) fn local_def(&mut self, mark: u32) -> Result<Line> {
        let start = self.here();
        let definition = self.definition(start, false, false)?;
        self.node(mark, definition.kind);
        if let Some(first) = definition.unfolding {
            return Err(error(
                first,
                "a local definition can't have `unfolding`",
            )
            .with_note(
                "it unfolds what the declaration it's in unfolds: write `unfolding` on that one",
            ).into());
        }
        if !definition.body {
            // An empty result type ran out (R1), which reported the gap;
            // at the gap's own span, R6 keeps this as the same error.
            let (from, to) = definition.result;
            let at = if from == to {
                self.tokens_span(definition.result)
            } else {
                start.to(self.lowered_span(definition.result))
            };
            return Err(error(
                at,
                "a local definition needs a body: `:=` and an expression, or arms starting with `|`",
            ).into());
        }
        Ok(Line::Def(start))
    }

    /// The `else x` of a block's `let p := e else x`, whose `let` is at
    /// `start` (docs/proposals/early-exit.md §6), on the `let`'s line or
    /// an indented line after it (also lined up with a value that starts
    /// below the `let`, [`Self::block`]). A value that ends in an `if` without
    /// brackets is refused: its own `else` would be read as this one.
    pub(super) fn let_else(&mut self, start: u32) -> Result<()> {
        let ends_in_if = (self.marks.iter().rev())
            .take_while(|mark| mark.end as usize == self.pos)
            .any(|mark| mark.kind == NodeKind::If);
        if ends_in_if {
            return Err(error(
                self.here(),
                "a `let … else` whose value ends in an `if` needs brackets around the `if`",
            )
            .with_note(
                "write `let p := (if c then a else b) else x`: without them, the `if`'s own \
                 `else` reads as the `let`'s",
            )
            .into());
        }
        if self.bind_arrow(start as usize).is_some() {
            return Err(error(self.here(), "a `let p <- e` can't have an `else`")
                .with_note(
                    "`<-` already says what happens when `e` holds nothing; to choose another \
                 value, write `let p := e else x`, or a `match`",
                )
                .into());
        }
        self.bump();
        self.expr()?;
        self.node(start, NodeKind::LetElse);
        Ok(())
    }

    /// After an expression `let`'s header and value (`let x := e`): the `;`
    /// and the body, which together with them make the same tree as a block
    /// `let` followed by its rest (D1425, D1453: `in` is membership).
    #[inline(never)]
    pub(super) fn let_body(&mut self) -> Result<()> {
        if self.peek() != Some(&Tok::Semi) {
            return Err(self
                .unexpected("`;` after the value of `let`")
                .with_note(
                    "an expression `let` is written `(let x := e; body)`; `in` is membership, \
                     not a separator",
                )
                .into());
        }
        self.bump();
        let at_end = self.tokens.get(self.pos).is_none_or(|t| {
            matches!(
                t.tok,
                Tok::RParen | Tok::RBracket | Tok::RBrace | Tok::Comma
            )
        });
        if at_end {
            return Err(error(
                self.here(),
                "`let` needs a body after `;`: `(let x := e; body)`",
            )
            .into());
        }
        self.expr()
    }

    /// `let p := e`, or `let p : T := e`; the type may contain `=`. The
    /// span of its `let`.
    #[inline(never)]
    pub(super) fn let_statement(&mut self) -> Result<Span> {
        let start_index = self.pos;
        let start = self.bump().span;
        self.let_pattern()?;
        // A single lowercase name, which `let_pattern` reads as a variable.
        let var = (self.pos == start_index + 2)
            .then(|| &self.tokens[start_index + 1].tok)
            .and_then(|tok| match tok {
                Tok::Lower(name) => Some(name),
                _ => None,
            });
        // `let p <- e`: the rest of the block is a function of what `e`
        // holds (D3823, docs/proposals/direct-style-option.md).
        if self.eat_left_arrow() {
            return self.let_value(start_index, start);
        }
        let typed = self.eat(&Tok::Colon);
        if typed {
            self.expr_inline()?;
        }
        if self.peek() == Some(&Tok::Equals) {
            return Err(self.def_equals().into());
        }
        // `let f (y: Nat) …` is a local function, which a `let` can't bind:
        // point at the local `def` form (docs/syntax.md "Local definitions").
        if !typed
            && let Some(name) = var
            && self.peek() == Some(&Tok::LParen)
            && !self.is_stop(self.pos)
        {
            return Err(self
                .unexpected("`:=`")
                .with_note(format!(
                    "a `let` binds a value; for a function write a local `def {name} (y: Nat) …: \
                     T := …`, or `let {name} := (y: Nat) => …`"
                ))
                .into());
        }
        self.expect(Tok::ColonEq, "`:=`")?;
        self.let_value(start_index, start)
    }

    /// The value of the `let` whose keyword is token `start_index`, at
    /// `start`, after its `:=` or `<-`.
    pub(super) fn let_value(&mut self, start_index: usize, start: Span) -> Result<Span> {
        let outer = self.modes.let_value.replace(start_index);
        let value = self.expr();
        self.modes.let_value = outer;
        value?;
        self.node(start_index as u32, NodeKind::Let);
        Ok(start)
    }

    /// The pattern after `let`: a constructor may take arguments without
    /// brackets (`let MkPair a b := p`), running to the `:=`, `<-` or `:`
    /// (or a mistaken `=`, reported by `let_statement`).
    pub(super) fn let_pattern(&mut self) -> Result<()> {
        if self.ctor_ahead() {
            let start = self.mark();
            self.ctor_name()?;
            return self.ctor_args(start, |t| {
                matches!(
                    t,
                    Some(Tok::Equals | Tok::ColonEq | Tok::Colon | Tok::Lt | Tok::LeftArrow) | None
                )
            });
        }
        self.tuple_component_expected("a pattern or `:=`")
    }

    /// A `{` starting a line at the block's own column continues the line
    /// above when that ended in `:` or an arrow ([`Self::expr`]), so in a
    /// type it is a row, as on the arrow's line, not a record: `peek` would
    /// otherwise hide it as the start of a new statement (SW-3582, SW-3594).
    pub(super) fn allow_brace_at_block_column(&mut self) {
        if let Some(token) = self.tokens.get(self.pos)
            && token.tok == Tok::LBrace
            && token.line_start
            && self.modes.limit == Some(token.column)
            && !self.ends_construct(self.pos)
        {
            self.modes.allow = Some(self.pos);
        }
    }
}
