//! The keyword forms of proofs and conditionals: `if`, `calc`, `rewrite`,
//! `cases`, `walk` and `facts`.

use super::*;

impl<'t> Parser<'t> {
    /// `if c then a else b`, after the `if`. Its own function, so the stack
    /// frame of the parser's recursive functions stays small (the nesting
    /// limit is measured in stack).
    #[inline(never)]
    pub(super) fn if_expr(&mut self, start: u32) -> Result<()> {
        // `then` and `else` may start a line, as long as it's indented at
        // least as far as the line `if` is on (not the line its binder is
        // on, when a comment puts that on a later line).
        let indent = self.line_indent(self.pos - 1);
        let item = self.modes.item_start == Some(start as usize);
        // `if h : P then …` binds a proof; `if c then …` tests a `Bool`.
        let binder =
            if matches!(self.peek(), Some(Tok::Lower(_))) && self.peek_at(1) == Some(&Tok::Colon) {
                let name = self.lower("a name")?;
                self.bump();
                Some(name_text(name))
            } else {
                None
            };
        if item {
            let saved = self.modes.guard_start.replace(self.pos);
            let cond = self.expr();
            self.modes.guard_start = saved;
            cond?;
            if self.peek() == Some(&Tok::FatArrow) {
                if self.modes.guard_item_start == Some(start as usize) {
                    return Err(error(
                        self.here(),
                        "a guarded item's item can't be a guarded item",
                    )
                    .with_note("put both conditions in one: `[if c && d => x]`")
                    .into());
                }
                return self.guarded_item(start);
            }
        } else {
            self.expr()?;
        }
        let bool_test = self.peek() == Some(&Tok::Equals);
        let then = if item {
            "`then`, or `=>` for an item that's there only when the condition holds"
        } else {
            "`then`"
        };
        self.expect_keyword(Tok::KwThen, then, indent)
            .map_err(|e| match binder {
                Some(h) if bool_test => e
                    .with_note(format!(
                        "in `if {h}: …` the guard is already a proposition: write `if {h}: a < b \
                         then` for `a < b`, without `= True`"
                    ))
                    .into(),
                _ => e,
            })?;
        self.expr()?;
        if !item && self.at_if_line(start) {
            self.node(start, NodeKind::IfLine);
            return Ok(());
        }
        self.expect_keyword(Tok::KwElse, "`else`", indent)
            .map_err(|e| -> Box<Diagnostic> {
                // An `else` written too far left was not left out.
                let misplaced = e.message.contains("enclosing block's column");
                if item {
                    e.with_note(
                        "an item that's there only when the condition holds is written with \
                         `=>`, not `then`: `[a, if c => x, b]`",
                    )
                    .into()
                } else if misplaced {
                    e
                } else {
                    e.with_note(
                        "an `if` may leave out its `else` only as a line of a block with more \
                         lines after it, where it does its branch and carries on; anywhere \
                         else, including a block's last line, it needs its `else`",
                    )
                    .into()
                }
            })?;
        self.expr()?;
        self.node(start, NodeKind::If);
        Ok(())
    }

    /// After the `then` branch of the `if` at token `start`, with no `else`:
    /// whether it is an `if` line, the whole of a block's line with the
    /// next line of the block after it, at the block's column and not an
    /// `else` (which continues the `if` as today).
    pub(super) fn at_if_line(&self, start: u32) -> bool {
        self.modes.block_line == Some(start as usize)
            && self.peek().is_none()
            && self
                .modes
                .limit
                .is_some_and(|column| self.starts_line_at(column))
            && !matches!(self.tokens.get(self.pos).map(|t| &t.tok), Some(Tok::KwElse))
            && !self.ends_blocks()
    }

    /// The `=>` and the item of a guarded item `if c => x` or `if c => ..xs`,
    /// whose condition from the `if` at `start` was just read: a list item
    /// there only when the condition holds
    /// (docs/proposals/collection-literals.md §5.4). The item is an element
    /// or a spread, not another guarded item, and there is no `else`: the
    /// `if` expression already has one.
    pub(super) fn guarded_item(&mut self, start: u32) -> Result<()> {
        self.node(start, NodeKind::Guard);
        self.bump();
        if self.peek() == Some(&Tok::KwFor) {
            return Err(error(self.here(), "a guarded item's item can't be a `for`")
                .with_note(
                    "a condition on each element goes among the qualifiers, `[for x in xs, if c \
                     => x]`; for the whole of them only when `c` holds, spread the \
                     comprehension: `if c => ..[for x in xs => x]`",
                )
                .into());
        }
        let saved = (self.modes.item_start, self.modes.guard_item_start);
        self.modes.item_start = Some(self.pos);
        self.modes.guard_item_start = Some(self.pos);
        let item = self.element_or_spread();
        (self.modes.item_start, self.modes.guard_item_start) = saved;
        item?;
        self.node(start, NodeKind::GuardedItem);
        Ok(())
    }

    /// `calc e0` and its steps, one per line: `_ = e1 := proof`, `_ <= e2`
    /// (no proof: closed by computation). The steps line up, and are
    /// indented past the line `calc` is on.
    #[inline(never)]
    pub(super) fn calc_expr(&mut self, start: u32) -> Result<()> {
        let indent = self.line_indent(self.pos - 1);
        self.modes.calc_depth += 1;
        let result = self.calc_body(start, indent);
        self.modes.calc_depth -= 1;
        result
    }

    /// A `calc` expression: above the relations, so `a || b`, `a && b` and
    /// `xs |> f` need no parentheses.
    pub(super) fn calc_operand(&mut self) -> Result<()> {
        let start = self.mark();
        self.range_expr()?;
        if self.at_pipe() {
            self.pipe_chain(start)?;
        }
        if matches!(self.peek(), Some(Tok::AndAnd | Tok::OrOr)) {
            self.logic_chain(start)?;
        }
        Ok(())
    }

    #[inline(never)]
    pub(super) fn calc_body(&mut self, start: u32, indent: u32) -> Result<()> {
        self.calc_operand()?;
        if matches!(
            self.peek(),
            Some(Tok::Equals | Tok::Le | Tok::Lt | Tok::Gt | Tok::Ge | Tok::NotEq | Tok::EqEq)
        ) {
            return Err(error(
                self.here(),
                "`calc` starts with one expression; each relation goes on a line of its own",
            )
            .with_note("write `calc a` and then, indented below it, `_ = b := proof`")
            .into());
        }
        let mut last = None;
        let mut column = None;
        // Whether any step is `<`/`<=` (`ascending`) or `>`/`>=` (`descending`).
        let mut ascending = false;
        let mut descending = false;
        while let Some(token) = self.tokens.get(self.pos)
            && token.tok == Tok::Underscore
            && token.line_start
            && token.column > indent
            && self.modes.limit.is_none_or(|limit| token.column > limit)
        {
            match column {
                None => column = Some(token.column),
                Some(c) if c != token.column => {
                    return Err(error(
                        token.span,
                        "this step isn't lined up with the steps above it",
                    )
                    .into());
                }
                Some(_) => {}
            }
            let underscore = self.mark();
            self.bump();
            match self.peek() {
                Some(Tok::Le | Tok::Lt) => ascending = true,
                Some(Tok::Ge | Tok::Gt) => descending = true,
                Some(Tok::Equals | Tok::Iff) => {}
                Some(Tok::NotEq | Tok::EqEq) => {
                    return Err(error(
                        self.here(),
                        "a `calc` step is `=`, `<=`, `<`, `>=`, `>` or `<->`: other relations \
                         can't be chained",
                    )
                    .into());
                }
                _ => {
                    return Err(self
                        .unexpected("`=`, `<=`, `<`, `>=`, `>` or `<->` after `_`")
                        .into());
                }
            }
            self.bump();
            self.calc_operand()?;
            if self.eat(&Tok::ColonEq) {
                self.expr()?;
            }
            last = Some(self.prev_span());
            self.node(underscore, NodeKind::CalcStep);
        }
        let Some(last) = last else {
            return Err(self
                .unexpected("a step `_ = e` on the next line, indented past `calc`")
                .with_note("a `calc` needs at least one step")
                .into());
        };
        self.node(start, NodeKind::Calc);
        if descending && ascending {
            return Err(Diagnostic::error(
                "E-CALC-RELATION",
                "a `calc` chain goes one way: `<` and `<=` can't be mixed with `>` and `>=`",
            )
            .with_label(
                self.tokens[start as usize].span.to(last),
                "this chain has steps in both directions",
            )
            .with_note(
                "write the steps all with `<`/`<=` or all with `>`/`>=` (`=` goes with either)",
            )
            .into());
        }
        Ok(())
    }

    /// `rewrite p, <- q at h then t`, after `rewrite`: rules separated by
    /// commas, each optionally `<-`, then (optionally) `at` and the target,
    /// then (optionally) `then` and the body. `at` and `then` are only
    /// special where a rule could end: outside brackets, inside a rule (and
    /// `then` inside the target).
    #[inline(never)]
    pub(super) fn rewrite_expr(&mut self, start: u32) -> Result<()> {
        let saved = (self.modes.rewrite_rule.take(), self.modes.rewrite_at);
        let result = self.rewrite_body(start);
        (self.modes.rewrite_rule, self.modes.rewrite_at) = saved;
        result
    }

    #[inline(never)]
    pub(super) fn rewrite_body(&mut self, start: u32) -> Result<()> {
        let column = self.tokens[self.pos - 1].column;
        // `rewrite repeatedly [r1, r2]`: `repeatedly` is a word only here,
        // before a `[`, so a rule called `repeatedly` still reads as one.
        if matches!(self.peek(), Some(Tok::Lower(w)) if w == "repeatedly")
            && self.peek_at(1) == Some(&Tok::LBracket)
        {
            self.bump();
            self.repeated_rules()?;
            self.rewrite_target()?;
            return self.rewrite_then(start, column);
        }
        loop {
            let rule_start = self.mark();
            self.eat_left_arrow();
            self.modes.rewrite_rule = Some(self.pos);
            self.modes.rewrite_at = true;
            let proof = self.append_expr();
            self.modes.rewrite_rule = None;
            proof?;
            self.node(rule_start, NodeKind::RewriteRule);
            if !self.eat(&Tok::Comma) {
                break;
            }
        }
        self.rewrite_target()?;
        self.rewrite_then(start, column)
    }

    /// A `rewrite`'s optional `at` and target, after its rules.
    pub(super) fn rewrite_target(&mut self) -> Result<()> {
        if matches!(self.peek(), Some(Tok::Lower(x)) if x == "at") {
            let at = self.bump().span;
            if self
                .peek()
                .is_none_or(|t| matches!(t, Tok::KwThen | Tok::KwIn))
                || self.is_stop(self.pos)
            {
                return Err(rewrite_at_without_target(at).into());
            }
            // `rewrite f at, h`: no hypothesis starts with a comma or a
            // closing bracket, so this `at` was meant as a variable.
            if matches!(
                self.peek(),
                Some(Tok::Comma | Tok::RParen | Tok::RBracket | Tok::RBrace)
            ) {
                return Err(rewrite_at_as_name(at).into());
            }
            self.modes.rewrite_rule = Some(self.pos);
            self.modes.rewrite_at = false;
            let target = self.append_expr();
            self.modes.rewrite_rule = None;
            target?;
            // `rewrite f at b, h`: the target ends the rules, so a comma
            // after it means the `at` was a rule's argument. Inside brackets
            // the comma may be the enclosing tuple's or list's.
            if self.peek() == Some(&Tok::Comma)
                && !self.is_stop(self.pos)
                && self.depth_before[self.pos] == 0
            {
                return Err(rewrite_rule_after_target(at, self.here()).into());
            }
        }
        Ok(())
    }

    /// The rules of `rewrite repeatedly [r1, <- r2]`, from the `[`: each a
    /// rule as in `rewrite`, `<-` allowed, in a `RewriteRules` node.
    pub(super) fn repeated_rules(&mut self) -> Result<()> {
        let open = self.mark();
        self.bump();
        if self.peek() == Some(&Tok::RBracket) {
            return Err(error(
                self.here(),
                "`rewrite repeatedly` needs at least one rule between its brackets",
            )
            .into());
        }
        loop {
            let rule_start = self.mark();
            self.eat_left_arrow();
            self.expr()?;
            self.node(rule_start, NodeKind::RewriteRule);
            if !self.eat(&Tok::Comma) || self.peek() == Some(&Tok::RBracket) {
                break;
            }
        }
        self.close_bracket(open, Tok::RBracket, "`,` or `]`", NodeKind::RewriteRules)
    }

    /// A `rewrite`'s optional `then t`, after its rules (and target).
    pub(super) fn rewrite_then(&mut self, start: u32, column: u32) -> Result<()> {
        // `then` may also start a line of its own, at the `rewrite`'s column
        // or right of it, where the enclosing block's column would end the
        // expression: no statement starts with `then`.
        let own_line = |tok: Tok| {
            self.tokens
                .get(self.pos)
                .is_some_and(|t| t.tok == tok && t.line_start && t.column >= column)
        };
        if self.peek() == Some(&Tok::KwIn) || own_line(Tok::KwIn) {
            return Err(old_in(self.tokens[self.pos].span, "rewrite").into());
        }
        if self.peek() == Some(&Tok::KwThen) || own_line(Tok::KwThen) {
            self.bump();
            self.then_body()?;
        }
        self.node(start, NodeKind::Rewrite);
        Ok(())
    }

    /// The body after a `then` that ends its line: the lines that follow it
    /// at the enclosing block's own column are the body (a block of its
    /// own), not new statements of the block, since a `rewrite … then` with
    /// nothing after it can't be a statement of its own. Otherwise an
    /// ordinary expression (SW-3733).
    pub(super) fn then_body(&mut self) -> Result<()> {
        if let Some(token) = self.tokens.get(self.pos)
            && token.line_start
            && self.pos > 0
            && self.modes.allow != Some(self.pos)
            && !self.ends_construct(self.pos)
            && self.modes.limit == Some(token.column)
        {
            return self.block(token.column, true);
        }
        self.expr()
    }

    /// `cases`, `cases then t`, `cases x, y` or `cases x, y then t`, after
    /// the `cases` (docs/proposals/simp.md §5.1; SW-4474). As for `rewrite`,
    /// the body runs to the end of the expression. The values to split are
    /// names, the first on the keyword's line: a name starting the next
    /// line is a new statement or declaration, and `f cases x` (an
    /// argument) is `cases` and `x`, as it always was. A name followed by
    /// `=`, `:=`, `=>` or `:` starts the next field, binder or item, not a
    /// value to split: `{ left = a => cases a, right = b => cases b }`.
    pub(super) fn cases_expr(&mut self, start: u32) -> Result<()> {
        if self.peek() == Some(&Tok::KwIn) {
            return Err(old_in(self.tokens[self.pos].span, "cases").into());
        }
        let named = matches!(self.peek(), Some(Tok::Lower(_))) && !self.tokens[self.pos].line_start;
        if named {
            self.bump();
            while self.peek() == Some(&Tok::Comma)
                && matches!(self.peek_at(1), Some(Tok::Lower(_)))
                && !matches!(
                    self.peek_at(2),
                    Some(Tok::Equals | Tok::ColonEq | Tok::FatArrow | Tok::Colon)
                )
            {
                self.bump();
                self.bump();
            }
        }
        if self.peek() != Some(&Tok::KwThen) {
            if named {
                self.node(start, NodeKind::Cases);
            }
            return Ok(());
        }
        self.bump();
        self.then_body()?;
        self.node(start, NodeKind::Cases);
        Ok(())
    }

    /// `byWalking [items] then t`, at the word (docs/syntax.md,
    /// "byWalking"): the items are a list's (`[]` too), and the body, as
    /// for `rewrite`, runs to the end of the expression. The word is
    /// reserved, as `calc` is: no name can be `byWalking`.
    #[inline(never)]
    pub(super) fn walk_expr(&mut self, start: u32) -> Result<()> {
        let column = self.tokens[self.pos].column;
        self.bump();
        if self.peek() != Some(&Tok::LBracket) {
            return Err(self.unexpected("`[`, the facts to walk with").into());
        }
        self.fact_list()?;
        let own_line = self
            .tokens
            .get(self.pos)
            .is_some_and(|t| t.tok == Tok::KwThen && t.line_start && t.column >= column);
        if self.peek() == Some(&Tok::KwThen) || own_line {
            self.bump();
            self.then_body()?;
        }
        self.node(start, NodeKind::Walk);
        Ok(())
    }

    /// `byFacts [items] then t`, at the word (docs/syntax.md, "byFacts"):
    /// as a walk, but the list is optional. Reserved, as `byWalking` is.
    #[inline(never)]
    pub(super) fn facts_expr(&mut self, start: u32) -> Result<()> {
        let column = self.tokens[self.pos].column;
        self.bump();
        if self.peek() == Some(&Tok::LBracket) {
            self.fact_list()?;
        }
        let own_line = self
            .tokens
            .get(self.pos)
            .is_some_and(|t| t.tok == Tok::KwThen && t.line_start && t.column >= column);
        if self.peek() == Some(&Tok::KwThen) || own_line {
            self.bump();
            self.then_body()?;
        }
        self.node(start, NodeKind::Facts);
        Ok(())
    }
}
