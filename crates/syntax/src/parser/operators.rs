//! Binary operators from logic chains down to unary: pipes, comparisons,
//! membership, ranges, set operations, arithmetic and composition.

use super::*;

impl<'t> Parser<'t> {
    /// `a && b` and `a || b`: binding more loosely than comparisons, `&&`
    /// tighter than `||`, both grouping to the right, so `a || b && c || d`
    /// is `a || ((b && c) || d)`. The first operand, from token `start`, has
    /// been read. The operands are read in a loop, so a chain costs one
    /// stack frame, not one per operator, and its `Binary` nodes are marked
    /// as they finish: a conjunction's at the `||` after it or at the end,
    /// inner first, then the disjunctions', inner first. Every expression is
    /// parsed by the caller, and this is only entered at a `&&` or `||`, out
    /// of line, so the frames nested expressions pile up (and so how deeply
    /// they can nest) stay as they were: the `check-nested-parens` benchmark
    /// fails otherwise.
    #[inline(never)]
    pub(super) fn logic_chain(&mut self, start: u32) -> Result<()> {
        // Where each disjunct starts, and each operand of the last.
        let mut disjuncts = vec![start];
        let mut operands = vec![start];
        while let Some(Tok::AndAnd | Tok::OrOr) = self.peek() {
            let or = self.peek() == Some(&Tok::OrOr);
            if or {
                self.mark_right_nested(&operands);
                operands.clear();
            }
            self.bump();
            operands.push(self.mark());
            if or {
                disjuncts.push(self.mark());
            }
            // `p && exists (x: T) => q`: the `exists` takes the rest, as
            // does a `forall`.
            if self.at_quantifier() {
                self.quantifier()?;
            } else {
                self.cmp_expr()?;
            }
        }
        self.mark_right_nested(&operands);
        self.mark_right_nested(&disjuncts);
        Ok(())
    }

    /// The `Binary` nodes of operands from tokens `starts` that end here,
    /// grouped to the right: one from each start but the last, the last
    /// start's first, since it finishes first.
    pub(super) fn mark_right_nested(&mut self, starts: &[u32]) {
        for &start in starts[..starts.len() - 1].iter().rev() {
            self.node(start, NodeKind::Binary);
        }
    }

    /// Whether a `|>` comes next: on this line, or starting a line (which a
    /// block would otherwise end the statement at, as with `then`; how far
    /// left it may start is checked by `pipe_chain`).
    #[inline(never)]
    pub(super) fn at_pipe(&self) -> bool {
        self.tokens
            .get(self.pos)
            .is_some_and(|t| t.tok == Tok::PipeGt && (!self.is_stop(self.pos) || t.line_start))
    }

    /// `x |> f a |> g`, after `x`, which starts at token `start`: tighter
    /// than comparisons, `in`, `&&` and `||`,
    /// looser than `++`, grouping to the left, so a pipeline reads top to
    /// bottom and `xs |> List.sum == 6` compares the sum. A line may start
    /// with `|>` to continue the expression, if it's indented at least as
    /// far as the line the expression starts on. The right side is an
    /// operand at the level of `++` (an application, usually), or a lambda,
    /// whose body takes the rest of the expression: `x |> y => f y |> g` is
    /// `x |> y => (f y |> g)`, which means the same as
    /// `(x |> y => f y) |> g`. Out of line and in a loop, as `logic_chain`
    /// is.
    #[inline(never)]
    pub(super) fn pipe_chain(&mut self, start: u32) -> Result<()> {
        let indent = self.line_indent(self.written_start(start));
        loop {
            let continues = match self.tokens.get(self.pos) {
                Some(t) if t.tok == Tok::PipeGt => {
                    !self.is_stop(self.pos) || (t.line_start && t.column >= indent)
                }
                _ => false,
            };
            if !continues {
                break;
            }
            self.bump();
            let operand = self.mark();
            if self.lambda_ahead()? {
                self.lambda(operand, NodeKind::Lambda)?;
            } else {
                // A method section takes the operand it starts, as it
                // takes an expression (`expr_inline`).
                let section = self.peek() == Some(&Tok::Dot);
                if section {
                    self.modes.section_head = Some(self.pos);
                }
                self.append_expr()?;
                if section && self.modes.section_closed != Some(operand as usize) {
                    self.node(operand, NodeKind::Section);
                }
            }
            self.node(start, NodeKind::Pipe);
        }
        Ok(())
    }

    /// The token where the compiler's tree's span of the operand from token
    /// `start` to the last token read starts: its first token, or inside
    /// brackets it starts with (`(f x) |> g`'s operand is `f x`). Only which
    /// line it is on matters: when the brackets before it don't start a
    /// line, that of `start`.
    pub(super) fn written_start(&self, start: u32) -> usize {
        let mut i = start as usize;
        while self.tokens[i].tok == Tok::LParen && i + 1 < self.pos {
            i += 1;
            if self.tokens[i].line_start {
                let span = self.lowered_span((start, self.pos as u32));
                return self.tokens.partition_point(|t| t.span.start < span.start);
            }
        }
        start as usize
    }

    /// A `match` starting an expression, then a pipeline it feeds: a `|>`
    /// line left of the last alternative's line (which would otherwise
    /// take it), but at least as far right as the `match`'s line.
    #[inline(never)]
    pub(super) fn match_piped(&mut self, start: u32) -> Result<()> {
        self.match_expr(start)?;
        if self.at_pipe() {
            self.pipe_chain(start)?;
        }
        Ok(())
    }

    /// `a = b`, `a != b`, `a == b`, `a < b`, `a <= b`, `a > b`, `a >= b`: not
    /// associative, except that `<`/`<=` chain together, as do `>`/`>=`
    /// (`lo <= x < hi`). Each operand may be a pipeline.
    pub(super) fn cmp_expr(&mut self) -> Result<()> {
        let lhs_start = self.pos;
        self.range_expr()?;
        if self.at_pipe() {
            self.pipe_chain(lhs_start as u32)?;
        }
        if matches!(self.peek(), Some(Tok::KwIn | Tok::NotIn)) {
            return self.membership(lhs_start);
        }
        // `!a` is a `Bool` or a proposition, never a collection; a pipeline
        // after it could be one.
        if matches!(self.peek(), Some(Tok::Subset | Tok::Superset))
            && self.tokens[lhs_start].tok == Tok::Bang
            && self.tokens[lhs_start..self.pos]
                .iter()
                .all(|t| t.tok != Tok::PipeGt)
        {
            return Err(self.negated_subset_error(lhs_start));
        }
        let descending = match self.peek() {
            Some(Tok::Equals | Tok::NotEq | Tok::EqEq | Tok::Lt | Tok::Le) => false,
            Some(Tok::Subset | Tok::Superset) => false,
            Some(Tok::Gt | Tok::Ge) => true,
            _ => return Ok(()),
        };
        let first_tok = self.peek();
        let first_op = self.mark();
        self.bump();
        // `a = if c then x else y`: the `if` on the right runs to the end of
        // the expression, as it does anywhere else.
        if self.peek() == Some(&Tok::KwIf) {
            let start = self.mark();
            self.bump();
            self.if_expr(start)?;
            self.node(lhs_start as u32, NodeKind::Binary);
            return Ok(());
        }
        let second = self.mark();
        self.range_expr()?;
        if self.at_pipe() {
            self.pipe_chain(second)?;
        }
        if !matches!(
            self.peek(),
            Some(
                Tok::Equals
                    | Tok::NotEq
                    | Tok::EqEq
                    | Tok::Lt
                    | Tok::Le
                    | Tok::Gt
                    | Tok::Ge
                    | Tok::KwIn
                    | Tok::NotIn
                    | Tok::Subset
                    | Tok::Superset
            )
        ) {
            self.node(lhs_start as u32, NodeKind::Binary);
            return Ok(());
        }
        if matches!(first_tok, Some(Tok::Subset | Tok::Superset))
            || matches!(self.peek(), Some(Tok::Subset | Tok::Superset))
        {
            return Err(self.subset_chain_error(first_op));
        }
        let equality = matches!(first_tok, Some(Tok::Equals | Tok::NotEq | Tok::EqEq));
        self.comparison_chain(lhs_start as u32, first_op, second, equality, descending)
    }

    /// The rest of `a <= b < c …`, after `a <= b`, where `a` starts at
    /// token `first_start`, its operator is token `first_op` and `b` starts
    /// at `second` (SW-1339, D2386).
    /// `equality` if the first operator is `=`, `!=` or `==`, which can't
    /// start a chain; `descending` if it is `>` or `>=`.
    #[inline(never)]
    pub(super) fn comparison_chain(
        &mut self,
        first_start: u32,
        first_op: u32,
        second: u32,
        equality: bool,
        descending: bool,
    ) -> Result<()> {
        let first_symbol = written(Some(&self.tokens[first_op as usize].tok));
        if equality {
            let next = written(self.peek());
            return Err(chain_error(
                (
                    self.tokens[first_op as usize].span,
                    "this comparison can't start a chain",
                ),
                (self.here(), "so this one can't follow it"),
                format!("`{first_symbol}` can't be part of a chain of comparisons"),
                format!(
                    "for now only `<` and `<=`, or `>` and `>=`, chain; write the comparisons \
                     separately, joined with `&&`: `a {first_symbol} b && b {next} c`"
                ),
            ));
        }
        // Each operand's tokens, for messages.
        let mut operands = vec![(first_start, first_op), (second, self.mark())];
        let mut last_symbol = first_symbol;
        loop {
            let symbol = written(self.peek());
            let flip = match self.peek() {
                Some(Tok::Lt | Tok::Le) => false,
                Some(Tok::Gt | Tok::Ge) => true,
                Some(Tok::Equals | Tok::EqEq) if matches!(self.peek_at(1), Some(Tok::Upper(b)) if b == "True" || b == "False") =>
                {
                    let (a, b) = (
                        self.operand_text(operands[0], "a"),
                        self.operand_text(operands[1], "b"),
                    );
                    return Err(chain_error(
                        (self.lowered_span(operands[0]), "this comparison"),
                        (self.here(), "isn't compared with a Bool"),
                        format!("`{symbol}` can't be part of a chain of comparisons"),
                        format!(
                            "a comparison is already a proposition (and decided where a `Bool` \
                             is wanted): write `{a} {last_symbol} {b}` for it, without `= True`, \
                             and `¬({a} {last_symbol} {b})` without `= False`"
                        ),
                    ));
                }
                Some(Tok::Equals | Tok::EqEq) => {
                    return Err(chain_error(
                        (self.lowered_span(operands[0]), "the chain starts here"),
                        (self.here(), "this operator can't continue it"),
                        format!("`{symbol}` can't be part of a chain of comparisons"),
                        format!(
                            "for now only `<` and `<=`, or `>` and `>=`, chain; write the \
                             comparisons separately, joined with `&&`: `a {last_symbol} b && b \
                             {symbol} c`"
                        ),
                    ));
                }
                Some(Tok::NotEq) => {
                    return Err(chain_error(
                        (self.lowered_span(operands[0]), "the chain starts here"),
                        (self.here(), "this operator can't continue it"),
                        "`!=` can't be part of a chain of comparisons".into(),
                        "`a != b != c` would not mean that all three differ; write the \
                         comparisons separately, joined with `&&`: `a != b && b != c`",
                    ));
                }
                Some(Tok::Subset | Tok::Superset) => {
                    return Err(self.subset_chain_error(first_op));
                }
                Some(Tok::KwIn | Tok::NotIn) => {
                    return Err(chain_error(
                        (self.lowered_span(operands[0]), "the chain starts here"),
                        (self.here(), "this operator can't continue it"),
                        "`in` can't be part of a chain of comparisons".into(),
                        "write the comparison and the membership test separately, joined \
                         with `&&`: `a <= x && x in xs`",
                    ));
                }
                _ => break,
            };
            if flip != descending {
                let n = operands.len();
                let (before, left) = if n == 2 {
                    (
                        self.operand_text(operands[0], "a"),
                        self.operand_text(operands[1], "b"),
                    )
                } else {
                    (
                        self.operand_text(operands[n - 2], "a"),
                        self.operand_text(operands[n - 1], "b"),
                    )
                };
                let right = "c";
                return Err(chain_error(
                    (self.lowered_span(operands[0]), "the chain starts here"),
                    (self.here(), "this operator can't continue it"),
                    "a chain of comparisons goes one way: `<` and `<=` can't be mixed with \
                     `>` and `>=`"
                        .into(),
                    format!(
                        "write the comparisons separately, joined with `&&`: `{before} \
                         {last_symbol} {left} && {left} {symbol} {right}`, or turn the \
                         later ones round"
                    ),
                ));
            }
            last_symbol = symbol;
            self.bump();
            let operand = self.mark();
            self.range_expr()?;
            if self.at_pipe() {
                self.pipe_chain(operand)?;
            }
            operands.push((operand, self.mark()));
        }
        self.node(first_start, NodeKind::Chain);
        Ok(())
    }

    /// The error for `⊆` or `⊇` next to another comparison, `a ⊆ b ⊆ c` or
    /// `a ⊆ b = c`: the first operator is token `first_op` and the second
    /// is the next token.
    #[cold]
    #[inline(never)]
    pub(super) fn subset_chain_error(&self, first_op: u32) -> Box<Diagnostic> {
        let first = &self.tokens[first_op as usize];
        let (first_symbol, second_symbol) = (
            self.spelled(first),
            self.tokens
                .get(self.pos)
                .map_or_else(String::new, |t| self.spelled(t)),
        );
        let subset = if matches!(first.tok, Tok::Subset | Tok::Superset) {
            first_symbol.clone()
        } else {
            second_symbol.clone()
        };
        chain_error(
            (first.span, "this comparison"),
            (self.here(), "can't be followed by this one"),
            format!("{subset} can't be part of a chain of comparisons"),
            format!(
                "write the two separately, joined with `∧`: `a {} b ∧ b {} c`",
                first_symbol.trim_matches('`'),
                second_symbol.trim_matches('`')
            ),
        )
    }

    /// The operand in tokens `range` as a suggestion writes it: a name or a
    /// number as written, otherwise the placeholder `fallback`.
    #[cold]
    #[inline(never)]
    pub(super) fn operand_text(&self, range: (u32, u32), fallback: &str) -> String {
        match self.lowered(range, false) {
            Some(Lowered::Expr(expr)) => match &expr {
                Expr::Var(name) => name.text.clone(),
                Expr::Num(n, _) => n.to_string(),
                _ => fallback.to_string(),
            },
            _ => fallback.to_string(),
        }
    }

    /// `x in c` or `x !in c`, after `x` (which starts at token `lhs_start`):
    /// at the level of `=`, not associative (D1201). `x !in c` is `!(x in c)`.
    #[inline(never)]
    pub(super) fn membership(&mut self, lhs_start: usize) -> Result<()> {
        let op_token = self.mark();
        let op = self.bump().span;
        // `!x in xs` is `(!x) in xs`, since `!` binds tighter: almost
        // certainly not what was meant.
        if self.tokens[lhs_start].tok == Tok::Bang {
            let bang = self.tokens[lhs_start].span;
            return Err(Diagnostic::error(
                "E-PARSE",
                "`!` here applies to the element, not to the membership test",
            )
            .with_label(bang, "this `!` binds tighter than `in`")
            .with_label(
                op,
                "so this tests whether the negated element is in the collection",
            )
            .with_note(
                "for \"not in\", write `x !in xs`; if the element really is negated, bracket \
                 it: `(!x) in xs`",
            )
            .into());
        }
        let right = self.mark();
        self.range_expr()?;
        if self.at_pipe() {
            self.pipe_chain(right)?;
        }
        // `=` is left out: after a type it is more often a mistaken `:=`.
        match self.peek() {
            Some(Tok::Subset | Tok::Superset) => {
                return Err(self.subset_chain_error(op_token));
            }
            Some(
                Tok::NotEq
                | Tok::EqEq
                | Tok::Lt
                | Tok::Le
                | Tok::Gt
                | Tok::Ge
                | Tok::KwIn
                | Tok::NotIn,
            ) => return Err(self.membership_chain_error(op_token)),
            _ => {}
        }
        self.node(lhs_start as u32, NodeKind::Membership);
        Ok(())
    }

    /// The error for a comparison after `x in c`, whose operator is token
    /// `first_op`; the next token is the second one.
    #[cold]
    #[inline(never)]
    fn membership_chain_error(&self, first_op: u32) -> Box<Diagnostic> {
        chain_error(
            (self.tokens[first_op as usize].span, "this membership test"),
            (self.here(), "can't be followed by this one"),
            "`in` can't be part of a chain of comparisons".into(),
            "write the membership test and the comparison separately, joined with `∧`: \
             `x ∈ xs ∧ x < n`",
        )
    }

    /// `E-PARSE` for `!xs ⊆ ys`, whose `!` (or `¬`) is token `lhs_start`: it
    /// applies to the left side alone, which is then no collection.
    #[cold]
    #[inline(never)]
    fn negated_subset_error(&self, lhs_start: usize) -> Box<Diagnostic> {
        let bang = &self.tokens[lhs_start];
        let not = self.spelled(bang);
        let not = not.trim_matches('`');
        let symbol = self
            .tokens
            .get(self.pos)
            .map_or_else(String::new, |t| self.spelled(t));
        let symbol = symbol.trim_matches('`');
        Box::new(
            Diagnostic::error(
                "E-PARSE",
                format!("`{not}` here applies to the left side, not to the `{symbol}` test"),
            )
            .with_label(
                bang.span,
                format!("this `{not}` binds tighter than `{symbol}`"),
            )
            .with_label(self.here(), "so this compares the negated left side")
            .with_note(format!(
                "to negate the whole test, bracket it: `{not}(a {symbol} b)`"
            )),
        )
    }

    /// `a ..< b`, `a ..= b`: a range, not associative, binding more loosely
    /// than `++` and more tightly than the comparisons and `|>`, so
    /// `0 ..< xs.length` and `x in 0 ..< n |> f` read as they look
    /// (docs/proposals/ranges.md §11).
    pub(super) fn range_expr(&mut self) -> Result<()> {
        let start = self.mark();
        self.append_expr()?;
        match self.peek() {
            Some(Tok::DotDotLt | Tok::DotDotEq) => {}
            Some(Tok::DotDot) => return Err(self.bare_range().into()),
            _ => return Ok(()),
        }
        let first = self.bump().span;
        self.append_expr()?;
        self.node(start, NodeKind::Range);
        if let Some(Tok::DotDotLt | Tok::DotDotEq) = self.peek() {
            return Err(error(self.here(), "ranges don't chain")
                .with_label(first, "this range already has both ends")
                .with_note(
                    "`a ..< b ..< c` has no meaning; to join two ranges, write \
                     `[..a ..< b, ..c ..< d]`",
                )
                .into());
        }
        Ok(())
    }

    /// `E-PARSE` for `a .. b` or `a..b`: the forms of a range are `..<` and
    /// `..=`, and a spread is `..xs` after a comma.
    pub(super) fn bare_range(&self) -> Diagnostic {
        let mut d = error(
            self.here(),
            "a range is `a ..< b` (up to, not including, `b`) or `a ..= b` (through `b`)",
        )
        .with_label(self.here(), "write `..<` or `..=` here");
        if self.modes.in_list {
            d = d.with_note(
                "inside brackets, a spread is `[2, ..n]` (with a comma), and a range needs no \
                 brackets: `2 ..< n` is already a list",
            );
        }
        d
    }

    /// `++`: right-associative, binding more loosely than `+`, so
    /// `"n = " ++ natToText (n + 1)` and `a ++ b ++ c` mean what they look like.
    pub(super) fn append_expr(&mut self) -> Result<()> {
        self.deeper()?;
        let start = self.mark();
        self.union_expr()?;
        if self.peek() != Some(&Tok::PlusPlus) {
            return Ok(());
        }
        self.bump();
        self.append_expr()?;
        self.node(start, NodeKind::Binary);
        Ok(())
    }

    /// `∪`: left-associative, binding more tightly than `++` and more
    /// loosely than `∩` and `+`, so `x ∈ a ∪ b ∩ c` is `x ∈ (a ∪ (b ∩ c))`
    /// and `s.insert x ∪ t` reads as it looks (D3931).
    pub(super) fn union_expr(&mut self) -> Result<()> {
        let start = self.mark();
        self.intersect_expr()?;
        while self.peek() == Some(&Tok::Union) {
            self.bump();
            self.intersect_expr()?;
            self.node(start, NodeKind::Binary);
        }
        Ok(())
    }

    /// `∩`: left-associative, between `∪` and `+`, as `&&` binds more
    /// tightly than `||`.
    pub(super) fn intersect_expr(&mut self) -> Result<()> {
        let start = self.mark();
        self.add_expr()?;
        while self.peek() == Some(&Tok::Intersect) {
            self.bump();
            self.add_expr()?;
            self.node(start, NodeKind::Binary);
        }
        Ok(())
    }

    /// `+`, `-`: left-associative.
    pub(super) fn add_expr(&mut self) -> Result<()> {
        let start = self.mark();
        self.mul_expr()?;
        while matches!(self.peek(), Some(Tok::Plus | Tok::Minus)) {
            self.bump();
            self.mul_expr()?;
            self.node(start, NodeKind::Binary);
        }
        Ok(())
    }

    /// `*`, `/`, `%`: left-associative, binding tighter than `+`. Each
    /// operand may be a composition, `g ∘ f`, which binds tighter still.
    pub(super) fn mul_expr(&mut self) -> Result<()> {
        let start = self.mark();
        self.unary()?;
        if matches!(self.peek(), Some(Tok::Compose | Tok::ComposeForward)) {
            self.compose_chain(start)?;
        }
        while matches!(self.peek(), Some(Tok::Star | Tok::Slash | Tok::Percent)) {
            self.bump();
            let operand = self.mark();
            self.unary()?;
            if matches!(self.peek(), Some(Tok::Compose | Tok::ComposeForward)) {
                self.compose_chain(operand)?;
            }
            self.node(start, NodeKind::Binary);
        }
        Ok(())
    }

    /// `h ∘ g ∘ f` (or `<<`), grouping to the right, or `f >> g >> h`,
    /// grouping to the left, after the first operand, from token `start`:
    /// tighter than `*`, looser than a prefix `!` or `-` and application,
    /// so `g ∘ f x` is `g ∘ (f x)` and `!p ∘ q` is `(!p) ∘ q`. Both
    /// groupings give the same term, `h ∘ (g ∘ f)`; mixing the two
    /// directions needs brackets. A method section that starts the chain
    /// stops before the operator, so `.name ∘ parse` composes the section:
    /// the operands are functions (docs/proposals/composition.md §3.2). Out
    /// of line, as `logic_chain` is, so the frames of other expressions
    /// stay as they were.
    #[inline(never)]
    pub(super) fn compose_chain(&mut self, start: u32) -> Result<()> {
        if self.modes.section_head == Some(start as usize) {
            self.node(start, NodeKind::Section);
            self.modes.section_closed = Some(start as usize);
        }
        let first = self.tokens[self.pos].tok.clone();
        let first_op = self.here();
        let mut operands = vec![start];
        while let Some(tok @ (Tok::Compose | Tok::ComposeForward)) = self.peek() {
            if *tok != first {
                return Err(mixed_composition(first_op, first == Tok::Compose, self.here()).into());
            }
            self.bump();
            let operand = self.mark();
            self.unary()?;
            if first == Tok::ComposeForward {
                self.node(start, NodeKind::Binary);
            } else {
                operands.push(operand);
            }
        }
        if first == Tok::Compose {
            self.mark_right_nested(&operands);
        }
        Ok(())
    }

    /// A prefix minus or `!` (which may repeat), tighter than `*` and looser
    /// than application and dots: `-x.abs` is `-(x.abs)`, `-f x` is `-(f x)`,
    /// `!xs.isEmpty` is `!(xs.isEmpty)`. A `¬` (or `!`) may be followed by
    /// a quantifier, which extends to the right as far as it can.
    pub(super) fn unary(&mut self) -> Result<()> {
        // A `match` as an operand: `1 + match n with | …`. Its last
        // alternative's body takes whatever follows.
        let start = self.mark();
        if self.peek() == Some(&Tok::KwMatch) {
            self.bump();
            return self.match_expr(start);
        }
        if self.matches_bar_ahead() {
            self.bump();
            return self.clause_lambda(start, MatchKind::ClauseMatches);
        }
        // A negative numeral is one atom (D1474): `-1.abs` is `(-1).abs`.
        if self.peek() == Some(&Tok::Minus) && negative_numeral(self.tokens, self.pos) {
            return self.app();
        }
        if let Some(tok @ (Tok::Minus | Tok::Bang)) = self.peek() {
            let bang = *tok == Tok::Bang;
            self.deeper()?;
            self.bump();
            // `¬∀ x => P x ∧ Q x` is `¬(∀ x => P x ∧ Q x)`: the quantifier
            // takes the rest of the expression, as it does after `∧`.
            if bang && self.at_quantifier() {
                self.quantifier()?;
            } else {
                self.unary()?;
            }
            self.node(start, NodeKind::Prefix);
            return Ok(());
        }
        self.app()
    }
}
