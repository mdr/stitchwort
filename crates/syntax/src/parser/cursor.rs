//! The parser's cursor and layout: construction, marks and nodes, lowered
//! spans, lookahead and the stop rules that end a phrase at a layout or
//! bracket boundary, and the error messages for unexpected tokens.

use super::*;

impl<'t> Parser<'t> {
    pub(super) fn new(
        tokens: &'t [Token],
        source: &'t str,
        file: FileId,
        stack: StackLimit,
    ) -> Self {
        let eof = tokens.last().map_or(source.len() as u32, |t| t.span.end);
        Parser {
            tokens,
            source,
            pos: 0,
            file,
            eof,
            modes: Modes::default(),
            expression: false,
            matching: match_brackets(tokens),
            depth_before: depths_before(tokens),
            stack,
            keep_header: false,
            header_kept: false,
            marks: Vec::new(),
            errors: Vec::new(),
            recovered: Vec::new(),
            ran_out_at: None,
            arm_around: None,
            rules_read: None,
            target_read: None,
            cases_read: None,
        }
    }

    /// Where a construct starting at the next token starts, for
    /// [`Self::node`].
    #[inline(always)]
    pub(super) fn mark(&self) -> u32 {
        self.pos as u32
    }

    /// Records the construct of kind `kind` from token `start` (a
    /// [`Self::mark`] its parsing function kept) to the last token read.
    /// The one way a construct is marked: when it has finished, so the
    /// marks are in finishing order, which is what the tree's builder
    /// checks (`crate::tree`, "Marks").
    #[inline(always)]
    pub(super) fn node(&mut self, start: u32, kind: NodeKind) {
        self.record(start, kind);
    }

    #[inline(never)]
    pub(super) fn record(&mut self, start: u32, kind: NodeKind) {
        let end = self.pos as u32;
        self.marks.push(Mark { kind, start, end });
    }

    /// The compiler's tree for the expression (or with `pattern`, the
    /// pattern) in tokens `start..end`, lowered from the marks finished so
    /// far, if they hold one: for messages and the rare decisions that need
    /// what the lowering derives, such as a span (`f (x)` spans `f x`, not
    /// its bracket). Slow, since it builds a tree: only on paths that end in
    /// an error, or for rare constructs.
    #[cold]
    #[inline(never)]
    pub(super) fn lowered(&self, (start, end): (u32, u32), pattern: bool) -> Option<Lowered> {
        let marks = self
            .marks
            .iter()
            .filter(|m| start <= m.start && m.end <= end && m.start < m.end)
            .map(|m| Mark {
                kind: m.kind,
                start: m.start - start,
                end: m.end - start,
            })
            .collect();
        let tokens: Vec<Token> = self.tokens[start as usize..end as usize].to_vec();
        let trivia = vec![Trivia::default(); tokens.len()];
        let root = DeclMarks {
            tokens: 0..tokens.len() as u32,
            root: NodeKind::Expression,
            marks,
            raw: None,
            signature_kept: false,
            recovered: Vec::new(),
        };
        let tree = SyntaxFile::build(tokens, trivia, Trivia::default(), Vec::new(), vec![root]);
        let lower = Lower::new(&tree, "", self.file, &[]);
        let root = tree.decls().next()?;
        let mut elements = root.children();
        let (Some(only), None) = (elements.next(), elements.next()) else {
            return None;
        };
        if pattern {
            lower.pattern(only).ok().map(Lowered::Pattern)
        } else {
            lower.expr(only).ok().map(Lowered::Expr)
        }
    }

    /// The span the compiler's tree gives the expression in tokens `range`
    /// ([`Self::lowered`]), or the tokens' own if it can't be lowered.
    #[cold]
    #[inline(never)]
    pub(super) fn lowered_span(&self, range: (u32, u32)) -> Span {
        match self.lowered(range, false) {
            Some(Lowered::Expr(expr)) => expr.span(),
            _ => self.tokens_span(range),
        }
    }

    /// [`Self::lowered_span`] for a pattern.
    #[cold]
    #[inline(never)]
    pub(super) fn lowered_pattern_span(&self, range: (u32, u32)) -> Span {
        match self.lowered(range, true) {
            Some(Lowered::Pattern(pattern)) => pattern.span(),
            _ => self.tokens_span(range),
        }
    }

    /// From the first token of `start..end` to its last. An empty range
    /// is a part R1 found missing ([`Self::ran_out`]), possibly at the end
    /// of the input: the point where the text ran out, after the token
    /// before it.
    pub(super) fn tokens_span(&self, (start, end): (u32, u32)) -> Span {
        if end <= start {
            return match (start as usize).checked_sub(1) {
                Some(last) => Span::point(self.file, self.tokens[last].span.end),
                None => self
                    .tokens
                    .first()
                    .map_or(Span::point(self.file, self.eof), |t| {
                        Span::point(self.file, t.span.start)
                    }),
            };
        }
        let first = self.tokens[start as usize].span;
        first.to(self.tokens[end as usize - 1].span)
    }

    /// Whether a pattern read since token `from` holds the absurd pattern
    /// `()`, not under a named implicit field (`[n := p]`): such an arm or
    /// equation needs no right-hand side.
    pub(super) fn absurd_since(&self, from: u32) -> bool {
        self.absurd_in(from, self.pos as u32)
    }

    /// [`Self::absurd_since`] for the tokens `from..to`. Marks finish inner
    /// first, so a named field's mark comes after those inside it.
    #[inline(never)]
    pub(super) fn absurd_in(&self, from: u32, to: u32) -> bool {
        let mut named: Vec<(u32, u32)> = Vec::new();
        for mark in self.marks.iter().rev() {
            if mark.start < from {
                break;
            }
            if mark.end > to {
                continue;
            }
            match mark.kind {
                NodeKind::PatternNamed => named.push((mark.start, mark.end)),
                NodeKind::PatternAbsurd
                    if !named
                        .iter()
                        .any(|&(start, end)| start <= mark.start && mark.end <= end) =>
                {
                    return true;
                }
                _ => {}
            }
        }
        false
    }

    /// `=>` after a lambda's parameters or an alternative's patterns, with a
    /// hint if it's the old syntax's `->`.
    pub(super) fn expect_fat_arrow(&mut self, what: &str) -> Result<&'t Token> {
        if self.peek() == Some(&Tok::Arrow) {
            return Err(self
                .unexpected(what)
                .with_note("lambdas and arms use `=>`: `x => e`, `| p => e`")
                .into());
        }
        self.expect_after_pattern(Tok::FatArrow, what)
    }

    /// `tok`, which ends a pattern or goes on with the next, with a note if
    /// it's the `+` of `n + 1`.
    pub(super) fn expect_after_pattern(&mut self, tok: Tok, what: &str) -> Result<&'t Token> {
        if self.peek() == Some(&Tok::Plus) {
            return Err(self
                .unexpected(what)
                .with_note(
                    "a pattern can't be arithmetic: match a successor as `Succ n`, not `n + 1`",
                )
                .into());
        }
        self.expect(tok, what)
    }

    /// Called by a function in each ring the parser recurses through (`expr`,
    /// `pattern`, a constructor's braces, …), before going deeper.
    pub(super) fn deeper(&self) -> Result<()> {
        if self.stack.exceeded() {
            return Err(nested_too_deeply(self.here()).into());
        }
        Ok(())
    }

    /// Whether the token at `i` is a `_` starting a line that is the next
    /// step of the `calc` being read, if there is one: any before the first
    /// step, and then one in the steps' column or left of it. One further
    /// right belongs to the step above (`Eq.trans⏎ _⏎ h`), unless a relation
    /// follows it outside brackets opened since the steps: a proof can't be
    /// `f _ = c`, so that is a step indented wrongly, for
    /// [`Self::calc_body`] to report (SW-3689).
    #[inline(never)]
    pub(super) fn starts_calc_step(&self, i: usize) -> bool {
        let (Some(steps), Some(token)) = (self.modes.calc_steps, self.tokens.get(i)) else {
            return false;
        };
        if !(token.line_start && token.tok == Tok::Underscore) {
            return false;
        }
        match steps {
            CalcSteps::Unread => true,
            CalcSteps::At { column, depth } => {
                token.column <= column
                    || (self.depth_before[i] <= depth
                        && matches!(
                            self.tokens.get(i + 1).map(|t| &t.tok),
                            Some(
                                Tok::Equals
                                    | Tok::Le
                                    | Tok::Lt
                                    | Tok::Ge
                                    | Tok::Gt
                                    | Tok::Iff
                                    | Tok::NotEq
                                    | Tok::EqEq
                            )
                        ))
            }
        }
    }

    /// Whether the token at `i` ends the current statement of a block.
    pub(super) fn is_stop(&self, i: usize) -> bool {
        if self.ends_construct(i) {
            return true;
        }
        let Some(limit) = self.modes.limit else {
            return false;
        };
        self.modes.allow != Some(i)
            && self
                .tokens
                .get(i)
                .is_some_and(|t| t.line_start && t.column <= limit)
            && !self.continues_bracket(i)
            && !self.continues_with_operator(i, limit)
    }

    /// How many tokens the arrow `<-` at `i` takes: 2 for `<` and `-` with
    /// nothing between them, 1 for `←`, 0 if there is none there.
    pub(super) fn left_arrow_at(&self, i: usize) -> usize {
        match (self.tokens.get(i), self.tokens.get(i + 1)) {
            (Some(t), _) if t.tok == Tok::LeftArrow => 1,
            (Some(lt), Some(minus))
                if lt.tok == Tok::Lt
                    && minus.tok == Tok::Minus
                    && lt.span.end == minus.span.start =>
            {
                2
            }
            _ => 0,
        }
    }

    /// The span of the `<-` of the `let` whose keyword is token `at`, read
    /// already, if it binds with one rather than `:=`. A pattern has no `<`
    /// in it, so the first arrow, `:` or `:=` after the keyword decides.
    pub(super) fn bind_arrow(&self, at: usize) -> Option<Span> {
        let end = self.pos.min(self.tokens.len());
        let j = (at + 1..end).find(|&j| {
            matches!(self.tokens[j].tok, Tok::ColonEq | Tok::Colon) || self.left_arrow_at(j) > 0
        })?;
        match self.left_arrow_at(j) {
            0 => None,
            n => Some(self.tokens[j].span.to(self.tokens[j + n - 1].span)),
        }
    }

    /// Reads the arrow `<-` (or `←`) if it is next: whether it was.
    pub(super) fn eat_left_arrow(&mut self) -> bool {
        let n = self.left_arrow_at(self.pos);
        for _ in 0..n {
            self.bump();
        }
        n > 0
    }

    /// Whether the token at `i` belongs to an enclosing construct, whatever
    /// its column: the next `calc` step, the `then` or `at` ending a `rewrite`
    /// rule, a guard's `=>`. No block starts there.
    pub(super) fn ends_construct(&self, i: usize) -> bool {
        if self.starts_calc_step(i) {
            return true;
        }
        if let Some(start) = self.modes.rewrite_rule
            && self.ends_rewrite_rule(i, start)
        {
            return true;
        }
        self.ends_guard(i)
    }

    /// Whether the token at `i` is the `=>` that ends the guard being parsed:
    /// its condition runs up to the next `=>` outside brackets, or after a
    /// bracket with no partner.
    pub(super) fn ends_guard(&self, i: usize) -> bool {
        self.modes.guard_start.is_some_and(|start| {
            self.tokens.get(i).is_some_and(|t| t.tok == Tok::FatArrow)
                && (self.bracket_depth(start, i) <= 0 || self.left_open_between(start, i))
        })
    }

    /// Whether a bracket opened in `start..i` has no partner anywhere in the
    /// declaration: someone left it open, so a guard's `=>` after it still
    /// ends the guard rather than being read inside the bracket.
    pub(super) fn left_open_between(&self, start: usize, i: usize) -> bool {
        (start..i).any(|k| {
            matches!(
                self.tokens[k].tok,
                Tok::LParen | Tok::LBracket | Tok::LBrace
            ) && self.matching[k] == NO_PARTNER
        })
    }

    /// Whether the token at `i`, starting a line at the block's own column
    /// `limit`, is an infix operator that continues the statement above, as
    /// if that line ended with it. Only operators that can't begin an
    /// expression qualify: `-` and `!` (negation), `|` (an arm), `in` (which
    /// ends a `let` or a `rewrite` target) and `=>` are left out.
    pub(super) fn continues_with_operator(&self, i: usize, limit: u32) -> bool {
        self.tokens
            .get(i)
            .is_some_and(|t| t.column == limit && self.is_infix_only(&t.tok))
    }

    /// Whether the token at `i` is the `then` or `in` (or, in a rule, the
    /// `at`) that ends the `rewrite` rule or target starting at token `start`: one not
    /// inside brackets opened since, nor a field (`p.at`). An `at` that starts
    /// the rule is a name (`rewrite at b h then t`).
    #[inline(never)]
    pub(super) fn ends_rewrite_rule(&self, i: usize, start: usize) -> bool {
        let word = match self.tokens.get(i).map(|t| &t.tok) {
            Some(Tok::KwThen | Tok::KwIn) => true,
            Some(Tok::Lower(w)) => w == "at" && self.modes.rewrite_at && i > start,
            _ => false,
        };
        if !word || (i > 0 && self.tokens[i - 1].tok == Tok::Dot) {
            return false;
        }
        self.bracket_depth(start, i) <= 0
    }

    /// How many brackets opened in the tokens `start..i` are still open.
    pub(super) fn bracket_depth(&self, start: usize, i: usize) -> i64 {
        assert!(start <= i, "bracket_depth over a reversed range");
        i64::from(self.depth_before[i] - self.depth_before[start])
    }

    /// `if c` or `if h: P` after an arm's patterns, if there is one
    /// (docs/proposals/pattern-guards.md §2). The condition runs up to a
    /// `=>` outside brackets, or to the end of the arm.
    #[inline(never)]
    pub(super) fn guard(&mut self) -> Result<()> {
        if self.peek() != Some(&Tok::KwIf) {
            return Ok(());
        }
        let mark = self.mark();
        self.bump();
        if matches!(self.peek(), Some(Tok::Lower(_))) && self.peek_at(1) == Some(&Tok::Colon) {
            self.lower("a name")?;
            self.bump();
        }
        let saved = self.modes.guard_start.replace(self.pos);
        let cond = self.expr();
        self.modes.guard_start = saved;
        cond?;
        self.node(mark, NodeKind::Guard);
        Ok(())
    }

    /// The right side of an arm or equation whose patterns (`absurd` if one
    /// holds the absurd pattern) and condition, if any, were just read:
    /// `=> body`, or nothing when a pattern is the absurd `()` and no `=>`
    /// follows
    /// (`| Rock, ()`). Equations and `match` alternatives share it, so the
    /// two forms mean the same. `what` names the `=>` in the error when it
    /// is missing. (An arm with no body and a condition is the lowering's
    /// error.)
    pub(super) fn arm_body(&mut self, absurd: bool, what: &str) -> Result<()> {
        if self.peek() != Some(&Tok::FatArrow) && absurd {
            return Ok(());
        }
        self.expect_fat_arrow(what)?;
        self.expr()
    }

    /// Whether the token at `i`, a `,` or a closing bracket, is inside an
    /// open bracket: such a line continues it however far left it starts
    /// (`, "c"` or `]` on a line of its own below a list's `[`).
    #[inline(never)]
    pub(super) fn continues_bracket(&self, i: usize) -> bool {
        if !matches!(
            self.tokens[i].tok,
            Tok::Comma | Tok::RBracket | Tok::RParen | Tok::RBrace
        ) {
            return false;
        }
        self.depth_before[i] > 0
    }

    pub(super) fn peek(&self) -> Option<&'t Tok> {
        if self.is_stop(self.pos) {
            return None;
        }
        self.tokens.get(self.pos).map(|t| &t.tok)
    }

    pub(super) fn peek_at(&self, offset: usize) -> Option<&'t Tok> {
        if (0..=offset).any(|k| self.is_stop(self.pos + k)) {
            return None;
        }
        self.tokens.get(self.pos + offset).map(|t| &t.tok)
    }

    pub(super) fn here(&self) -> Span {
        self.tokens
            .get(self.pos)
            .map_or(Span::point(self.file, self.eof), |t| t.span)
    }

    pub(super) fn prev_span(&self) -> Span {
        self.tokens[self.pos - 1].span
    }

    pub(super) fn bump(&mut self) -> &'t Token {
        let token = &self.tokens[self.pos];
        self.pos += 1;
        token
    }

    pub(super) fn eat(&mut self, tok: &Tok) -> bool {
        if self.peek() == Some(tok) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    pub(super) fn expect(&mut self, tok: Tok, what: &str) -> Result<&'t Token> {
        if self.peek() == Some(&tok) {
            Ok(self.bump())
        } else if matches!(tok, Tok::RParen | Tok::RBracket | Tok::RBrace) {
            Err(self.unexpected_in_bracket(what).into())
        } else {
            Err(self.unexpected(what).into())
        }
    }

    /// The span of the innermost bracket opened before the next token that
    /// nothing in the declaration closes, with its text.
    #[cold]
    #[inline(never)]
    fn unclosed_bracket(&self) -> Option<(Span, &'static str)> {
        let before = self.pos.min(self.tokens.len());
        (0..before).rev().find_map(|i| {
            let open = match self.tokens[i].tok {
                Tok::LParen => "(",
                Tok::LBracket => "[",
                Tok::LBrace => "{",
                _ => return None,
            };
            (self.matching[i] == NO_PARTNER).then_some((self.tokens[i].span, open))
        })
    }

    /// `error`, found inside a bracket, with a label at the innermost one
    /// left open, if any.
    #[cold]
    #[inline(never)]
    pub(super) fn with_unclosed_bracket(&self, error: Diagnostic) -> Diagnostic {
        match self.unclosed_bracket() {
            Some((at, open)) => error.with_label(at, format!("this `{open}` is still open")),
            None => error,
        }
    }

    /// [`Self::unexpected`] where a closing bracket was wanted.
    #[cold]
    #[inline(never)]
    pub(super) fn unexpected_in_bracket(&self, expected: &str) -> Diagnostic {
        let error = self.unexpected_token(expected);
        self.with_unclosed_bracket(error)
    }

    /// The column of the first token on the line that token `i` is on.
    pub(super) fn line_indent(&self, i: usize) -> u32 {
        let start = (0..=i).rev().find(|&k| self.tokens[k].line_start);
        start.map_or(0, |k| self.tokens[k].column)
    }

    /// Like `expect`, for `then` and `else`, which can also start a line at
    /// or left of the enclosing block's column (where other tokens would
    /// start a new statement) if it's at least `indent`.
    pub(super) fn expect_keyword(
        &mut self,
        tok: Tok,
        what: &str,
        indent: u32,
    ) -> Result<&'t Token> {
        if self.peek().is_none()
            && let Some(token) = self.tokens.get(self.pos)
            && token.tok == tok
            && token.line_start
            && token.column >= indent
        {
            return Ok(self.bump());
        }
        self.expect(tok, what)
    }

    /// [`Parser::unexpected`] where a name could be written: a keyword found
    /// there is reported as one, since it can't be a name.
    pub(super) fn unexpected_name(&self, expected: &str) -> Diagnostic {
        let keyword = match self.tokens.get(self.pos) {
            Some(token) if !self.is_stop(self.pos) => token.tok.keyword().filter(|word| {
                // `∈` and `∃` are the same tokens as `in` and `exists`.
                (token.span.end - token.span.start) as usize == word.len()
            }),
            _ => None,
        };
        match keyword {
            Some(word) => error(
                self.here(),
                format!("expected {expected}, but found the keyword `{word}`"),
            )
            .with_note(format!(
                "`{word}` is a keyword, so it can't be used as a name"
            )),
            None => self.unexpected(expected),
        }
    }

    /// The error for `.Rejected` here, where no name is right before it: a
    /// constructor with a dot and no type, as Swift and Lean write one whose
    /// type is known.
    #[cold]
    #[inline(never)]
    pub(super) fn untyped_constructor(&self) -> Option<Diagnostic> {
        let (dot, name) = (self.tokens.get(self.pos)?, self.tokens.get(self.pos + 1)?);
        let Tok::Upper(text) = &name.tok else {
            return None;
        };
        if dot.tok != Tok::Dot
            || dot.span.end != name.span.start
            || text.contains('.')
            || self.is_stop(self.pos)
        {
            return None;
        }
        Some(
            error(
                dot.span.to(name.span),
                format!("`.{text}` has no type before its `.`"),
            )
            .with_note(format!(
                "write a constructor with its type, as in `Type.{text}`, or by its name alone, \
                 `{text}`, where that is in scope"
            )),
        )
    }

    /// `token` as the source wrote it: the Unicode spelling of an operator
    /// (`∧`) shares its token with the ASCII one (`&&`), so the span's source
    /// text, not its byte length, tells them apart (`∉` and `!in` are both
    /// three bytes, as `↔` and `<->` are).
    pub(super) fn spelled(&self, token: &Token) -> String {
        match token.tok {
            Tok::AndAnd
            | Tok::OrOr
            | Tok::Arrow
            | Tok::Iff
            | Tok::Compose
            | Tok::LeftArrow
            | Tok::NotEq
            | Tok::Le
            | Tok::Ge
            | Tok::Bang
            | Tok::KwIn
            | Tok::NotIn
            | Tok::Subset
            | Tok::Superset
            | Tok::Union
            | Tok::Intersect
            | Tok::KwExists
            | Tok::KwForall => {
                match self
                    .source
                    .get(token.span.start as usize..token.span.end as usize)
                {
                    Some(written) => format!("`{written}`"),
                    // A span outside the source or off a character boundary:
                    // describe the token rather than panic.
                    None => describe(&token.tok),
                }
            }
            _ => describe(&token.tok),
        }
    }

    /// Whether `tok` is an infix operator that no expression starts with.
    pub(super) fn is_infix_only(&self, tok: &Tok) -> bool {
        matches!(
            tok,
            Tok::AndAnd
                | Tok::OrOr
                | Tok::Iff
                | Tok::Arrow
                | Tok::Equals
                | Tok::EqEq
                | Tok::NotEq
                | Tok::Lt
                | Tok::Le
                | Tok::Gt
                | Tok::Ge
                | Tok::Plus
                | Tok::PlusPlus
                | Tok::Star
                | Tok::Slash
                | Tok::Percent
                | Tok::Compose
                | Tok::ComposeForward
                | Tok::NotIn
                | Tok::Subset
                | Tok::Superset
                | Tok::Union
                | Tok::Intersect
        )
    }

    /// What the parser calls the end of the text: a file's declaration can
    /// be followed by more declarations, so its end isn't the end of the
    /// input.
    pub(super) fn end_phrase(&self) -> &'static str {
        if self.expression {
            "the end of the input"
        } else {
            "the end of the declaration"
        }
    }

    /// The error where `expected` was wanted and something else is next.
    /// Where nothing is (the declaration, the statement or the step ends
    /// here), an open bracket is the likely cause, so it gets a label.
    pub(super) fn unexpected(&self, expected: &str) -> Diagnostic {
        if let Some(twice) = self.bar_written_twice(expected) {
            return twice;
        }
        let error = self.unexpected_token(expected);
        if self.peek().is_none() {
            self.with_unclosed_bracket(error)
        } else {
            error
        }
    }

    /// The error for a `|` that starts a line where the line above ends with one,
    /// `match |` with its arms below it.
    #[cold]
    #[inline(never)]
    fn bar_written_twice(&self, expected: &str) -> Option<Diagnostic> {
        let [above, here] = self.tokens.get(self.pos.checked_sub(1)?..=self.pos)? else {
            return None;
        };
        if above.tok != Tok::Pipe || here.tok != Tok::Pipe || !here.line_start {
            return None;
        }
        Some(
            error(
                here.span,
                format!("expected {expected}, but found a second `|`"),
            )
            .with_label(
                above.span,
                "the first is here, at the end of the line above",
            )
            .with_note("drop that one: each line below starts with its own `|`"),
        )
    }

    fn unexpected_token(&self, expected: &str) -> Diagnostic {
        if !self.is_stop(self.pos) && self.tokens.get(self.pos).map(|t| &t.tok) == Some(&Tok::At) {
            return Diagnostic::error("E-ATTRIBUTE", "attributes can't be written here")
                .with_label(self.here(), format!("expected {expected}"))
                .with_generic_note(declarations::ATTRIBUTE_PLACES);
        }
        // `x :: xs` lexes as two colons; there's no infix cons (D2323).
        let cons = match (self.tokens.get(self.pos), self.tokens.get(self.pos + 1)) {
            (Some(a), Some(b))
                if a.tok == Tok::Colon && b.tok == Tok::Colon && a.span.end == b.span.start =>
            {
                Some(a.span.to(b.span))
            }
            _ => None,
        };
        let found = match self.tokens.get(self.pos) {
            Some(_) if self.starts_calc_step(self.pos) => {
                return error(
                    self.here(),
                    format!("expected {expected}, but the next `calc` step starts here"),
                )
                .with_note(
                    "inside a `calc`, a line starting with `_` in the steps' column is the next \
                     step, even inside brackets: is a bracket on the step above left open?",
                );
            }
            Some(_) if self.ends_guard(self.pos) => {
                let diagnostic = error(
                    self.here(),
                    format!("expected {expected}, but the guard's `=>` starts here"),
                );
                let left_open = self
                    .modes
                    .guard_start
                    .is_some_and(|start| self.left_open_between(start, self.pos));
                return if left_open {
                    diagnostic.with_note(
                        "a guard's condition runs up to its arm's `=>`, even inside brackets: was \
                         a bracket in the guard left open?",
                    )
                } else {
                    diagnostic.with_note(
                        "the guard's condition is incomplete: it needs a complete expression \
                         before the arm's `=>`",
                    )
                };
            }
            Some(token) if self.is_stop(self.pos) && !self.ends_construct(self.pos) => {
                let diagnostic = error(
                    self.here(),
                    format!(
                        "expected {expected}, but the line starting with {} (in column {}) is at or \
                         left of the enclosing block's column ({}), so it starts a new statement",
                        self.spelled(token),
                        token.column + 1,
                        self.modes.limit.map_or(0, |l| l + 1)
                    ),
                );
                return if self.is_infix_only(&token.tok) {
                    diagnostic.with_note(
                        "to continue the expression on the line above, indent this line \
                         further than the block's column",
                    )
                } else if token.tok == Tok::Pipe {
                    diagnostic.with_note(
                        "the alternatives of a `match` that ends a block (after `let` or \
                         another statement) go further right than the block's column: \
                         indent them",
                    )
                } else {
                    diagnostic
                };
            }
            Some(_) if cons.is_some() => "found `::`".to_string(),
            Some(token) => format!("found {}", self.spelled(token)),
            None => format!("reached {}", self.end_phrase()),
        };
        if let Some(diagnostic) = self
            .field_read_as_rule()
            .or_else(|| self.rule_after_target())
            .or_else(|| self.cases_of_expression())
        {
            return diagnostic;
        }
        let found_arrow = self
            .tokens
            .get(self.pos)
            .is_some_and(|t| t.tok == Tok::FatArrow);
        let diagnostic = error(
            cons.unwrap_or_else(|| self.here()),
            format!("expected {expected}, but {found}"),
        );
        if self
            .tokens
            .get(self.pos)
            .is_some_and(|t| t.tok == Tok::KwUnfolding)
        {
            return diagnostic.with_note(
                "`unfolding f` goes in a declaration's header, after its result type and before \
                 `:=` or the arms: `theorem t: … unfolding f := …`; it can't be written in a body",
            );
        }
        if cons.is_some() {
            return diagnostic.with_note(
                "there is no `::` for a list: write `[x, ..xs]` to put `x` in front of `xs`, \
                 in an expression and in a pattern alike",
            );
        }
        if found_arrow {
            return diagnostic.with_note(
                "to pass a lambda as an argument, put it in brackets: `List.map xs (x => …)`",
            );
        }
        if self
            .tokens
            .get(self.pos)
            .is_some_and(|t| t.tok == Tok::KwIf)
        {
            return diagnostic.with_note(
                "an `if` inside an expression goes in brackets: `a + (if c then x else y)`; \
                 only after `=` or another comparison can it be written without them",
            );
        }
        diagnostic
    }
}
