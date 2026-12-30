//! Patterns: constructor arguments, tuples, records and interpolated text.

use super::*;

impl<'t> Parser<'t> {
    pub(super) fn pattern(&mut self) -> Result<()> {
        self.pattern_expected("a pattern")
    }

    /// [`Self::pattern`] where the caller says what it expects, for a token
    /// that can't start one.
    pub(super) fn pattern_expected(&mut self, expected: &str) -> Result<()> {
        self.deeper()?;
        let start = self.mark();
        match self.peek() {
            Some(Tok::Lower(_)) if !self.ctor_ahead() => {
                self.lower("a pattern")?;
            }
            Some(Tok::Underscore | Tok::Num(_) | Tok::Char(_) | Tok::Str(_)) => {
                self.bump();
            }
            Some(Tok::StrStart(_)) => return Err(self.interpolated_pattern().into()),
            Some(Tok::Upper(_) | Tok::Lower(_)) => {
                self.ctor_name()?;
            }
            Some(Tok::LParen) if self.peek_at(1) == Some(&Tok::RParen) => {
                self.bump();
                self.bump();
                self.node(start, NodeKind::PatternAbsurd);
            }
            Some(Tok::LBrace) => self.record_pattern()?,
            // `[n := p]`: an implicit field of a constructor, by name.
            Some(Tok::LBracket)
                if matches!(self.peek_at(1), Some(Tok::Lower(_)))
                    && self.peek_at(2) == Some(&Tok::ColonEq) =>
            {
                self.bump();
                self.lower("a field name")?;
                self.bump();
                self.pattern()?;
                self.expect_after_pattern(Tok::RBracket, "`]`")?;
                self.node(start, NodeKind::PatternNamed);
            }
            Some(Tok::LBracket) => {
                self.bump();
                let mut tail = false;
                if self.peek() != Some(&Tok::RBracket) {
                    loop {
                        if self.peek() == Some(&Tok::RBracket) {
                            break;
                        }
                        if self.eat(&Tok::DotDot) {
                            // `..rest`: the tail pattern, which must be last.
                            self.pattern()?;
                            tail = true;
                            break;
                        }
                        self.list_item()?;
                        if !self.eat(&Tok::Comma) {
                            break;
                        }
                    }
                }
                if tail && self.peek() == Some(&Tok::Comma) {
                    return Err(error(
                        self.here(),
                        "a `..` tail must be the last item of a list pattern",
                    )
                    .with_note(
                        "patterns take `..` only last, as in `[x, y, ..rest]`, because a list \
                         can be taken apart from the front only; to reach the end of a list, \
                         use `List.last` or `List.reverse`, or write a recursive function",
                    )
                    .into());
                }
                self.expect_after_pattern(
                    Tok::RBracket,
                    if tail {
                        "`]`: a `..` tail must be the last item"
                    } else {
                        "`,` or `]`"
                    },
                )?;
                self.node(start, NodeKind::PatternList);
            }
            Some(Tok::LParen) if self.peek_at(1) == Some(&Tok::Minus) => {
                // `(-k)`: a negative number pattern, only in brackets (a
                // tuple's included: `(-k, p)`).
                self.bump();
                self.tuple_item()?;
                if self.peek() == Some(&Tok::Comma) {
                    return self.tuple_pattern(start);
                }
                self.expect_after_pattern(Tok::RParen, "`)`")?;
                self.node(start, NodeKind::PatternParen);
            }
            Some(Tok::LParen) => {
                self.bump();
                let first = self.mark();
                if self.ctor_ahead() {
                    self.ctor_name()?;
                    self.ctor_args(first, |t| {
                        matches!(
                            t,
                            Some(Tok::RParen | Tok::Comma | Tok::Pipe | Tok::PlusPlus) | None
                        )
                    })?;
                } else {
                    self.pattern()?;
                }
                self.pattern_append(first, Self::tuple_component)?;
                self.alternatives(first, Self::tuple_component)?;
                if self.peek() == Some(&Tok::Comma) {
                    // `(Some a, b)`: a constructor as a tuple's first component.
                    return self.tuple_pattern(start);
                }
                self.expect_after_pattern(Tok::RParen, "`)`")?;
                self.node(start, NodeKind::PatternParen);
            }
            _ => {
                return Err((self.untyped_constructor())
                    .unwrap_or_else(|| self.unexpected_name(expected))
                    .into());
            }
        }
        Ok(())
    }

    /// `"${a}b"` where a pattern should be: a text pattern is one fixed text
    /// (docs/proposals/text-patterns.md §4.1). The cursor is at its
    /// `StrStart`; the error spans the whole literal when it parses.
    pub(super) fn interpolated_pattern(&mut self) -> Diagnostic {
        let start = self.here();
        let span = match self.interpolated_str() {
            Ok(()) => Span {
                end: self.tokens[self.pos - 1].span.end,
                ..start
            },
            Err(_) => start,
        };
        Diagnostic::error("E-TEXT-PATTERN", "a text pattern can't interpolate")
            .with_label(span, "a pattern matches one fixed text")
            .with_note(
                "to match a text that starts a certain way, write its start and a pattern for \
                 the rest: `\"--\" ++ rest`; to match one that ends a certain way, bind it to \
                 a variable and test it in a guard: `| t if t.endsWith \".sw\" => …`",
            )
    }

    /// The text of the name at token `i`.
    pub(super) fn text_at(&self, i: u32) -> &'t str {
        match &self.tokens[i as usize].tok {
            Tok::Lower(text) | Tok::Upper(text) => text,
            _ => "",
        }
    }

    /// The arguments of the constructor whose name is token `name`, from
    /// here to a token `stop` accepts: positional patterns, or braces right
    /// after the name, `C { f = p, g, .. }`. The braces name `C`'s fields if
    /// it is declared with its fields in braces, and are a record pattern
    /// for its argument if it is declared with brackets: the elaborator
    /// decides (`Pattern::CtorFields`). They take no further arguments; a
    /// pattern with more is written `C ({ … }) …`.
    pub(super) fn ctor_args(&mut self, name: u32, stop: fn(Option<&Tok>) -> bool) -> Result<()> {
        if self.peek() == Some(&Tok::LBrace) {
            let open = self.here();
            self.record_pattern_braces()?;
            if !stop(self.peek()) {
                let name = self.text_at(name);
                let braces = Span {
                    end: self.tokens[self.pos - 1].span.end,
                    ..open
                };
                return Err(error(
                    self.here(),
                    format!("braces after `{name}` in a pattern take no further arguments"),
                )
                .with_label(
                    braces,
                    format!("these braces are matched as `{name}`'s own"),
                )
                .with_note(format!(
                    "to match a record as `{name}`'s first argument and then more, write it \
                     in brackets: `{name} ({{ … }}) …`"
                ))
                .into());
            }
            self.node(name, NodeKind::PatternCtorFields);
            return Ok(());
        }
        let mut args = false;
        while !stop(self.peek()) {
            args = true;
            if self.peek() == Some(&Tok::LBrace) {
                // A record pattern after another argument is one more
                // argument; after a constructor name it would be that
                // constructor's braces.
                if matches!(self.tokens[self.pos - 1].tok, Tok::Upper(_)) {
                    return Err(error(
                        self.here(),
                        format!(
                            "a record pattern after a constructor in an argument of `{}` is written in brackets: `({{ … }})`",
                            self.text_at(name)
                        ),
                    )
                    .with_note("braces after a constructor name are matched as its own: `C { f = p, .. }`")
                    .into());
                }
                self.record_pattern()?;
                continue;
            }
            if self.argument_minus_at(self.pos) {
                // `Some -1`: a negative number, as `(-1)` is (D1470).
                let start = self.mark();
                self.bump();
                let Some(Tok::Num(_)) = self.peek() else {
                    return Err(self.unexpected("a number").into());
                };
                self.bump();
                self.node(start, NodeKind::PatternNegative);
                continue;
            }
            self.pattern()?;
        }
        if args {
            self.node(name, NodeKind::PatternCtor);
        }
        Ok(())
    }

    /// `{ name = p, age, .. }`: fields in any order, each a pattern or punned
    /// (a variable of the field's name), optionally ending with `..`.
    pub(super) fn record_pattern(&mut self) -> Result<()> {
        let start = self.mark();
        self.record_pattern_braces()?;
        self.node(start, NodeKind::PatternRecord);
        Ok(())
    }

    /// [`Self::record_pattern`] without its mark: a constructor's braces,
    /// `C { f = p }`, are part of the constructor's own node.
    pub(super) fn record_pattern_braces(&mut self) -> Result<()> {
        self.deeper()?;
        self.expect(Tok::LBrace, "`{`")?;
        if self.peek() != Some(&Tok::RBrace) {
            loop {
                if self.eat(&Tok::DotDot) {
                    break;
                }
                if self.peek() == Some(&Tok::RBrace) {
                    break;
                }
                self.lower("a field name, or `..`")?;
                if self.eat(&Tok::Equals) {
                    // A constructor's arguments run to the next `,` or `}`.
                    if self.ctor_ahead() {
                        let start = self.mark();
                        self.ctor_name()?;
                        self.ctor_args(start, |t| {
                            matches!(t, Some(Tok::Comma | Tok::RBrace) | None)
                        })?;
                    } else {
                        self.pattern()?;
                    }
                }
                if !self.eat(&Tok::Comma) {
                    break;
                }
            }
        }
        self.expect_after_pattern(Tok::RBrace, "`,` or `}`")?;
        Ok(())
    }
}
