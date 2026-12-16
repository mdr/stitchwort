//! Function application, operator sections inside it, and the tokens that
//! start or end an argument.

use super::*;

impl<'t> Parser<'t> {
    pub(super) fn app(&mut self) -> Result<()> {
        let start = self.mark();
        // A section's arguments are its own: `.drop 1` is `x => x.drop 1`.
        // One that starts an expression is marked by its parser, around
        // more ([`Modes::section_head`]).
        let section =
            self.peek() == Some(&Tok::Dot) && self.modes.section_head != Some(start as usize);
        self.atom(true)?;
        // `f a b` is one `App` node, however many arguments.
        if self.starts_atom() {
            loop {
                if self.peek() == Some(&Tok::Dot) && self.tokens[self.pos].line_start {
                    return Err(self.section_line().into());
                }
                if matches!(self.peek(), Some(Tok::Upper(_)))
                    && self.peek_at(1) == Some(&Tok::LBrace)
                {
                    self.brace_argument()?;
                } else {
                    self.atom(false)?;
                }
                if !self.starts_atom() {
                    break;
                }
            }
            self.node(start, NodeKind::App);
        }
        // A section at the head takes the arguments: `.drop 1`.
        if section {
            self.node(start, NodeKind::Section);
        }
        if self.peek() == Some(&Tok::KwCases) && self.peek_at(1) == Some(&Tok::KwIn) {
            return Err(old_in(self.tokens[self.pos + 1].span, "cases").into());
        }
        if self.peek() == Some(&Tok::KwCases) && self.peek_at(1) == Some(&Tok::KwThen) {
            return Err(self.cases_then_argument().into());
        }
        if let Some(word) = self
            .peek()
            .filter(|t| is_proof_word(t))
            .and_then(Tok::keyword)
        {
            return Err(self.proof_word_argument(word).into());
        }
        Ok(())
    }

    /// A line starting with `.name`, as an argument of the line before.
    #[inline(never)]
    pub(super) fn section_line(&self) -> Diagnostic {
        error(
            self.tokens[self.pos].span,
            "a line can't start with a method section",
        )
        .with_note(
            "`.name` on its own line would be an argument of the line above, not a call on \
             it: continue a pipeline with `|> .name`, or write `(.name)` to pass the section",
        )
    }

    /// Whether a method section `.name` starts at token `i`: a `.` right
    /// before a name, not right after the atom before it (that's a field,
    /// `p.name`).
    pub(super) fn section_at(&self, i: usize) -> bool {
        let (Some(dot), Some(next)) = (self.tokens.get(i), self.tokens.get(i + 1)) else {
            return false;
        };
        dot.tok == Tok::Dot
            && matches!(next.tok, Tok::Lower(_))
            && dot.span.end == next.span.start
            && (i == 0 || self.tokens[i - 1].span.end != dot.span.start)
    }

    pub(super) fn starts_atom(&self) -> bool {
        matches!(
            self.peek(),
            Some(
                Tok::Lower(_)
                    | Tok::Upper(_)
                    | Tok::Num(_)
                    | Tok::Float(_)
                    | Tok::Char(_)
                    | Tok::Str(_)
                    | Tok::StrStart(_)
                    | Tok::KwInclude
                    | Tok::KwArithmetic
                    | Tok::KwAlgebra
                    | Tok::TypeU
                    | Tok::Prop
                    | Tok::LParen
                    | Tok::LBracket
                    | Tok::LBrace
                    | Tok::Underscore
                    | Tok::Question
            )
        ) || (self.peek() == Some(&Tok::Dot) && self.section_at(self.pos))
            || self.bare_cases()
            || self.argument_prefix_at(self.pos)
    }

    /// Whether the `-` at token `i` is an argument minus (`f -2`): the
    /// shared token test, and not at a statement stop, so a block line `-y`
    /// stays a new statement.
    pub(super) fn argument_minus_at(&self, i: usize) -> bool {
        argument_minus(self.tokens, i) && !self.is_stop(i)
    }

    /// Whether the `-` or `!` at token `i` is an argument prefix (`f -2`,
    /// `f !x`), by the one shared test, and not at a statement stop, so a
    /// block line `!c` stays a new statement.
    pub(super) fn argument_prefix_at(&self, i: usize) -> bool {
        argument_prefix(self.tokens, i) && !self.is_stop(i)
    }

    /// Whether the next token is a `cases` with no `then` after it, which
    /// is a whole term and so can be an argument, as `arithmetic` can.
    pub(super) fn bare_cases(&self) -> bool {
        self.peek() == Some(&Tok::KwCases)
            && !matches!(self.peek_at(1), Some(Tok::KwThen | Tok::KwIn))
    }

    /// `f cases then t`: a `cases then` as an argument, whose body would take
    /// the rest of the line.
    #[inline(never)]
    pub(super) fn cases_then_argument(&self) -> Diagnostic {
        error(
            self.tokens[self.pos].span,
            "`cases then …` as an argument needs brackets",
        )
        .with_note(
            "the body of `cases then` runs to the end of the expression, so as an argument \
             it's written `(cases then t)`",
        )
    }

    /// `f byFacts 1`: a proof word where an argument was expected. Its body
    /// would take the rest of the expression, so as an argument it needs
    /// brackets.
    #[inline(never)]
    pub(super) fn proof_word_argument(&self, word: &str) -> Diagnostic {
        error(
            self.tokens[self.pos].span,
            format!("`{word} …` as an argument needs brackets"),
        )
        .with_note(format!(
            "`{word}` takes the rest of the expression as its body, so as an argument it's \
             written in brackets: `f ({word} …) x`"
        ))
    }

    /// Whether the next tokens are `()` written right after the name or field
    /// before them, with the parens touching: `f()`, a zero-argument call. It
    /// is one atom, so `g f()` is `g (f())` and `f().x` is `(f()).x`. With a
    /// space, `f ()` is ordinary application to the unit.
    pub(super) fn unit_call(&self) -> bool {
        let at = |i: usize| self.tokens.get(self.pos + i);
        let (Some(open), Some(close)) = (at(0), at(1)) else {
            return false;
        };
        open.tok == Tok::LParen
            && close.tok == Tok::RParen
            && self.pos > 0
            && self.tokens[self.pos - 1].span.end == open.span.start
            && open.span.end == close.span.start
    }
}
