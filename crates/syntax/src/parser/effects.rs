//! Result types with ability rows, and `handle … with` handler clauses.

use super::*;

impl<'t> Parser<'t> {
    /// A function's result type, possibly with abilities: `{State s} Nat`.
    ///
    /// A theorem's statement is a result type too, and may start with a
    /// record literal or update: `{ p | x = 3 }.x = 3` ([`record_braces`]).
    pub(super) fn result_type(&mut self) -> Result<()> {
        self.allow_brace_at_block_column();
        if self.peek() != Some(&Tok::LBrace) || record_braces(self.tokens, self.pos) {
            return self.expr();
        }
        let start = self.mark();
        self.row()?;
        self.node(start, NodeKind::Row);
        self.expr()?;
        self.node(start, NodeKind::Effect);
        Ok(())
    }

    /// `{A, B args | e}`, `{A | _}`, `{e}` or `{}`.
    pub(super) fn row(&mut self) -> Result<()> {
        let start = self.expect(Tok::LBrace, "`{`")?.span;
        if matches!(self.peek(), Some(Tok::Lower(_))) && self.peek_at(1) == Some(&Tok::Colon) {
            return Err(Diagnostic::error(
                "E-PARSE",
                "a record type can't be written here: `{` in a type starts an ability row",
            )
            .with_label(start, "this `{` starts an ability row")
            .with_note(
                "anonymous record types aren't supported: give it a name with `type`, then write \
                 that name after `->`",
            )
            .into());
        }
        if self.peek() != Some(&Tok::RBrace) && self.peek() != Some(&Tok::Pipe) {
            self.app()?;
            while self.eat(&Tok::Comma) {
                self.app()?;
            }
        }
        // `_` after `|` is a search pattern's "and maybe more"
        // (docs/proposals/search-open-abilities.md); the elaborator refuses it
        // elsewhere.
        if self.eat(&Tok::Pipe) && !self.eat(&Tok::Underscore) {
            self.lower("a row variable")?;
        }
        self.expect(Tok::RBrace, "`}`")?;
        Ok(())
    }

    /// `handle e with | return x => … | op arg, k => …`
    pub(super) fn handle(&mut self, start: u32) -> Result<()> {
        self.expr_inline()?;
        self.expect(Tok::KwWith, "`with`")?;
        self.handler_clauses()?;
        self.node(start, NodeKind::Handle);
        Ok(())
    }

    /// A handler's clauses, each after a `|`; at least one.
    pub(super) fn handler_clauses(&mut self) -> Result<()> {
        let mut clauses = 0;
        // Clauses on their own lines line up: a `|` at another column belongs
        // to an enclosing handler (or isn't a clause at all).
        let mut column = None;
        while self.peek() == Some(&Tok::Pipe) {
            let token = &self.tokens[self.pos];
            if token.line_start {
                match column {
                    None => column = Some(token.column),
                    Some(c) if c != token.column => break,
                    Some(_) => {}
                }
            }
            let clause = self.mark();
            self.bump();
            let depth = self.depth_before[clause as usize];
            let around = self.arm_around.replace((Arms::Operations, depth));
            let read = self.handler_clause();
            self.arm_around = around;
            read?;
            self.node(clause, NodeKind::HandlerClause);
            clauses += 1;
        }
        if clauses == 0 {
            return Err(self.unexpected("`|` and a handler clause").into());
        }
        Ok(())
    }
}
