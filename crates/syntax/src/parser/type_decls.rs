//! `type` and `interface` declarations: data constructors, new types, ability
//! rows and braced fields, and binders with their types and defaults.

use super::*;

impl<'t> Parser<'t> {
    /// `type T …` or `interface I …`: a data type, record, interface or type
    /// synonym, which it says.
    pub(super) fn data(&mut self) -> Result<NodeKind> {
        self.bump();
        let interface = self.tokens[self.pos - 1].tok == Tok::KwInterface;
        let name = if interface {
            self.upper_q("an interface name (starting with an uppercase letter)")?
        } else {
            self.upper_q("a data type name (starting with an uppercase letter)")?
        };
        loop {
            if self.peek() == Some(&Tok::LParen) {
                let binder = self.binder()?;
                if let Some(first) = binder.attribute {
                    return Err(misplaced_attributes(&first, "a data type's parameter").into());
                }
            } else if self.is_implicit_binder() {
                // `[auto ord: Ord k]`, filled in by instance search wherever
                // the type is written (docs/proposals/interfaces.md §7.5).
                let start = self.here();
                let binder = self.implicit_binder()?;
                if let Some(first) = binder.attribute {
                    return Err(misplaced_attributes(&first, "a data type's parameter").into());
                }
                if !binder.auto {
                    return Err(error(
                        start.to(self.prev_span()),
                        "a type's parameters in brackets must be `auto`, like `[auto ord: Ord k]`",
                    )
                    .with_note(
                        "a type's other parameters are always given, so they're written \
                         `(a: Type)`",
                    )
                    .into());
                }
                if binder.nameless {
                    return Err(error(
                        start.to(self.prev_span()),
                        "a type's `auto` parameter needs a name, so it can be given by name: \
                         `[auto ord: Ord k]`",
                    )
                    .into());
                }
            } else if let Some(Tok::Lower(param)) = self.peek()
                && !param.contains('.')
            {
                let (what, keyword) = match interface {
                    true => ("an interface", "interface"),
                    false => ("a type", "type"),
                };
                return Err(error(
                    self.here(),
                    format!("{what}'s parameter `{param}` needs its type, in brackets"),
                )
                .with_note(format!(
                    "write `{keyword} {} ({param}: Type) …`",
                    name_text(name)
                ))
                .into());
            } else {
                break;
            }
        }
        // After the colon: index types, each followed by `->`, then the
        // universe (docs/proposals/indexed-families.md §7.1). The first
        // index's type, for messages.
        let mut first_index = None;
        let colon = self.mark();
        if self.eat(&Tok::Colon) {
            loop {
                if self.is_pi_binder() {
                    let binder = self.binder()?;
                    if let Some(first) = binder.attribute {
                        return Err(misplaced_attributes(&first, "a data type's index").into());
                    }
                    self.expect(Tok::Arrow, "`->`")?;
                    first_index.get_or_insert(binder.ty);
                    continue;
                }
                let ty = self.mark();
                self.app()?;
                if self.eat(&Tok::Arrow) {
                    first_index.get_or_insert((ty, self.mark() - 1));
                    continue;
                }
                break;
            }
            self.node(colon, NodeKind::ResultType);
        }
        // An interface is a record (docs/proposals/interfaces.md §5.1).
        if interface {
            if let Some(ty) = first_index {
                return Err(error(self.lowered_span(ty), "an interface can't have indices").into());
            }
            self.expect(Tok::Equals, "`=` and the interface's fields, `{ … }`")?;
            if self.peek() != Some(&Tok::LBrace) {
                return Err(self.unexpected("`{` and the interface's fields").into());
            }
            self.braced_fields()?;
            return Ok(NodeKind::Interface);
        }
        if !self.eat(&Tok::Equals) {
            return Ok(NodeKind::DataType);
        }
        if self.new_type_ahead() {
            if let Some(ty) = first_index {
                return Err(error(
                    self.lowered_span(ty),
                    "a `new` type can't have indices: `->` after the colon is only for a \
                     data type's indices",
                )
                .into());
            }
            self.new_type()?;
            return Ok(NodeKind::NewType);
        }
        if !matches!(self.peek(), Some(Tok::LBrace | Tok::Pipe)) {
            if let Some(ty) = first_index {
                return Err(error(
                    self.lowered_span(ty),
                    "a type synonym can't have indices: `->` after the colon is only for a \
                     data type's indices",
                )
                .into());
            }
            self.type_synonym(name)?;
            return Ok(NodeKind::TypeSynonym);
        }
        if self.peek() == Some(&Tok::LBrace) {
            if let Some(row) = self.ability_row_in_braces() {
                return Err(Diagnostic::error(
                    "E-PARSE",
                    format!(
                        "an ability row like `{{{row}}}` can't be given a name with `type` \
                         yet; write the row where it's used, such as `() -> {{{row}}} Nat`"
                    ),
                )
                .with_label(
                    self.here(),
                    "this `{` starts an ability row, not a record type",
                )
                .into());
            }
            self.braced_fields()?;
            return Ok(NodeKind::RecordType);
        }
        let mut ctors = 0;
        while self.peek() == Some(&Tok::Pipe) {
            let ctor = self.mark();
            self.bump();
            self.attributes()?;
            let name = self.upper("a constructor name (starting with an uppercase letter)")?;
            let name = name_text(name);
            // Whether an explicit field was declared in brackets or in braces.
            let (mut bracketed, mut braced) = (false, false);
            loop {
                if self.peek() == Some(&Tok::LBrace) && !braced {
                    // `| C { f: T, … }`: the explicit fields in
                    // braces, instead of brackets.
                    if bracketed {
                        return Err(error(
                            self.here(),
                            format!(
                                "`{name}` has fields in brackets already; declare all of \
                                 its explicit fields in brackets or all in braces"
                            ),
                        )
                        .into());
                    }
                    braced = true;
                    let open = self.here();
                    if self.braced_fields()? == 0 {
                        return Err(error(
                            open,
                            format!("`{name}` declares no fields in its braces"),
                        )
                        .with_note("a constructor without fields is just `| C`")
                        .into());
                    }
                } else if self.peek() == Some(&Tok::LParen) {
                    if braced {
                        return Err(error(
                            self.here(),
                            format!(
                                "`{name}` has its fields in braces already; declare all of \
                                 its explicit fields in braces or all in brackets"
                            ),
                        )
                        .into());
                    }
                    self.binder_with_default()?;
                    bracketed = true;
                } else if self.is_implicit_binder() {
                    let binder = self.implicit_binder()?;
                    if binder.auto {
                        return Err(error(
                            binder.first_name,
                            "a constructor's implicit fields can't be `auto`",
                        )
                        .into());
                    }
                } else {
                    break;
                }
            }
            // The result type, `: Vec a (Succ n)`.
            let colon = self.mark();
            if self.eat(&Tok::Colon) {
                self.app()?;
                self.node(colon, NodeKind::ResultType);
            }
            ctors += 1;
            self.node(ctor, NodeKind::Constructor);
        }
        if ctors == 0 {
            return Err(self
                .unexpected("`|` and a constructor, or `{` and a record's fields")
                .into());
        }
        Ok(NodeKind::DataType)
    }

    /// Whether `new` and a type start the declaration's body, after `=`:
    /// `type GuardId = new Nat`. `new` is a name everywhere else, so only
    /// `new` followed by something that starts a type counts.
    pub(super) fn new_type_ahead(&self) -> bool {
        matches!(self.peek(), Some(Tok::Lower(w)) if w == "new")
            && matches!(
                self.peek_at(1),
                Some(Tok::Upper(_) | Tok::Lower(_) | Tok::LParen)
            )
    }

    /// `new Nat`, `new Nat with literals`, `new Nat with arithmetic` or both
    /// words, in either order, after `type T =`: a one-field record whose
    /// name is its constructor (docs/proposals/microtypes-2.md). The base
    /// type is one application, in a [`NodeKind::Body`].
    pub(super) fn new_type(&mut self) -> Result<()> {
        self.bump();
        let base = self.mark();
        self.app()?;
        self.node(base, NodeKind::Body);
        if self.eat(&Tok::KwWith) {
            let (mut literals, mut arithmetic) = (false, false);
            loop {
                match self.peek() {
                    Some(Tok::Lower(w)) if w == "literals" && !literals => {
                        literals = true;
                        self.bump();
                    }
                    Some(Tok::KwArithmetic) if !arithmetic => {
                        arithmetic = true;
                        self.bump();
                    }
                    _ => {
                        return Err(self
                            .unexpected(
                                "`literals` or `arithmetic`: `type T = new Nat with literals, arithmetic`",
                            )
                            .into());
                    }
                }
                if !self.eat(&Tok::Comma) {
                    break;
                }
            }
        }
        Ok(())
    }

    /// The abilities in a record type's braces at the cursor, if they hold an
    /// ability row instead of fields: a capitalised name followed by `,` or
    /// `}`, as in `{IO, Fail}` or `{IO}`. A row can't be named with `type`
    /// yet, so the parser reports it rather than reading `IO` as a field name.
    pub(super) fn ability_row_in_braces(&self) -> Option<String> {
        let (Some(Tok::Upper(first)), Some(Tok::Comma | Tok::RBrace)) =
            (self.peek_at(1), self.peek_at(2))
        else {
            return None;
        };
        let mut names = vec![first.clone()];
        let mut at = self.pos + 2;
        while self.tokens.get(at).map(|t| &t.tok) == Some(&Tok::Comma) {
            // Only a plain ability name, followed by `,` or `}`: an entry
            // with arguments (`State s`) is named by its first ability only.
            match (
                self.tokens.get(at + 1).map(|t| &t.tok),
                self.tokens.get(at + 2).map(|t| &t.tok),
            ) {
                (Some(Tok::Upper(name)), Some(Tok::Comma | Tok::RBrace)) => {
                    names.push(name.clone())
                }
                _ => break,
            }
            at += 2;
        }
        let row = names.join(", ");
        Some(
            if self.tokens.get(at).map(|t| &t.tok) == Some(&Tok::RBrace) {
                row
            } else {
                format!("{row}, …")
            },
        )
    }

    /// Fields in braces, `{ name : Text, step : Nat := 1 }`, each with its
    /// default if it has one: a record's, or a constructor's declared with
    /// `| C { … }`. How many there are.
    pub(super) fn braced_fields(&mut self) -> Result<usize> {
        let mark = self.mark();
        self.expect(Tok::LBrace, "`{`")?;
        let mut fields = 0;
        if self.peek() != Some(&Tok::RBrace) {
            loop {
                if self.peek() == Some(&Tok::RBrace) {
                    break;
                }
                let field_start = self.mark();
                self.attributes()?;
                self.lower("a field name")?;
                self.expect(Tok::Colon, "`:`")?;
                self.expr()?;
                let default_start = self.mark();
                if self.eat(&Tok::ColonEq) {
                    self.expr()?;
                    self.node(default_start, NodeKind::Default);
                }
                self.node(field_start, NodeKind::Field);
                fields += 1;
                if !self.eat(&Tok::Comma) {
                    break;
                }
            }
        }
        self.expect(Tok::RBrace, "`,` or `}`")?;
        self.node(mark, NodeKind::Fields);
        Ok(fields)
    }

    /// `ability Name (params) where`, then one operation per line.
    pub(super) fn ability(&mut self) -> Result<()> {
        self.bump();
        self.upper_q("an ability name (starting with an uppercase letter)")?;
        while self.peek() == Some(&Tok::LParen) {
            let binder = self.binder()?;
            if let Some(first) = binder.attribute {
                return Err(misplaced_attributes(&first, "an ability's parameter").into());
            }
        }
        self.expect(Tok::KwWhere, "`where`")?;
        let Some(first) = self.tokens.get(self.pos).filter(|_| self.peek().is_some()) else {
            return Err(self.unexpected("the ability's operations").into());
        };
        let column = first.column;
        let saved = (self.modes.limit, self.modes.allow);
        self.modes.limit = Some(column);
        let result = loop {
            self.modes.allow = Some(self.pos);
            let op = (|| -> Result<()> {
                let start = self.mark();
                self.lower("an operation name")?;
                self.expect(Tok::Colon, "`:`")?;
                self.expr_inline()?;
                self.node(start, NodeKind::AbilityOp);
                Ok(())
            })();
            if let Err(e) = op {
                break Err(e);
            }
            if !self.starts_line_at(column) {
                break Ok(());
            }
        };
        (self.modes.limit, self.modes.allow) = saved;
        result
    }

    /// Whether the next token starts a line at exactly `column`.
    pub(super) fn starts_line_at(&self, column: u32) -> bool {
        self.tokens
            .get(self.pos)
            .is_some_and(|t| t.line_start && t.column == column)
    }

    /// `(x y : A)`, with any attributes before the names (which only a
    /// constructor's field may have: the callers refuse them elsewhere).
    pub(super) fn binder(&mut self) -> Result<BinderRead> {
        let binder = self.binder_with_default()?;
        if let Some(default) = binder.default {
            return Err(
                error(self.lowered_span(default), declarations::DEFAULT_PLACES)
                    .with_note(
                        "a definition's explicit parameters, `def range (step: Nat := 1)`, a \
                     record's fields, `{ step: Nat := 1 }`, and a constructor's, \
                     `| Circle (id: Text := \"a\")`, can have one; a function type can't",
                    )
                    .into(),
            );
        }
        Ok(binder)
    }

    /// `(x y : A)`, or with a default value, `(x y : A := v)`, which only a
    /// constructor's field may have (docs/proposals/named-arguments.md
    /// §5.1).
    pub(super) fn binder_with_default(&mut self) -> Result<BinderRead> {
        let mark = self.mark();
        self.expect(Tok::LParen, "`(`")?;
        let attribute = self.attributes()?;
        let first_name = self.lower("a name")?.span;
        while let Some(Tok::Lower(_)) = self.peek() {
            self.lower("a name")?;
        }
        self.expect(Tok::Colon, "`:`")?;
        let ty = self.mark();
        self.binder_type()?;
        let ty = (ty, self.mark());
        let default_start = self.mark();
        let default = if self.eat(&Tok::ColonEq) {
            let value = self.mark();
            self.expr()?;
            self.node(default_start, NodeKind::Default);
            Some((value, self.mark()))
        } else {
            None
        };
        self.expect(Tok::RParen, "`)`")?;
        self.node(mark, NodeKind::Binder);
        Ok(BinderRead {
            attribute,
            auto: false,
            nameless: false,
            first_name,
            ty,
            default,
        })
    }

    /// A binder's type, after its `:`. An ability row is written only on a
    /// result type (D1141 (d)), so `{…} T` here, braces followed by a type,
    /// is refused with what to write instead, rather than read as a record
    /// literal applied to `T` (SW-908): `{} Nat` gave "can't tell which
    /// record type this literal is", `{IO} Nat` "expected `|` and the
    /// fields to update".
    pub(super) fn binder_type(&mut self) -> Result<()> {
        self.allow_brace_at_block_column();
        if self.peek() == Some(&Tok::LBrace)
            && let close = self.matching[self.pos]
            && close != NO_PARTNER
            && self.tokens.get(close as usize + 1).is_some_and(|t| {
                matches!(
                    t.tok,
                    Tok::Upper(_)
                        | Tok::Lower(_)
                        | Tok::LParen
                        | Tok::LBracket
                        | Tok::TypeU
                        | Tok::Prop
                )
            })
        {
            let span = self.tokens[self.pos]
                .span
                .to(self.tokens[close as usize].span);
            let note = if close as usize == self.pos + 1 {
                "a row written `{}` is no row: `{} Nat` is `Nat`, so write the type without it"
            } else {
                "a computation type is written only as a result type: to take a computation, \
                 take a function returning it, as in `(c: () -> {IO} Nat)`"
            };
            return Err(Diagnostic::error(
                "E-PARSE",
                "an ability row can't be written in a parameter's type",
            )
            .with_label(span, "this `{…}` is an ability row")
            .with_note(note)
            .into());
        }
        self.expr()
    }

    // Expressions, loosest-binding first
}
