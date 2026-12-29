//! Names (lowercase, uppercase, parameter and definition names), and the
//! `namespace` and `import` lines.

use super::*;

impl<'t> Parser<'t> {
    /// A lowercase name that's bound here, so it can't be qualified.
    pub(super) fn lower(&mut self, what: &str) -> Result<&'t Token> {
        let name = self.lower_q(what)?;
        unqualified(name)?;
        Ok(name)
    }

    /// A parameter's name: like `lower`, but says why an uppercase name isn't one.
    pub(super) fn param_name(&mut self) -> Result<&'t Token> {
        if let Some(Tok::Upper(text)) = self.peek() {
            if let Some(note) = self.interface_note(text) {
                return Err(self.unexpected("a parameter's name").with_note(note).into());
            }
            return Err(self
                .unexpected("a parameter's name")
                .with_note(format!(
                    "parameter names start with a lowercase letter; an uppercase name such as \
                 `{text}` is a constructor"
                ))
                .into());
        }
        if self.peek() == Some(&Tok::Underscore) {
            return Err(self
                .unexpected("a parameter's name")
                .with_note(
                    "a definition's parameter always has a name, which its callers may write \
                     (`f (count := 1)`): give one that isn't used any name, such as `_count`",
                )
                .into());
        }
        // `((x, y): Point)` or `({ x, y }: Point)`: a pattern, which a
        // definition's parameter can't be (SW-950).
        if matches!(self.peek(), Some(Tok::LParen | Tok::LBrace)) {
            return Err(self
                .unexpected("a parameter's name")
                .with_note(
                    "a definition's parameter is a name, not a pattern: name it, `(point: \
                     Point)`, and take it apart in the body with `let (x, y) := point` (or a \
                     `match`); a lambda's parameter can be a pattern, as in `((x, y)) => …`",
                )
                .into());
        }
        self.lower("a parameter's name")
    }

    /// For `[Ord a]`, at its `Ord`, as other languages ask for an interface:
    /// how it is asked for here. Only for a name with something after it: a
    /// type alone, `[A]`, is more likely a type parameter.
    #[cold]
    fn interface_note(&self, name: &str) -> Option<String> {
        let open = self.pos.checked_sub(1)?;
        let close = *self.matching.get(open)?;
        if self.tokens[open].tok != Tok::LBracket || close == NO_PARTNER {
            return None;
        }
        let (first, after) = (self.pos, self.pos + 1);
        let close = close as usize;
        if after >= close
            || self.tokens[after..close]
                .iter()
                .any(|t| t.tok == Tok::Colon)
        {
            return None;
        }
        // Another language's name for the interface of `==`; here `Std.Eq` is
        // a namespace.
        let interface = if name == "Eq" { "DecEq" } else { name };
        let start = self.tokens[first].span.end as usize;
        let rest = self
            .source
            .get(start..self.tokens[close].span.start as usize)?;
        let parameter = format!(
            "`[auto {}: {interface}{}]`",
            crate::dictionary_name(interface),
            rest.trim_end()
        );
        Some(match name {
            "Eq" => format!(
                "the interface of the types whose values `==` compares is `DecEq`, and a function \
                 asks for it with a parameter that has a name and is `auto`: {parameter}"
            ),
            _ => format!(
                "a function asks for an interface with a parameter that has a name and is `auto`: \
                 {parameter}"
            ),
        })
    }

    /// A lowercase name, possibly qualified: `length` or `List.length`.
    pub(super) fn lower_q(&mut self, what: &str) -> Result<&'t Token> {
        match self.peek() {
            Some(Tok::Lower(_)) => Ok(self.bump()),
            _ => Err(self.unexpected_name(what).into()),
        }
    }

    pub(super) fn def_name(&mut self) -> Result<&'t Token> {
        match self.peek() {
            Some(Tok::Upper(_)) => self.upper_q("a name"),
            _ => self.lower_q("a name"),
        }
    }

    /// The error for the `.` after `name`, the name of a definition, which ends
    /// at its first part with a small letter: why no more can follow, and two
    /// names that can be used. Nothing where no name follows the `.`.
    #[cold]
    #[inline(never)]
    pub(super) fn no_dot_after(&self, name: &Token) -> Result<()> {
        let Some(Tok::Lower(rest) | Tok::Upper(rest)) = self.peek_at(1) else {
            return Ok(());
        };
        let text = name_text(name);
        let (before, last) = match text.rsplit_once('.') {
            Some((before, last)) => (format!("{before}."), last),
            None => (String::new(), text),
        };
        Err(error(
            self.here(),
            format!("the name `{text}` can't be followed by a `.`"),
        )
        .with_note(format!(
            "what is before a `.` in a declared name is a type or a namespace, and starts with a \
             capital letter: write `{before}{}.{rest}`, or a name of one word, `{before}{last}{}`",
            capitalised(last),
            capitalised(rest),
        ))
        .into())
    }

    /// An uppercase name that's declared here, so it can't be qualified.
    pub(super) fn upper(&mut self, what: &str) -> Result<&'t Token> {
        let name = self.upper_q(what)?;
        unqualified(name)?;
        Ok(name)
    }

    /// Whether a constructor pattern starts here: an uppercase name, or
    /// `Quot.mk`. `Quot.mk` isn't a constructor (a quotient can't be matched
    /// on), but it's read as one so that the elaborator can say why, rather
    /// than the parser refusing a qualified name
    /// (docs/proposals/map-equality.md §7.6, R2).
    pub(super) fn ctor_ahead(&self) -> bool {
        match self.peek() {
            Some(Tok::Upper(_)) => true,
            Some(Tok::Lower(text)) => text == "Quot.mk",
            _ => false,
        }
    }

    /// The name of a constructor pattern, once [`Self::ctor_ahead`] has
    /// said one starts here.
    pub(super) fn ctor_name(&mut self) -> Result<&'t Token> {
        match self.peek() {
            Some(Tok::Lower(_)) => self.lower_q("a constructor"),
            _ => self.upper_q("a constructor"),
        }
    }

    /// An uppercase name, possibly qualified: `Cons` or `List.Cons`.
    pub(super) fn upper_q(&mut self, what: &str) -> Result<&'t Token> {
        match self.peek() {
            Some(Tok::Upper(_)) => Ok(self.bump()),
            _ => Err(self.unexpected(what).into()),
        }
    }

    // Declarations

    /// `namespace Day05`: the namespace a file's declarations go in. Its
    /// name, for messages.
    pub(super) fn namespace(&mut self) -> Result<&'t str> {
        self.expect(Tok::KwNamespace, "`namespace`")?;
        match self.peek() {
            Some(Tok::Upper(text)) => {
                self.bump();
                Ok(text)
            }
            Some(Tok::Lower(_)) => Err(error(
                self.here(),
                "each part of a namespace's name starts with a capital letter",
            )
            .into()),
            _ => Err(self.unexpected("a namespace, such as `Day05`").into()),
        }
    }

    /// `import List (map, filter)`: a namespace, then the names to use from
    /// it, at least one; or `import List (..)` for all of them.
    pub(super) fn import(&mut self) -> Result<()> {
        self.expect(Tok::KwImport, "`import`")?;
        let path = match self.peek() {
            Some(Tok::Upper(text)) => {
                self.bump();
                text.as_str()
            }
            _ => return Err(self.unexpected("a namespace, such as `List`").into()),
        };
        if matches!(self.peek(), Some(Tok::Lower(word)) if word == "as") {
            return Err(self.import_as(path).into());
        }
        self.expect(Tok::LParen, "`(` and the names to import")?;
        let open = self.pos - 1;
        let mixed = |dots: Span, path: &str| {
            error(
                dots,
                format!(
                    "`..` imports everything from a namespace, so it goes on its own: `import {path} (..)`"
                ),
            )
            .with_note(format!(
                "everything but the namespaces inside `{path}`: for one of those, `Inner` say, \
                 write a second line, `import {path} (Inner)`"
            ))
        };
        if self.peek() == Some(&Tok::DotDot) {
            let dots = self.here();
            self.bump();
            if self.peek() != Some(&Tok::RParen) {
                return Err(mixed(dots, path).into());
            }
        } else {
            let mut items = 0;
            loop {
                match self.peek() {
                    Some(Tok::Lower(text) | Tok::Upper(text)) if !text.contains('.') => {
                        let item = self.mark();
                        self.bump();
                        if self.peek() == Some(&Tok::Dot) {
                            return Err(self.import_qualified(path, text, self.pos).into());
                        }
                        self.import_alias(text)?;
                        self.node(item, NodeKind::ImportItem);
                        items += 1;
                    }
                    Some(Tok::Lower(text) | Tok::Upper(text)) if extension_item(text) => {
                        let item = self.mark();
                        self.bump();
                        self.import_alias(short_name(text))?;
                        self.node(item, NodeKind::ImportItem);
                        items += 1;
                    }
                    Some(Tok::Lower(text) | Tok::Upper(text)) => {
                        return Err(self.import_qualified(path, text, self.pos + 1).into());
                    }
                    Some(Tok::DotDot) if items > 0 => {
                        return Err(mixed(self.here(), path).into());
                    }
                    Some(Tok::TypeU | Tok::Prop) => {
                        return Err(self
                            .unexpected("a name to import")
                            .with_note(
                                "leave it out of the import: it is part of the language and \
                                 means the same in every file",
                            )
                            .into());
                    }
                    // A tactic, say, looked for in `Std`. On a line of its own
                    // it starts what follows an import left open.
                    Some(tok) if tok.keyword().is_some() && !self.tokens[self.pos].line_start => {
                        let word = tok.keyword().unwrap_or_default();
                        return Err(self
                            .unexpected("a name to import")
                            .with_note(format!(
                                "leave it out of the import: `{word}` is a keyword, which means \
                                 the same in every file"
                            ))
                            .into());
                    }
                    _ => {
                        let missing = self.unexpected("a name to import");
                        return Err(self.in_list_from(open, missing).into());
                    }
                }
                if !self.eat(&Tok::Comma) {
                    break;
                }
            }
        }
        if !self.eat(&Tok::RParen) {
            let missing = self.unexpected("`)`");
            return Err(self.in_list_from(open, missing).into());
        }
        Ok(())
    }

    /// `error`, met at the cursor inside an import's list, with a label where
    /// the list opened (token `open`) if that is on an earlier line.
    fn in_list_from(&self, open: usize, error: Diagnostic) -> Diagnostic {
        let read = self.tokens.len().min(self.pos + 1);
        let at = self.tokens[open].span;
        // A list that nothing closes has a label there already.
        if self.tokens[open + 1..read].iter().any(|t| t.line_start)
            && !error.labels.iter().any(|label| label.span == at)
        {
            error.with_label(at, "the list opened here")
        } else {
            error
        }
    }

    /// `import A (B.c)` writes an item's namespace inside the brackets:
    /// the form that works puts it in the import's path, `import A.B (c)`.
    /// `first` is the item as written, and `from` is the token after it
    /// (a `.` when the source spaced the parts out).
    pub(super) fn import_qualified(&self, path: &str, first: &str, mut from: usize) -> Diagnostic {
        let mut written = first.to_string();
        while self.tokens.get(from).is_some_and(|t| t.tok == Tok::Dot) {
            let Some(Tok::Lower(part) | Tok::Upper(part)) =
                self.tokens.get(from + 1).map(|t| &t.tok)
            else {
                break;
            };
            written.push('.');
            written.push_str(part);
            from += 2;
        }
        let (namespace, item) = match written.rsplit_once('.') {
            Some((namespace, item)) => (namespace.to_string(), item.to_string()),
            None => (String::new(), written.clone()),
        };
        self.unexpected("a name to import").with_note(format!(
            "an item of a namespace is imported with the namespace in the path before the \
             brackets: `import {path}.{namespace} ({item})`"
        ))
    }

    /// After an import's item `name`: `as y`, the name it has in this file.
    /// A name and its alias both start with a capital letter, or neither
    /// does, since that says what kind of name it is.
    pub(super) fn import_alias(&mut self, name: &str) -> Result<()> {
        if !matches!(self.peek(), Some(Tok::Lower(word)) if word == "as") {
            return Ok(());
        }
        self.bump();
        let alias = match self.peek() {
            Some(Tok::Lower(text) | Tok::Upper(text)) if !text.contains('.') => text,
            _ => {
                return Err(self
                    .unexpected("the name to use instead, as in `x as y`")
                    .into());
            }
        };
        let upper = |n: &str| n.starts_with(|c: char| c.is_ascii_uppercase());
        if upper(name) != upper(alias) {
            let (case, example) = if upper(name) {
                ("a capital letter", "`Tree as T`")
            } else {
                ("a lower-case letter", "`length as len`")
            };
            return Err(Diagnostic::error(
                "E-PARSE",
                format!("`{name}` starts with {case}, so its new name must too"),
            )
            .with_label(
                self.here(),
                format!("`{alias}` would change what kind of name it is"),
            )
            .with_note(format!(
                "a type, ability or namespace is written with a capital letter, and a function \
                 or theorem without one: e.g. {example}"
            ))
            .into());
        }
        self.bump();
        Ok(())
    }

    /// `import M as A`, which isn't Stitchwort: what to write instead
    /// (docs/proposals/import-aliases.md, D2072). The cursor is at `as`.
    pub(super) fn import_as(&self, path: &str) -> Diagnostic {
        let at = self.here();
        let alias = match self.tokens.get(self.pos + 1).map(|t| &t.tok) {
            Some(Tok::Upper(a) | Tok::Lower(a)) => Some(a.as_str()),
            _ => None,
        };
        let d = Diagnostic::error(
            "E-PARSE",
            "`import M as A` isn't Stitchwort: a namespace is imported as an item of the \
             namespace above it",
        )
        .with_label(at, "`as` goes inside the brackets, after an item");
        match (path.rsplit_once('.'), alias) {
            (Some((parent, last)), Some(alias)) if alias != last => d.with_note(format!(
                "to write `{alias}.x` for `{path}.x`: `import {parent} ({last} as {alias})`; \
                 or `import {parent} ({last})` to write `{last}.x`"
            )),
            (Some((parent, last)), _) => d.with_note(format!(
                "to write `{last}.x` for `{path}.x`: `import {parent} ({last})`"
            )),
            (None, _) => d.with_note(format!(
                "`{path}` is a root namespace, which has no other name: write `{path}.x` (no \
                 import needed in a project), or import names, `import {path} (x)`, `import \
                 {path} (x as y)` or `import {path} (..)`"
            )),
        }
    }
}

/// `text` with a capital first letter.
fn capitalised(text: &str) -> String {
    let mut chars = text.chars();
    match chars.next() {
        Some(first) => first.to_uppercase().chain(chars).collect(),
        None => String::new(),
    }
}
