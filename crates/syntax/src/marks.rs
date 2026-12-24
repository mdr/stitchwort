//! Marks: `@[json]` on a type gives it an instance of the format's
//! interface (`Std.Json.Codec`), holding the type's description
//! (`Std.Described`; docs/proposals/deriving-from-shape.md §5, stage 2).
//!
//! The instance is written here as source, in two steps. When a file is
//! parsed to be checked, [`expand`] notes each marked type
//! ([`Module::marked`]) and leaves a placeholder for its instance after it:
//! the instance's signature, without equations. The elaborator orders the
//! placeholder as the instance it stands for, and at its turn, with the
//! type checked, asks [`generate`] for the definitions and checks them as
//! any definitions (`stitchwort_elab`, `derive_mark.rs`); the kernel sees
//! nothing new. What needs the checked type comes from there: which fields
//! are proofs, and that each field has a codec, which it asks before
//! generating.
//!
//! [`MARKS`] is the one place that names a format. A library's own mark
//! (`attribute row derives Sql.Row`, not built) would add a row to it:
//! [`expand`] is where a mark is recognised on a type, so a table filled
//! from a library's declarations has to be known by then, or the
//! recognising has to move to where the elaborator notes the placeholders
//! (`note_marked` in its `module.rs`).
//!
//! For `@[json] type T (a: Type) = …` the declarations are, each under
//! `[a: _] -> [auto %json%a: Std.Json.Codec a] ->`,
//!
//! ```text
//! T.%json%field%NAME : Std.Described F := Std.Json.Codec.described
//! T.%json%shape : Std.Described.Shape
//! T.%json%to    : T a -> Std.Described.Data
//! T.%json%from  : Std.Described.Data -> Std.Result (T a) Std.Described.Refusal
//! instance T.%instJson : Std.Json.Codec (T a)
//! ```
//!
//! one `field` for each data field, of type `F`: its description comes
//! from its type's instance, found there, so a type without one is an
//! error at that field (`E-MARK-FIELD`, which the elaborator gives before
//! generating). A proof field has no data, and `from` decides it again.
//! Where a field holds `T a` itself, in lists and options, it gets no
//! `field`: `to` and `from` call themselves, through functions for each
//! list (`T.%json%items1`, `T.%json%read1`, `T.%json%from1`) and option
//! (`T.%json%to2`, `T.%json%from2`), numbered as they are met.
//!
//! `%` keeps every name out of source's reach. Each generated expression
//! is at the mark's span, or at the field's type where it is about one
//! field, so an error in it points at what the user wrote.

use std::collections::BTreeMap;

use num_bigint::BigUint;

use crate::ast::{Attribute, Binder, Bracket, CtorDecl, Decl, Expr, Module, Name, NodeId, Pattern};
use crate::{Diagnostic, Span};

/// A mark: an attribute on a type that asks for an instance of a format's
/// interface, and the attributes that go with it.
#[derive(Debug)]
pub struct Mark {
    /// The attribute on the type: `json`.
    pub name: &'static str,
    /// The interface an instance is generated for, whose one field,
    /// `described`, holds a `Std.Described`.
    pub interface: &'static str,
    /// On a field or a constructor: the name the format writes.
    pub rename: &'static str,
    /// On a union: the key that says which constructor a value is.
    pub tag: &'static str,
    /// The tag key without that attribute.
    pub default_tag: &'static str,
    /// Field attributes that choose a named codec for a field of a type
    /// that has no instance: the attribute, the field's type, the codec.
    pub codecs: &'static [(&'static str, &'static str, &'static str)],
}

/// Every mark. The standard library's JSON is the only one so far.
pub const MARKS: &[Mark] = &[Mark {
    name: "json",
    interface: "Std.Json.Codec",
    rename: "json.name",
    tag: "json.tag",
    default_tag: "tag",
    codecs: &[
        ("json.text", "Nat", "Std.Json.text"),
        ("json.text", "Int", "Std.Json.intText"),
        ("json.digits", "Nat", "Std.Json.digits"),
        ("json.digits", "Int", "Std.Json.intDigits"),
    ],
}];

impl Mark {
    /// The mark an attribute named `name` belongs to: its own name, or one
    /// of its field, constructor or type attributes.
    pub fn of(name: &str) -> Option<&'static Mark> {
        MARKS.iter().find(|m| {
            m.name == name
                || m.rename == name
                || m.tag == name
                || m.codecs.iter().any(|(a, ..)| *a == name)
        })
    }

    /// Whether `name` is one of the mark's attributes that choose a codec.
    pub fn chooses_codec(&self, name: &str) -> bool {
        self.codecs.iter().any(|(a, ..)| *a == name)
    }

    /// The generated instance's name for the type called `ty`.
    pub fn instance_name(&self, ty: &str) -> String {
        format!("{ty}.%inst{}", capitalised(self.name))
    }

    /// The mark that gave the instance called `instance`, if one did.
    pub fn of_instance(instance: &str) -> Option<&'static Mark> {
        MARKS
            .iter()
            .find(|m| instance.ends_with(&m.instance_name("")))
    }

    /// The prefix of the generated functions' names for the type `ty`.
    fn prefix(&self, ty: &str) -> String {
        format!("{ty}.%{}%", self.name)
    }
}

fn capitalised(text: &str) -> String {
    let mut chars = text.chars();
    match chars.next() {
        Some(c) => c.to_uppercase().chain(chars).collect(),
        None => String::new(),
    }
}

fn attr<'a>(attrs: &'a [Attribute], name: &str) -> Option<&'a Attribute> {
    attrs.iter().find(|a| a.name.text == name)
}

/// A marked type, kept from the parse for the elaborator, which generates
/// the type's instance once the type is checked ([`generate`]).
#[derive(Clone, Debug)]
pub struct Marked {
    pub mark: &'static Mark,
    /// The type's declaration.
    pub decl: Decl,
    /// Where the mark is written.
    pub at: Span,
    /// The declaration's source, and where in the file it starts: the
    /// generated code quotes a proof field's proposition, and names clash
    /// or not as they are written.
    text: String,
    base: u32,
}

impl Marked {
    /// The type's name, as its declaration writes it.
    pub fn name(&self) -> &Name {
        match &self.decl {
            Decl::Data { name, .. } => name,
            _ => unreachable!("a mark is on a data type"),
        }
    }

    /// The name of the placeholder for the type's instance.
    pub fn instance_name(&self) -> String {
        self.mark.instance_name(&self.name().text)
    }
}

/// What a mark generates for a type: definitions, in groups that are
/// defined together, in order, and then the instance's equations.
pub struct Generated {
    pub groups: Vec<Vec<(Decl, Vec<Decl>)>>,
    pub instance: Vec<Decl>,
}

/// What a field is, which only the checked type tells.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FieldKind {
    Proof,
    /// Data, with the marked type itself somewhere in its type.
    HoldsItself,
    Data,
}

/// The source of the instance `marked` asks for. `kind(c, k)` says what
/// field `k` of constructor `c` is.
pub fn generate(marked: &Marked, kind: &dyn Fn(usize, usize) -> FieldKind) -> Res<Generated> {
    let mut definitions = Gen::new(marked, kind)?.declarations()?;
    let (.., instance) = definitions.pop().expect("the instance is generated last");
    let mut parts: BTreeMap<Part, Vec<(Decl, Vec<Decl>)>> = BTreeMap::new();
    for (part, signature, equations) in definitions {
        parts.entry(part).or_default().push((signature, equations));
    }
    let mut groups = Vec::new();
    for (part, definitions) in parts {
        if part == Part::Field {
            groups.extend(definitions.into_iter().map(|d| vec![d]));
        } else {
            groups.push(definitions);
        }
    }
    Ok(Generated { groups, instance })
}

/// Notes each marked type of `module` in [`Module::marked`], with a
/// placeholder for its instance after it among the declarations: a
/// signature without equations, which the elaborator fills in at its turn
/// in the module's order ([`generate`]). `text` is the file's source.
/// Returns the errors found in how a mark is used.
pub fn expand(module: &mut Module, text: &str) -> Vec<Diagnostic> {
    let mut errors = Vec::new();
    let mut out = Vec::with_capacity(module.decls.len());
    for decl in std::mem::take(&mut module.decls) {
        let mut placeholder = None;
        if let Decl::Data {
            attrs, ctors, name, ..
        } = &decl
        {
            for mark in MARKS {
                if let Some(at) = attr(attrs, mark.name) {
                    let from = attrs
                        .iter()
                        .map(|a| a.span.start)
                        .chain([decl.span().start])
                        .min()
                        .unwrap_or(0);
                    let marked = Marked {
                        mark,
                        decl: decl.clone(),
                        at: at.span,
                        text: text
                            .get(from as usize..decl.span().end as usize)
                            .unwrap_or_default()
                            .to_string(),
                        base: from,
                    };
                    match Gen::new(&marked, &|_, _| FieldKind::Data) {
                        Ok(mut generator) => {
                            placeholder = Some(generator.instance_signature());
                            module.marked.push(marked);
                        }
                        Err(error) => {
                            module.refused_marks.push(Name {
                                text: name.text.clone(),
                                span: at.span,
                            });
                            errors.push(*error);
                        }
                    }
                    continue;
                }
                let inside = ctors
                    .iter()
                    .flat_map(|c| c.attrs.iter().chain(c.fields.iter().flat_map(|f| &f.attrs)));
                let stray = attrs
                    .iter()
                    .chain(inside)
                    .find(|a| Mark::of(&a.name.text).is_some_and(|m| std::ptr::eq(m, mark)));
                if let Some(stray) = stray {
                    errors.push(
                        Diagnostic::error(
                            "E-MARK",
                            format!(
                                "`{}` means nothing here: `{}` isn't marked `@[{}]`",
                                stray.name.text, name.text, mark.name
                            ),
                        )
                        .with_label(stray.span, "says how the type's form is written")
                        .with_label(name.span, format!("not marked `@[{}]`", mark.name))
                        .with_note(format!(
                            "write `@[{}]` before `type {}`, or remove `{}`",
                            mark.name, name.text, stray.name.text
                        )),
                    );
                }
            }
        }
        out.push(decl);
        out.extend(placeholder);
    }
    module.decls = out;
    errors
}

type Res<T> = Result<T, Box<Diagnostic>>;

/// The parts of what a mark generates, in the order they are defined: each
/// uses only itself and those before it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Part {
    /// A data field's description, from its type's instance. Each stands
    /// alone.
    Field,
    /// The functions to data. They call each other where the type holds
    /// itself.
    To,
    /// The shape. It holds the defaults as data, so where a field that
    /// holds the type has one (`inside: List Folder := []`), it calls the
    /// functions to data.
    Shape,
    /// The functions back, which call each other as those to data do.
    From,
    /// The instance itself.
    Instance,
}

/// A generated definition: its part, its signature and its equations.
type Definition = (Part, Decl, Vec<Decl>);

/// How a field holds the marked type itself.
enum Holds {
    /// `T a`, with the type's own parameters.
    Itself,
    List(Box<Holds>),
    Option(Box<Holds>),
}

/// A field of a constructor, as the generated code treats it.
enum Kind {
    /// A proof, decided again on reading: its proposition as written.
    Proof(String),
    /// Data whose description is the expression (cheap: a name or a
    /// projection of one).
    Data(Expr),
    /// The marked type again, inside lists and options.
    Recursive(Box<Recursive>),
}

/// For a field that holds the marked type: the way to its data, the
/// function back, and its shape.
struct Recursive {
    to: To,
    from: Expr,
    shape: Expr,
}

/// How a value that holds the marked type becomes data.
#[derive(Clone)]
enum To {
    /// By this function.
    Function(Expr),
    /// A list: `DList` of what this function gives, the items' data. Not a
    /// function of its own, so that every call in the group is on a part
    /// of what the caller was given, as the termination check asks.
    Items(Expr),
}

struct Gen<'a> {
    mark: &'static Mark,
    /// Where the mark is written: the span of everything generated that
    /// isn't about one field.
    span: Span,
    text: &'a str,
    name: &'a Name,
    params: &'a [Binder],
    ctors: &'a [CtorDecl],
    record: bool,
    new_type: bool,
    attrs: &'a [Attribute],
    /// Where `text` starts in the file.
    base: u32,
    /// What field `k` of constructor `c` is.
    field_kind: &'a dyn Fn(usize, usize) -> FieldKind,
    /// The definitions made so far.
    definitions: Vec<Definition>,
    /// How many pairs of list and option functions there are.
    helpers: usize,
}

impl<'a> Gen<'a> {
    fn new(marked: &'a Marked, field_kind: &'a dyn Fn(usize, usize) -> FieldKind) -> Res<Gen<'a>> {
        let (mark, decl, span, text) = (marked.mark, &marked.decl, marked.at, &marked.text);
        let Decl::Data {
            name,
            params,
            auto_params,
            indices,
            ctors,
            record,
            interface,
            new_type,
            attrs,
            ..
        } = decl
        else {
            unreachable!("a mark is on a data type")
        };
        let refuse = |why: &str, note: &str| {
            Err(Box::new(
                Diagnostic::error(
                    "E-MARK",
                    format!("`{}` can't be marked `@[{}]`: {why}", name.text, mark.name),
                )
                .with_label(span, "marked here")
                .with_note(note.to_string()),
            ))
        };
        if *interface {
            return refuse(
                "it is an interface",
                "an interface's values are found by type, not written out",
            );
        }
        if !indices.is_empty() {
            return refuse(
                "it has indices",
                "nothing of an index exists when the program runs, so a reader couldn't choose it",
            );
        }
        if auto_params.iter().any(|a| *a) {
            return refuse(
                "it has an `auto` parameter",
                "give it a conversion by hand: an instance of the format's interface",
            );
        }
        if ctors
            .iter()
            .any(|c| c.implicit.iter().any(|i| *i) || c.result.is_some())
        {
            return refuse(
                "a constructor has an implicit field or its own result type",
                "give it a conversion by hand: an instance of the format's interface",
            );
        }
        Ok(Gen {
            mark,
            span,
            text,
            name,
            params,
            ctors,
            record: *record,
            new_type: new_type.is_some(),
            attrs,
            base: marked.base,
            field_kind,
            definitions: Vec::new(),
            helpers: 0,
        })
    }

    // Small builders. Everything is at `self.span` unless it is given one.

    fn n(&self, text: &str) -> Name {
        Name {
            text: text.to_string(),
            span: self.span,
        }
    }

    fn var(&self, text: &str) -> Expr {
        Expr::Var(self.n(text))
    }

    fn app(&self, head: Expr, args: Vec<Expr>) -> Expr {
        args.into_iter()
            .fold(head, |f, a| Expr::App(Box::new(f), Box::new(a)))
    }

    fn call(&self, head: &str, args: Vec<Expr>) -> Expr {
        self.app(self.var(head), args)
    }

    fn str(&self, text: &str) -> Expr {
        Expr::Str(text.to_string(), self.span)
    }

    fn field(&self, of: Expr, name: &str) -> Expr {
        Expr::Field(Box::new(of), self.n(name), NodeId::fresh())
    }

    fn lam(&self, x: &Name, body: Expr) -> Expr {
        Expr::Lam(vec![x.clone()], Box::new(body), self.span)
    }

    fn list(&self, items: Vec<Expr>) -> Expr {
        Expr::List(items, self.span)
    }

    fn list_pattern(&self, items: Vec<Pattern>) -> Pattern {
        items
            .into_iter()
            .rev()
            .fold(Pattern::Nil(self.span), |rest, item| {
                Pattern::Cons(Box::new(item), Box::new(rest), self.span)
            })
    }

    /// `DCase index [fields…]` as an expression.
    fn case(&self, index: usize, fields: Vec<Expr>) -> Expr {
        self.call(
            "Std.Described.Data.DCase",
            vec![
                Expr::Num(BigUint::from(index), self.span),
                self.list(fields),
            ],
        )
    }

    /// `DCase index [fields…]` as a pattern.
    fn case_pattern(&self, index: usize, fields: Vec<Pattern>) -> Pattern {
        Pattern::Ctor(
            self.n("Std.Described.Data.DCase"),
            vec![
                Pattern::Num(BigUint::from(index), self.span),
                self.list_pattern(fields),
            ],
            self.span,
        )
    }

    /// The type itself, applied to its parameters: `T a b`.
    fn this(&self) -> Expr {
        self.call(
            &self.name.text,
            self.params
                .iter()
                .map(|p| Expr::Var(p.name.clone()))
                .collect(),
        )
    }

    /// `rest` under the type's parameters, and a codec for each that is a type.
    fn with_params(&self, rest: Expr) -> Expr {
        let pi = |name: Name, auto: bool, dom: Expr, cod: Expr| Expr::Pi {
            name,
            implicit: true,
            auto,
            dom: Box::new(dom),
            cod: Box::new(cod),
            span: self.span,
        };
        let mut ty = rest;
        for p in self.params.iter().rev() {
            if matches!(p.ty, Expr::Type(0, _)) {
                let dom = self.call(self.mark.interface, vec![Expr::Var(p.name.clone())]);
                ty = pi(
                    self.n(&format!("%{}%{}", self.mark.name, p.name.text)),
                    true,
                    dom,
                    ty,
                );
            }
        }
        for p in self.params.iter().rev() {
            ty = pi(p.name.clone(), false, p.ty.clone(), ty);
        }
        ty
    }

    /// `f` given the type's parameters by name, `f [a := a]`, for a
    /// generated definition whose type doesn't settle them.
    fn at_params(&self, f: Expr) -> Expr {
        self.params.iter().fold(f, |f, p| {
            let arg = Expr::NamedArg(
                p.name.clone(),
                Box::new(Expr::Var(p.name.clone())),
                self.span,
                Bracket::Square,
            );
            Expr::App(Box::new(f), Box::new(arg))
        })
    }

    fn signature(&mut self, part: Part, name: &str, ty: Expr) -> Name {
        let name = self.n(name);
        let signature = Decl::Signature {
            name: name.clone(),
            ty: self.with_params(ty),
            theorem: false,
            export: false,
            synonym: false,
            instance: part == Part::Instance,
            decreasing: None,
            opaque: false,
            unfolding: Vec::new(),
            defaults: Vec::new(),
            attrs: Vec::new(),
            syntax_error: None,
            span: self.span,
        };
        self.definitions.push((part, signature, Vec::new()));
        name
    }

    fn equation(&mut self, name: &Name, patterns: Vec<Pattern>, rhs: Expr) {
        let equation = Decl::Equation {
            name: name.clone(),
            patterns,
            guard: None,
            rhs: Some(rhs),
            arm: None,
            span: self.span,
        };
        let of = (self.definitions.iter_mut()).find(
            |(_, signature, _)| matches!(signature, Decl::Signature { name: n, .. } if n.text == name.text),
        );
        of.expect("a signature comes before its equations")
            .2
            .push(equation);
    }

    fn arrow(&self, dom: Expr, cod: Expr) -> Expr {
        Expr::Arrow(Box::new(dom), Box::new(cod))
    }

    fn data_ty(&self) -> Expr {
        self.var("Std.Described.Data")
    }

    /// `Std.Result of Std.Described.Refusal`.
    fn result_ty(&self, of: Expr) -> Expr {
        self.call("Std.Result", vec![of, self.var("Std.Described.Refusal")])
    }

    fn ok(&self, value: Expr) -> Expr {
        self.call("Std.Result.Ok", vec![value])
    }

    /// The source written at `span`.
    fn written(&self, span: Span) -> &'a str {
        let at = |offset: u32| offset.checked_sub(self.base).map(|o| o as usize);
        at(span.start)
            .zip(at(span.end))
            .and_then(|(start, end)| self.text.get(start..end))
            .unwrap_or("")
    }

    /// Whether the source at `span` has the word `name`.
    fn mentions(&self, span: Span, name: &str) -> bool {
        let is_word = |c: char| c.is_alphanumeric() || c == '_' || c == '\'' || c == '.';
        self.written(span)
            .split(|c: char| !is_word(c))
            .any(|word| word == name || word.strip_prefix(name).is_some_and(|r| r.starts_with('.')))
    }

    /// How `ty` holds the marked type, if it is the type itself, or lists
    /// and options of it.
    fn holds(&self, ty: &Expr) -> Option<Holds> {
        let mut head = ty;
        let mut args = Vec::new();
        while let Expr::App(f, a) = head {
            args.push(&**a);
            head = f;
        }
        args.reverse();
        let Expr::Var(name) = head else {
            return None;
        };
        if name.text == self.name.text {
            let same = args.len() == self.params.len()
                && args
                    .iter()
                    .zip(self.params)
                    .all(|(a, p)| matches!(a, Expr::Var(x) if x.text == p.name.text));
            return same.then_some(Holds::Itself);
        }
        let [item] = args.as_slice() else {
            return None;
        };
        match name.text.as_str() {
            "List" | "Std.List" => Some(Holds::List(Box::new(self.holds(item)?))),
            "Option" | "Std.Option" => Some(Holds::Option(Box::new(self.holds(item)?))),
            _ => None,
        }
    }

    /// The functions to data and back, and the shape, for a field that
    /// holds the type itself as `holds` says, of type `ty`.
    fn to_data(&self, to: &To, value: Expr) -> Expr {
        match to {
            To::Function(f) => self.app(f.clone(), vec![value]),
            To::Items(items) => self.call(
                "Std.Described.Data.DList",
                vec![self.app(items.clone(), vec![value])],
            ),
        }
    }

    fn recursive(&mut self, holds: &Holds, ty: &Expr) -> (To, Expr, Expr) {
        let prefix = self.mark.prefix(&self.name.text);
        let item_ty = |ty: &Expr| match ty {
            Expr::App(_, item) => (**item).clone(),
            other => other.clone(),
        };
        match holds {
            Holds::Itself => (
                To::Function(self.var(&format!("{prefix}to"))),
                self.var(&format!("{prefix}from")),
                self.call("Std.Described.Shape.SRef", vec![self.str(&self.name.text)]),
            ),
            Holds::List(inner) => {
                let inner_ty = item_ty(ty);
                let (to, from, shape) = self.recursive(inner, &inner_ty);
                self.helpers += 1;
                let k = self.helpers;
                let (x, xs) = (self.n("%x"), self.n("%xs"));
                let cons = |g: &Self| {
                    Pattern::Cons(
                        Box::new(Pattern::Var(x.clone())),
                        Box::new(Pattern::Var(xs.clone())),
                        g.span,
                    )
                };
                // Its items' data.
                let items_ty = self.arrow(ty.clone(), self.call("Std.List", vec![self.data_ty()]));
                let items = self.signature(Part::To, &format!("{prefix}items{k}"), items_ty);
                self.equation(&items, vec![Pattern::Nil(self.span)], self.list(Vec::new()));
                let rhs = self.call(
                    "Std.List.Cons",
                    vec![
                        self.to_data(&to, Expr::Var(x.clone())),
                        self.app(Expr::Var(items.clone()), vec![Expr::Var(xs.clone())]),
                    ],
                );
                self.equation(&items, vec![cons(self)], rhs);
                // The items from their data, the place of each in its refusal.
                let read_ty = self.arrow(
                    self.var("Std.Nat"),
                    self.arrow(
                        self.call("Std.List", vec![self.data_ty()]),
                        self.result_ty(ty.clone()),
                    ),
                );
                let read = self.signature(Part::From, &format!("{prefix}read{k}"), read_ty);
                let index = self.n("%i");
                self.equation(
                    &read,
                    vec![Pattern::Wildcard(self.span), Pattern::Nil(self.span)],
                    self.ok(self.list(Vec::new())),
                );
                let next = Expr::Binary(
                    crate::ast::BinOp::Add,
                    Box::new(Expr::Var(index.clone())),
                    Box::new(Expr::Num(BigUint::from(1u8), self.span)),
                    self.span,
                );
                let rhs = self.call(
                    "Std.Described.consItem",
                    vec![
                        Expr::Var(index.clone()),
                        self.app(from, vec![Expr::Var(x.clone())]),
                        self.app(Expr::Var(read.clone()), vec![next, Expr::Var(xs.clone())]),
                    ],
                );
                self.equation(&read, vec![Pattern::Var(index.clone()), cons(self)], rhs);
                // The list from one piece of data.
                let from_ty = self.arrow(self.data_ty(), self.result_ty(ty.clone()));
                let from = self.signature(Part::From, &format!("{prefix}from{k}"), from_ty);
                let pattern = Pattern::Ctor(
                    self.n("Std.Described.Data.DList"),
                    vec![Pattern::Var(xs.clone())],
                    self.span,
                );
                let rhs = self.app(
                    Expr::Var(read),
                    vec![
                        Expr::Num(BigUint::from(0u8), self.span),
                        Expr::Var(xs.clone()),
                    ],
                );
                self.equation(&from, vec![pattern], rhs);
                let rhs = self.call("Std.Described.notA", vec![self.str("List")]);
                self.equation(&from, vec![Pattern::Wildcard(self.span)], rhs);
                (
                    To::Items(Expr::Var(items)),
                    Expr::Var(from),
                    self.call("Std.Described.Shape.SList", vec![shape]),
                )
            }
            Holds::Option(inner) => {
                let inner_ty = item_ty(ty);
                let (to, from, shape) = self.recursive(inner, &inner_ty);
                self.helpers += 1;
                let k = self.helpers;
                let x = self.n("%x");
                let some = |g: &Self| {
                    Pattern::Ctor(
                        g.n("Std.Option.Some"),
                        vec![Pattern::Var(x.clone())],
                        g.span,
                    )
                };
                let to_ty = self.arrow(ty.clone(), self.data_ty());
                let to_name = self.signature(Part::To, &format!("{prefix}to{k}"), to_ty);
                let none = Pattern::Ctor(self.n("Std.Option.None"), Vec::new(), self.span);
                self.equation(&to_name, vec![none], self.case(0, Vec::new()));
                let rhs = self.case(1, vec![self.to_data(&to, Expr::Var(x.clone()))]);
                self.equation(&to_name, vec![some(self)], rhs);
                let from_ty = self.arrow(self.data_ty(), self.result_ty(ty.clone()));
                let from_name = self.signature(Part::From, &format!("{prefix}from{k}"), from_ty);
                self.equation(
                    &from_name,
                    vec![self.case_pattern(0, Vec::new())],
                    self.ok(self.var("Std.Option.None")),
                );
                let rhs = self.call(
                    "Std.Result.map",
                    vec![
                        self.app(from, vec![Expr::Var(x.clone())]),
                        self.var("Std.Option.Some"),
                    ],
                );
                self.equation(
                    &from_name,
                    vec![self.case_pattern(1, vec![Pattern::Var(x.clone())])],
                    rhs,
                );
                let rhs = self.call("Std.Described.notA", vec![self.str("Option")]);
                self.equation(&from_name, vec![Pattern::Wildcard(self.span)], rhs);
                (
                    To::Function(Expr::Var(to_name)),
                    Expr::Var(from_name),
                    self.call("Std.Described.Shape.SOption", vec![shape]),
                )
            }
        }
    }

    /// What field `k` of `ctor` is. A data field gets a definition of its
    /// own for its description, `T.%json%field%NAME`, so that a type with
    /// no codec is found there, once, at the field.
    fn kind(&mut self, c: usize, ctor: &CtorDecl, k: usize) -> Res<Kind> {
        let field = &ctor.fields[k];
        let ty_span = field.ty.span();
        let field_kind = (self.field_kind)(c, k);
        if field_kind == FieldKind::Proof {
            if let Some(a) = field
                .attrs
                .iter()
                .find(|a| Mark::of(&a.name.text).is_some())
            {
                return Err(Box::new(
                    Diagnostic::error(
                        "E-MARK-FIELD",
                        format!(
                            "`{}` can't be used on `{}`: it's a fact about the fields before it, \
                             which isn't written",
                            a.name.text, field.name.text
                        ),
                    )
                    .with_label(a.span, "on a proof")
                    .with_note("reading a value checks the fact again; there's nothing to name"),
                ));
            }
            return Ok(Kind::Proof(self.written(ty_span).to_string()));
        }
        let holds_itself = field_kind == FieldKind::HoldsItself;
        if holds_itself && let Some(holds) = self.holds(&field.ty) {
            let (to, from, shape) = self.recursive(&holds, &field.ty);
            return Ok(Kind::Recursive(Box::new(Recursive { to, from, shape })));
        }
        if holds_itself {
            return Err(Box::new(
                Diagnostic::error(
                    "E-MARK-FIELD",
                    format!(
                        "`{}` can't be marked `@[{}]`: its field `{}` holds `{}` in a way the \
                         mark can't follow",
                        self.name.text, self.mark.name, field.name.text, self.name.text
                    ),
                )
                .with_label(ty_span, "the type itself, inside another type")
                .with_label(self.span, "marked here")
                .with_note(format!(
                    "a marked type may hold itself directly, with the same parameters, and in \
                     `List` and `Option`; for anything else give `{}` an instance of `{}` by hand",
                    self.name.text,
                    self.mark
                        .interface
                        .strip_prefix("Std.")
                        .unwrap_or(self.mark.interface)
                )),
            ));
        }
        let chosen = field
            .attrs
            .iter()
            .find(|a| self.mark.chooses_codec(&a.name.text));
        let codec = chosen.and_then(|a| {
            let Expr::Var(ty) = &field.ty else {
                return None;
            };
            let ty = ty.text.strip_prefix("Std.").unwrap_or(&ty.text);
            let found = self
                .mark
                .codecs
                .iter()
                .find(|(x, t, _)| *x == a.name.text && *t == ty);
            found.map(|(.., codec)| *codec)
        });
        if let (Some(a), None) = (chosen, codec) {
            let types: Vec<String> = self
                .mark
                .codecs
                .iter()
                .filter(|(x, ..)| *x == a.name.text)
                .map(|(_, t, _)| format!("`{t}`"))
                .collect();
            return Err(Box::new(
                Diagnostic::error(
                    "E-MARK-FIELD",
                    format!(
                        "`{}` can't be used on `{}`: its type is `{}`",
                        a.name.text,
                        field.name.text,
                        self.written(ty_span)
                    ),
                )
                .with_label(a.span, "says how a number is written")
                .with_label(ty_span, "not a number it applies to")
                .with_note(format!(
                    "`{}` applies to a field whose type is written {} itself",
                    a.name.text,
                    types.join(" or ")
                )),
            ));
        }
        let described = match codec {
            Some(codec) => self.field(self.var(codec), "described"),
            None => Expr::Var(Name {
                text: format!("{}.described", self.mark.interface),
                span: ty_span,
            }),
        };
        let prefix = self.mark.prefix(&self.name.text);
        let name = if self.record {
            format!("{prefix}field%{}", field.name.text)
        } else {
            format!("{prefix}field%{}%{}", ctor.name.text, field.name.text)
        };
        let ty = self.call("Std.Described", vec![field.ty.clone()]);
        let name = self.signature(Part::Field, &name, ty);
        // At the field's type, so an error in it points there.
        let at = |decl: &mut Decl| {
            if let Decl::Signature { span, name, .. } | Decl::Equation { span, name, .. } = decl {
                *span = ty_span;
                name.span = ty_span;
            }
        };
        self.equation(&name, Vec::new(), described);
        let (_, signature, equations) = self.definitions.last_mut().expect("just made");
        at(signature);
        equations.iter_mut().for_each(at);
        Ok(Kind::Data(self.at_params(Expr::Var(name))))
    }

    /// The name a field or constructor has in the format.
    fn written_name(&self, attrs: &[Attribute], own: &str) -> String {
        attr(attrs, self.mark.rename)
            .and_then(|a| a.arg.as_ref())
            .map_or_else(|| own.to_string(), |(arg, _)| arg.clone())
    }

    fn clash(&self, what: &str, first: &Name, second: &Name, written: &str) -> Box<Diagnostic> {
        Box::new(
            Diagnostic::error(
                "E-MARK-NAME-CLASH",
                format!(
                    "{what} `{}` and `{}` of `{}` are both \"{written}\" in `@[{}]`'s form",
                    first.text, second.text, self.name.text, self.mark.name
                ),
            )
            .with_label(second.span, format!("also \"{written}\""))
            .with_label(first.span, format!("\"{written}\""))
            .with_note(format!(
                "a reader couldn't tell them apart: give one another name with `@[{} \"…\"]`",
                self.mark.rename
            )),
        )
    }

    /// The signature of the type's instance, which is also its
    /// placeholder among the module's declarations.
    fn instance_signature(&mut self) -> Decl {
        let instance_ty = self.call(self.mark.interface, vec![self.this()]);
        let name = self.mark.instance_name(&self.name.text);
        self.signature(Part::Instance, &name, instance_ty);
        let (_, signature, _) = self.definitions.last().expect("just made");
        signature.clone()
    }

    fn declarations(mut self) -> Res<Vec<Definition>> {
        let prefix = self.mark.prefix(&self.name.text);
        let ctors = self.ctors;
        let union = !self.record;
        let tag_key = attr(self.attrs, self.mark.tag)
            .and_then(|a| a.arg.as_ref())
            .map_or_else(|| self.mark.default_tag.to_string(), |(arg, _)| arg.clone());
        // Each constructor's fields, and the names the format writes.
        let mut kinds: Vec<Vec<Kind>> = Vec::new();
        let mut tags: Vec<(String, &Name)> = Vec::new();
        for (c, ctor) in ctors.iter().enumerate() {
            let tag = self.written_name(&ctor.attrs, &ctor.name.text);
            if union {
                if let Some((_, first)) = tags.iter().find(|(t, _)| *t == tag) {
                    return Err(self.clash("constructors", first, &ctor.name, &tag));
                }
                tags.push((tag, &ctor.name));
            }
            let mut ctor_kinds = Vec::new();
            let mut keys: Vec<(String, &Name)> = Vec::new();
            for (k, field) in ctor.fields.iter().enumerate() {
                let kind = self.kind(c, ctor, k)?;
                if let Some(Some(default)) = ctor.defaults.get(k)
                    && let Some(earlier) = ctor.fields[..k]
                        .iter()
                        .find(|earlier| self.mentions(default.span(), &earlier.name.text))
                {
                    return Err(Box::new(
                        Diagnostic::error(
                            "E-MARK-FIELD",
                            format!(
                                "`{}` can't be marked `@[{}]`: the default of its field `{}` \
                                 is worked out from `{}`",
                                self.name.text, self.mark.name, field.name.text, earlier.name.text
                            ),
                        )
                        .with_label(default.span(), "a default that needs another field")
                        .with_label(self.span, "marked here")
                        .with_note(format!(
                            "a field's default is part of the type's form, which is the same \
                             for every value: a reader is told it without having a value. Give \
                             `{}` a default that stands alone, or none",
                            field.name.text
                        )),
                    ));
                }
                if !matches!(kind, Kind::Proof(_)) {
                    let key = self.written_name(&field.attrs, &field.name.text);
                    if let Some((_, first)) = keys.iter().find(|(x, _)| *x == key) {
                        return Err(self.clash("fields", first, &field.name, &key));
                    }
                    if union && key == tag_key {
                        return Err(Box::new(
                            Diagnostic::error(
                                "E-MARK-NAME-CLASH",
                                format!(
                                    "field `{}` of `{}` is \"{key}\" in `@[{}]`'s form, which \
                                     is the key that says which constructor a value is",
                                    field.name.text, self.name.text, self.mark.name
                                ),
                            )
                            .with_label(field.name.span, format!("\"{key}\""))
                            .with_note(format!(
                                "give the field another name with `@[{} \"…\"]`, or the type \
                                 another key with `@[{} \"…\"]`",
                                self.mark.rename, self.mark.tag
                            )),
                        ));
                    }
                    keys.push((key, &field.name));
                }
                ctor_kinds.push(kind);
            }
            kinds.push(ctor_kinds);
        }
        let shape_of = |g: &Self, kind: &Kind| match kind {
            Kind::Data(described) => g.field(described.clone(), "shape"),
            Kind::Recursive(held) => held.shape.clone(),
            Kind::Proof(_) => unreachable!("a proof has no shape"),
        };
        let to_of = |g: &Self, kind: &Kind, value: Expr| match kind {
            Kind::Data(described) => g.app(g.field(described.clone(), "toData"), vec![value]),
            Kind::Recursive(held) => g.to_data(&held.to, value),
            Kind::Proof(_) => unreachable!("a proof has no data"),
        };
        let from_of = |g: &Self, kind: &Kind, data: Expr| match kind {
            Kind::Data(described) => g.app(g.field(described.clone(), "fromData"), vec![data]),
            Kind::Recursive(held) => g.app(held.from.clone(), vec![data]),
            Kind::Proof(_) => unreachable!("a proof has no data"),
        };

        // The shape.
        let shape_ty = self.var("Std.Described.Shape");
        let shape_name = self.signature(Part::Shape, &format!("{prefix}shape"), shape_ty);
        let fields_of = |g: &Self, c: usize| {
            let mut fields = Vec::new();
            for (k, field) in ctors[c].fields.iter().enumerate() {
                let kind = &kinds[c][k];
                if matches!(kind, Kind::Proof(_)) {
                    continue;
                }
                let key = g.written_name(&field.attrs, &field.name.text);
                let mut entries = vec![
                    (g.n("name"), g.str(&key)),
                    (g.n("shape"), shape_of(g, kind)),
                ];
                if let Some(Some(default)) = ctors[c].defaults.get(k) {
                    let data = to_of(g, kind, default.clone());
                    entries.push((g.n("default"), g.call("Std.Option.Some", vec![data])));
                }
                fields.push(Expr::Record {
                    base: None,
                    fields: entries,
                    span: g.span,
                });
            }
            g.list(fields)
        };
        let shape = if self.new_type {
            shape_of(&self, &kinds[0][0])
        } else if self.record {
            self.call(
                "Std.Described.Shape.SRecord",
                vec![self.str(&self.name.text), fields_of(&self, 0)],
            )
        } else {
            let alts = (0..ctors.len())
                .map(|c| Expr::Record {
                    base: None,
                    fields: vec![
                        (self.n("tag"), self.str(&tags[c].0)),
                        (self.n("fields"), fields_of(&self, c)),
                    ],
                    span: self.span,
                })
                .collect();
            self.call(
                "Std.Described.Shape.SUnion",
                vec![
                    self.str(&self.name.text),
                    self.str(&tag_key),
                    self.list(alts),
                ],
            )
        };
        self.equation(&shape_name, Vec::new(), shape);

        // To data.
        let to_ty = self.arrow(self.this(), self.data_ty());
        let to_name = self.signature(Part::To, &format!("{prefix}to"), to_ty);
        let whole = self.n("%r");
        if self.new_type {
            let field = &ctors[0].fields[0];
            let value = self.field(Expr::Var(whole.clone()), &field.name.text);
            let rhs = to_of(&self, &kinds[0][0], value);
            self.equation(&to_name, vec![Pattern::Var(whole.clone())], rhs);
        } else if self.record {
            // By a pattern, not by projections: a record that holds itself
            // must be seen to give its functions a part of what it got.
            let mut fields = Vec::new();
            let mut data = Vec::new();
            for (k, field) in ctors[0].fields.iter().enumerate() {
                if !matches!(kinds[0][k], Kind::Proof(_)) {
                    let x = self.n(&format!("%a{k}"));
                    data.push(to_of(&self, &kinds[0][k], Expr::Var(x.clone())));
                    fields.push((field.name.clone(), Pattern::Var(x)));
                }
            }
            let pattern = Pattern::Record {
                rest: fields.len() < ctors[0].fields.len(),
                fields,
                span: self.span,
            };
            self.equation(&to_name, vec![pattern], self.case(0, data));
        } else {
            for (c, ctor) in ctors.iter().enumerate() {
                let mut patterns = Vec::new();
                let mut data = Vec::new();
                for (k, kind) in kinds[c].iter().enumerate() {
                    if matches!(kind, Kind::Proof(_)) {
                        patterns.push(Pattern::Wildcard(self.span));
                    } else {
                        let x = self.n(&format!("%a{k}"));
                        data.push(to_of(&self, kind, Expr::Var(x.clone())));
                        patterns.push(Pattern::Var(x));
                    }
                }
                let pattern = Pattern::Ctor(
                    self.n(&format!("{}.{}", self.name.text, ctor.name.text)),
                    patterns,
                    self.span,
                );
                self.equation(&to_name, vec![pattern], self.case(c, data));
            }
        }

        // From data: each field read in turn under its own name, so that a
        // proof's proposition means what it says; then the value.
        let from_ty = self.arrow(self.data_ty(), self.result_ty(self.this()));
        let from_name = self.signature(Part::From, &format!("{prefix}from"), from_ty);
        for (c, ctor) in ctors.iter().enumerate() {
            let built = if self.new_type {
                self.call(
                    &self.name.text,
                    vec![Expr::Var(ctor.fields[0].name.clone())],
                )
            } else if self.record {
                Expr::Record {
                    base: None,
                    fields: ctor
                        .fields
                        .iter()
                        .map(|f| (f.name.clone(), Expr::Var(f.name.clone())))
                        .collect(),
                    span: self.span,
                }
            } else {
                self.call(
                    &format!("{}.{}", self.name.text, ctor.name.text),
                    ctor.fields
                        .iter()
                        .map(|f| Expr::Var(f.name.clone()))
                        .collect(),
                )
            };
            let mut body = self.ok(built);
            let mut patterns = Vec::new();
            // Each field's description under a name of its own, taken
            // before any field is bound: a field may have the name of one
            // of the type's parameters, which the description is given.
            let taken = |g: &Self, k: usize| g.n(&format!("%c{k}"));
            for (k, field) in ctor.fields.iter().enumerate().rev() {
                match &kinds[c][k] {
                    Kind::Proof(proposition) => {
                        let why = format!("`{}` needs {proposition}", self.name.text);
                        body = Expr::If {
                            binder: Some(field.name.clone()),
                            cond: Box::new(field.ty.clone()),
                            then: Box::new(body),
                            otherwise: Box::new(
                                self.call("Std.Described.refuse", vec![self.str(&why)]),
                            ),
                            span: field.ty.span(),
                        };
                    }
                    kind => {
                        let d = self.n(&format!("%d{k}"));
                        let read = match kind {
                            Kind::Data(_) => self.app(
                                self.field(Expr::Var(taken(&self, k)), "fromData"),
                                vec![Expr::Var(d.clone())],
                            ),
                            kind => from_of(&self, kind, Expr::Var(d.clone())),
                        };
                        let read = if self.new_type {
                            read
                        } else {
                            let key = self.written_name(&field.attrs, &field.name.text);
                            self.call("Std.Described.inField", vec![self.str(&key), read])
                        };
                        body = self.call(
                            "Std.Result.flatMap",
                            vec![read, self.lam(&field.name, body)],
                        );
                        patterns.push(Pattern::Var(d));
                    }
                }
            }
            for (k, kind) in kinds[c].iter().enumerate().rev() {
                if let Kind::Data(described) = kind {
                    body = Expr::Let {
                        name: taken(&self, k),
                        ty: None,
                        value: Box::new(described.clone()),
                        body: Box::new(body),
                        span: self.span,
                    };
                }
            }
            patterns.reverse();
            let pattern = if self.new_type {
                patterns.pop().expect("a new type has its value")
            } else {
                self.case_pattern(c, patterns)
            };
            self.equation(&from_name, vec![pattern], body);
        }
        if !self.new_type {
            let rhs = self.call("Std.Described.notA", vec![self.str(&self.name.text)]);
            self.equation(&from_name, vec![Pattern::Wildcard(self.span)], rhs);
        }

        // The instance.
        self.instance_signature();
        let instance = self.n(&self.mark.instance_name(&self.name.text));
        let described = Expr::Record {
            base: None,
            fields: vec![
                (self.n("shape"), self.at_params(Expr::Var(shape_name))),
                (self.n("toData"), Expr::Var(to_name)),
                (self.n("fromData"), Expr::Var(from_name)),
            ],
            span: self.span,
        };
        let rhs = Expr::Record {
            base: None,
            fields: vec![(self.n("described"), described)],
            span: self.span,
        };
        self.equation(&instance, Vec::new(), rhs);
        Ok(self.definitions)
    }
}
