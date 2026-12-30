//! Marks: `@[json]` on a type gives it an instance of the format's
//! interface (`Std.Json.Codec`), holding the type's description
//! (`Std.Described`; docs/proposals/deriving-from-shape.md §5, stage 2).
//!
//! The parser knows nothing of marks: it keeps each type that has
//! attributes, with its source (`Module::attributed`). Before a module's
//! declarations are collected, [`read`] looks those attributes up in
//! [`MARKS`], and for each marked type makes a placeholder for its
//! instance: the instance's signature, without equations. A mark that
//! can't be used is refused there (`E-MARK`). The module orders the
//! placeholder as the instance it stands for, and at its turn, with the
//! type checked, asks [`generate`] for the definitions and checks them as
//! any definitions (`derive_mark.rs`); the kernel sees nothing new. What
//! needs the checked type comes from there: which fields are proofs, and
//! that each field has a codec, which it asks before generating.
//!
//! [`MARKS`] is the one place that names a format, and a row of it is
//! plain data. The standard library declares more: `@[mark "sql"]` on an
//! interface `I` adds a row ([`declare`]), read from the library's index,
//! since [`read`] runs before the module's imports are resolved. Such a mark
//! folds over a record's fields ([`Made::Folded`]) with three functions of
//! the library's, so its instance holds typed getters where a description
//! holds data:
//!
//! ```text
//! instance T.%instSql : I T :=
//!   I.finish (I.field (I.field (I.begin (a b => { a, b })) (.a)) (.b))
//! ```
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
//! generating). A field whose attribute says how the numbers inside its type
//! are written (`@[json.digits] counts: List Nat`) takes their codecs too,
//! `[auto %json%number%Nat: Std.Json.Codec Nat]`, so that its instance is
//! found with them, and is used with those the attribute chooses. A proof
//! field has no data, and `from` decides it again.
//! Where a field holds `T a` itself, in lists and options, it gets no
//! `field`: `to` and `from` call themselves, through functions for each
//! list (`T.%json%items1`, `T.%json%read1`, `T.%json%from1`) and option
//! (`T.%json%to2`, `T.%json%from2`), numbered as they are met.
//!
//! A type whose constructors all have no fields is words, unless it names
//! the key for its tag: its shape is `SWords`, `to` gives each value's word
//! and `from` looks a word up ([`Mark::read_word`]). One constructor may hold
//! the words that aren't known, as its one field ([`Mark::other`]): the type
//! is words still, `SOpenWords`. In a type written as objects that field has
//! the tag's key for its name, which the format's functions know the
//! constructor by (`Std.Described.Alt`), and the generated ones are as for
//! any field. A type of words without parameters is a map's key too: its
//! words give it a second instance, `T.%json%key : Std.Json.Key T`
//! ([`Gen::key_instance`]), unless the module has one for it already. That
//! one is written out by [`read`] and is an item of the module like any
//! instance.
//!
//! Types that hold each other are generated for together: a field that holds
//! another of them calls that one's `to` and `from`, and a shape has the
//! others' written out in it (`T.%json%shape%U` is that of `T` inside `U`).
//!
//! `%` keeps every name out of source's reach. Each generated expression
//! is at the mark's span, or at the field's type where it is about one
//! field, so an error in it points at what the user wrote.

use std::collections::BTreeMap;
use std::rc::Rc;
use std::sync::RwLock;

use num_bigint::BigUint;

use stitchwort_syntax::ast::{
    Attribute, Attributed, BinOp, Binder, Bracket, CtorDecl, Decl, Expr, Module, Name, NodeId,
    Pattern, SECTION,
};
use stitchwort_syntax::{Diagnostic, Span};

use crate::module::{Ref, free_names_of};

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
    /// On a type: the style its names are written in ([`Style`]), but for
    /// those that `rename` gives.
    pub names: &'static str,
    /// On a union: the key that says which constructor a value is.
    pub tag: &'static str,
    /// The tag key without that attribute.
    pub default_tag: &'static str,
    /// The library's function that reads a value of a type whose
    /// constructors have no fields, from each of its words with the value it
    /// means and the data. In the interface's file, which is loaded for it.
    pub read_word: &'static str,
    /// On a constructor with one field, a text: it holds a word or a tag that
    /// no other constructor has.
    pub other: &'static str,
    /// [`Self::read_word`] for a type with such a constructor, which is its
    /// first argument.
    pub read_open_word: &'static str,
    /// The library's law that every value of a type is read back, which a
    /// type with such a constructor doesn't have.
    pub read_back: &'static str,
    /// Field attributes that choose a named codec for a field of a type
    /// that has no instance: the attribute, the field's type, the codec.
    pub codecs: &'static [(&'static str, &'static str, &'static str)],
    /// On a field: the codec that is its argument writes the field, or each
    /// value of the codec's type that the field holds.
    pub with_codec: &'static str,
    /// On a field: its whole numbers are read in quotes or not.
    pub either: &'static str,
    /// The codecs that is said with: the attribute of [`Self::codecs`] that
    /// says how the number is written, or empty for one that needs none, the
    /// number's type, and the codec.
    pub either_codecs: &'static [(&'static str, &'static str, &'static str)],
    /// The library's function from a codec and a description that asks for
    /// it, to the description with that codec.
    pub within: &'static str,
    /// What the keys of a map in the format need.
    pub key: KeyForm,
    pub made: Made,
    /// Types with a constructor that means a key left out, each with that
    /// constructor: a field's default of it says what a key left out means
    /// already, so the shape holds none.
    pub left_out: &'static [(&'static str, &'static str)],
    /// What a field's type must be and what to do with one that isn't, for
    /// the error about it; the declaration's `@[mark.help]`, or empty.
    pub help: &'static str,
    /// How a type of words can be written as them, for each interface a field
    /// may need ([`words`], [`open_words`]). A library mark's
    /// `@[mark.words]`, or none.
    pub words: &'static [Words],
    /// The library's function that makes the open spelling ([`Words::open`])
    /// of a type of words with a constructor of [`Self::other`], from that
    /// constructor and a proof that `cases` finds.
    pub open_spelling: &'static str,
}

/// The library's functions that give a type of words its instance of an
/// interface.
#[derive(Clone, Copy, Debug)]
pub struct Words {
    pub interface: &'static str,
    /// From the words of a type whose constructors have no fields.
    pub closed: &'static str,
    /// From those of a type with one more constructor, which holds any other
    /// word; empty if there is none.
    pub open: &'static str,
}

impl Words {
    /// The library's type of a type's words, `Std.Spelling` of
    /// `Std.Spelling.stored`, and its function that makes one from a
    /// function to each value's word: `Std.Spelling.of`.
    pub fn maker(function: &str) -> Option<String> {
        Some(format!("{}.of", function.rsplit_once('.')?.0))
    }
}

/// How a mark's instance is made from the declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Made {
    /// A `Std.Described` of the type: its shape, and functions to data and
    /// back.
    Described,
    /// A record's fields given one at a time, in order, to the functions
    /// `begin`, `field` and `finish` in the interface's namespace.
    Folded,
}

/// The interface that writes a map's keys as text, for a message that shows
/// how to write an instance of it.
#[derive(Debug)]
pub struct KeyForm {
    pub interface: &'static str,
    /// The function that makes an instance from how a key is written and how
    /// it is read back, as a program writes it.
    pub make: &'static str,
    /// The function that makes the instance of a type that wraps another
    /// key type, from how it is taken out and how it is put back, keeping
    /// what the other's instance says of the texts.
    pub via: &'static str,
    /// The library's function that makes the instance of a type written as
    /// words from the type's own instance of the mark's interface
    /// ([`Mark::key_name`]).
    pub of_words: &'static str,
}

/// How a type's names are written, for a whole type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Style {
    Snake,
    Camel,
    Pascal,
    ScreamingSnake,
    Kebab,
}

impl Style {
    /// Each style by its name, which is written in it.
    pub const ALL: [(&'static str, Style); 5] = [
        ("snake_case", Style::Snake),
        ("camelCase", Style::Camel),
        ("PascalCase", Style::Pascal),
        ("SCREAMING_SNAKE_CASE", Style::ScreamingSnake),
        ("kebab-case", Style::Kebab),
    ];

    fn named(name: &str) -> Option<Style> {
        (Self::ALL.iter()).find_map(|(own, style)| (*own == name).then_some(*style))
    }

    /// The styles' names, for a message.
    fn listed() -> String {
        let [init @ .., last] = Self::ALL.map(|(name, _)| format!("\"{name}\""));
        format!("{} and {last}", init.join(", "))
    }

    /// `name`, as a program declares it, in this style.
    pub fn write(self, name: &str) -> String {
        let words = words_of(name);
        let capital = |word: &String| capitalised(&word.to_lowercase());
        match self {
            Style::Snake => words.join("_").to_lowercase(),
            Style::ScreamingSnake => words.join("_").to_uppercase(),
            Style::Kebab => words.join("-").to_lowercase(),
            Style::Pascal => words.iter().map(capital).collect(),
            Style::Camel => (words.iter().enumerate())
                .map(|(i, word)| {
                    if i == 0 {
                        word.to_lowercase()
                    } else {
                        capital(word)
                    }
                })
                .collect(),
        }
    }
}

/// The style that the type called `ty` in the source `text`, by its full name
/// or a last part of it, gives the names of its fields and constructors.
pub fn style_of(text: &str, ty: &str) -> Option<Style> {
    let module = stitchwort_syntax::parse_module(stitchwort_syntax::FileId::SCRATCH, text).ok()?;
    module.decls.iter().find_map(|decl| match decl {
        Decl::Data { name, attrs, .. }
            if (ty.strip_suffix(&name.text))
                .is_some_and(|before| before.is_empty() || before.ends_with('.')) =>
        {
            let written = all()
                .filter(|m| !m.names.is_empty())
                .find_map(|m| attr(attrs, m.names)?.arg.as_ref())?;
            Style::named(&written.0)
        }
        _ => None,
    })
}

/// The words of a declared name. One begins at each capital, but a run of
/// capitals is one word, up to the capital that begins the next: `userID` is
/// `user ID` and `HTTPServer` is `HTTP Server`. Digits stay with the word
/// before them, and an underscore ends a word. Underscores and primes at the
/// end, which keep a name off a keyword or another name, are in none.
fn words_of(name: &str) -> Vec<String> {
    let chars: Vec<char> = name.trim_end_matches(['_', '\'']).chars().collect();
    let mut words = vec![String::new()];
    for (i, c) in chars.iter().enumerate() {
        if *c == '_' {
            words.push(String::new());
            continue;
        }
        let after_capital = i > 0 && chars[i - 1].is_uppercase();
        let before_small = chars.get(i + 1).is_some_and(|next| next.is_lowercase());
        if c.is_uppercase() && (!after_capital || before_small) {
            words.push(String::new());
        }
        words.last_mut().expect("begun with one").push(*c);
    }
    words.retain(|word| !word.is_empty());
    words
}

/// The marks the compiler knows without a declaration.
pub const MARKS: &[Mark] = &[Mark {
    name: "json",
    interface: "Std.Json.Codec",
    rename: "json.name",
    names: "json.names",
    tag: "json.tag",
    default_tag: "tag",
    read_word: "Std.Json.readWord",
    other: "json.other",
    read_open_word: "Std.Json.readOpenWord",
    read_back: "Std.Json.IsFaithful",
    codecs: &[
        ("json.text", "Nat", "Std.Json.text"),
        ("json.text", "Int", "Std.Json.intText"),
        ("json.digits", "Nat", "Std.Json.digits"),
        ("json.digits", "Int", "Std.Json.intDigits"),
    ],
    with_codec: "json.as",
    either: "json.either",
    either_codecs: &[
        ("", "SafeNat", "Std.Json.eitherSafeNat"),
        ("", "SafeInt", "Std.Json.eitherSafeInt"),
        ("json.text", "Nat", "Std.Json.eitherText"),
        ("json.text", "Int", "Std.Json.eitherIntText"),
        ("json.digits", "Nat", "Std.Json.eitherDigits"),
        ("json.digits", "Int", "Std.Json.eitherIntDigits"),
    ],
    within: "Std.Json.Codec.within",
    key: KeyForm {
        interface: "Std.Json.Key",
        make: "Json.Key.of",
        via: "Json.Key.via",
        of_words: "Std.Json.Key.ofWords",
    },
    made: Made::Described,
    left_out: &[
        ("Std.Json.Patch", "Std.Json.Patch.LeftOut"),
        ("Std.Json.Replace", "Std.Json.Replace.LeftOut"),
    ],
    help: "",
    words: &[
        Words {
            interface: "Std.Json.Codec",
            closed: "Std.Spelling.json",
            open: "",
        },
        Words {
            interface: "Std.Json.Key",
            closed: "Std.Spelling.jsonKey",
            open: "",
        },
    ],
    open_spelling: "Std.Json.openSpelling",
}];

/// The marks the standard library declares, kept for as long as the process
/// runs, as the library's index is.
static DECLARED: RwLock<Vec<&'static Mark>> = RwLock::new(Vec::new());

/// The attribute on an interface that declares its mark.
pub const MARK: &str = "mark";

/// The attribute beside it that says what a field's type must be.
pub const MARK_HELP: &str = "mark.help";

/// The attribute beside it that says how a type of plain constructors can be
/// written as words: `"Sql.Stored Spelling.stored Spelling.Open.stored, …"`,
/// each interface with the function that gives its instance, and the one that
/// gives it where one more constructor holds any other word ([`Words`]).
pub const MARK_WORDS: &str = "mark.words";

/// Every mark.
pub fn all() -> impl Iterator<Item = &'static Mark> {
    let declared = DECLARED.read().expect("no holder panics").clone();
    MARKS.iter().chain(declared)
}

/// Adds the marks that the interfaces of `module`, a library file, declare
/// with `@[mark "NAME"]`.
pub fn declare(module: &Module) {
    for decl in &module.decls {
        let Decl::Data {
            attrs,
            name,
            interface: true,
            ..
        } = decl
        else {
            continue;
        };
        let Some((mark, _)) = attr(attrs, MARK).and_then(|a| a.arg.as_ref()) else {
            continue;
        };
        let mut declared = DECLARED.write().expect("no holder panics");
        if MARKS
            .iter()
            .chain(declared.iter().copied())
            .any(|m| m.name == *mark)
        {
            continue;
        }
        declared.push(Box::leak(Box::new(Mark {
            name: mark.clone().leak(),
            interface: format!("Std.{}", name.text).leak(),
            rename: "",
            names: "",
            tag: "",
            default_tag: "",
            read_word: "",
            other: "",
            read_open_word: "",
            read_back: "",
            codecs: &[],
            with_codec: "",
            either: "",
            either_codecs: &[],
            within: "",
            key: KeyForm {
                interface: "",
                make: "",
                via: "",
                of_words: "",
            },
            made: Made::Folded,
            left_out: &[],
            help: attr(attrs, MARK_HELP)
                .and_then(|a| a.arg.as_ref())
                .map_or("", |(help, _)| help.clone().leak()),
            words: attr(attrs, MARK_WORDS)
                .and_then(|a| a.arg.as_ref())
                .map_or(&[], |(words, _)| declared_words(words)),
            open_spelling: "",
        })));
    }
}

/// The entries of a `@[mark.words]`, by their full names.
fn declared_words(text: &str) -> &'static [Words] {
    let full = |name: &str| -> &'static str { format!("Std.{name}").leak() };
    let entries: Vec<_> = (text.split(", "))
        .filter_map(|entry| {
            let mut names = entry.split(' ');
            Some(Words {
                interface: full(names.next()?),
                closed: full(names.next()?),
                open: names.next().map_or("", full),
            })
        })
        .collect();
    entries.leak()
}

/// What to write for the type `ty`, whose constructors `ctors` have no
/// fields, to have its instance of `interface` from its words, which the
/// library's `function` gives: the note of an error that it has none.
/// `spelled` says that its words are already written, as `ty.spelling`, and
/// `marked` that a mark, which has been offered first, gives it words too.
pub fn words(
    ty: &str,
    ctors: &[&str],
    interface: &str,
    function: &str,
    spelled: bool,
    marked: bool,
) -> Option<String> {
    let interface = interface.strip_prefix("Std.").unwrap_or(interface);
    let (holder, method) = function.rsplit_once('.')?;
    let holder = holder.strip_prefix("Std.").unwrap_or(holder);
    let instance = format!("instance {ty}.{method}: {interface} {ty} := {ty}.spelling.{method}");
    if spelled {
        return Some(format!(
            "`{ty}.spelling` gives it, one word for each value:\n  {instance}"
        ));
    }
    let arms = word_arms(ctors);
    let why = if marked {
        format!(
            "for words that a column or a query parameter has too, write a `{holder}` instead \
             (`import Std ({holder})`)"
        )
    } else {
        format!(
            "`{ty}`'s constructors have no fields, so each value can be written as one word, by \
             a `{holder}` (`import Std ({holder})`)"
        )
    };
    Some(format!(
        "{why}:\n  def {ty}.spelling: {holder} {ty} := \
         {holder}.of (match {arms})\n  {instance}"
    ))
}

/// How many constructors an example of a type's words shows.
const WORDS_SHOWN: usize = 6;

/// The arms of a `match` that gives each of `ctors` a word.
fn word_arms(ctors: &[&str]) -> String {
    let mut arms: Vec<String> = (ctors.iter().take(WORDS_SHOWN))
        .map(|ctor| {
            let mut chars = ctor.chars();
            let first = chars.next().map(|c| c.to_ascii_lowercase());
            let word: String = first.into_iter().chain(chars).collect();
            format!("| {ctor} => \"{word}\"")
        })
        .collect();
    if ctors.len() > WORDS_SHOWN {
        arms.push("| …".to_string());
    }
    arms.join(" ")
}

/// A type whose constructors have no fields but for one, which holds a text:
/// any word that is none of the others'.
pub struct OpenWords<'a> {
    pub ty: &'a str,
    pub known: &'a [&'a str],
    pub other: &'a str,
    /// The function of a mark on the type that makes its open spelling
    /// ([`Mark::open_spelling`]), if one gives it words.
    pub by_mark: Option<&'static str>,
    /// Whether its words are already written, as `ty.spelling`.
    pub spelled: bool,
}

/// [`words`] for a type of `open` words, whose library function is
/// `function` ([`Words::open`]). Without an `interface` only the spelling is
/// shown.
pub fn open_words(open: &OpenWords, interface: Option<&str>, function: &str) -> Option<String> {
    let OpenWords { ty, other, .. } = open;
    let bare = |name: &'static str| name.strip_prefix("Std.").unwrap_or(name);
    let (holder, method) = function.rsplit_once('.')?;
    let holder = holder.strip_prefix("Std.").unwrap_or(holder);
    let instance = interface.map_or(String::new(), |interface| {
        let interface = interface.strip_prefix("Std.").unwrap_or(interface);
        format!("\n  instance {ty}.{method}: {interface} {ty} := {ty}.spelling.{method}")
    });
    if open.spelled {
        return Some(format!(
            "`{ty}.spelling` gives it, one word for each value:{instance}"
        ));
    }
    let made = match open.by_mark {
        Some(make) => format!("{} {other} cases", bare(make)),
        None => {
            let mut known: Vec<&str> = open.known.iter().copied().take(WORDS_SHOWN).collect();
            if open.known.len() > WORDS_SHOWN {
                known.push("…");
            }
            format!(
                "{holder}.of [{}] (match {} | {other} word => word) {other} cases",
                known.join(", "),
                word_arms(open.known)
            )
        }
    };
    let root = |name: &str| name.split('.').next().unwrap_or(name).to_string();
    let mut imports = vec![root(holder)];
    if let Some(make) = open.by_mark {
        imports.insert(0, root(bare(make)));
    }
    Some(format!(
        "`{other}` can hold any word, so each value of `{ty}` can be written as one, by a \
         `{holder}` (`import Std ({})`):\n  def {ty}.spelling: {holder} {ty} := {made}{instance}",
        imports.join(", ")
    ))
}

impl Mark {
    /// The mark an attribute named `name` belongs to: its own name, or one
    /// of its field, constructor or type attributes.
    pub fn of(name: &str) -> Option<&'static Mark> {
        all().find(|m| {
            m.name == name
                || m.rename == name
                || m.names == name
                || m.tag == name
                || m.other == name
                || m.with_codec == name
                || m.either == name
                || m.codecs.iter().any(|(a, ..)| *a == name)
        })
    }

    /// Whether the attribute `name` takes the name of a value.
    pub fn takes_value(name: &str) -> bool {
        all().any(|m| m.with_codec == name)
    }

    /// Whether `name` is one of the mark's attributes that choose a codec.
    pub fn chooses_codec(&self, name: &str) -> bool {
        self.codecs.iter().any(|(a, ..)| *a == name)
    }

    /// The types a codec can be chosen for, each once.
    pub fn numbers(&self) -> Vec<&'static str> {
        let mut types = Vec::new();
        for (_, ty, _) in self.codecs {
            if !types.contains(ty) {
                types.push(*ty);
            }
        }
        types
    }

    /// The codec the attribute named `attribute` chooses for each type.
    fn chosen(&self, attribute: &str) -> impl Iterator<Item = (&'static str, &'static str)> {
        (self.codecs.iter())
            .filter(move |(a, ..)| *a == attribute)
            .map(|(_, ty, codec)| (*ty, *codec))
    }

    /// The generated instance's name for the type called `ty`.
    pub fn instance_name(&self, ty: &str) -> String {
        format!("{ty}.%inst{}", capitalised(self.name))
    }

    /// The name of the instance that makes the type called `ty`, written as
    /// words, a map's key.
    pub fn key_name(&self, ty: &str) -> String {
        format!("{}key", self.prefix(ty))
    }

    /// The mark that gave the instance called `instance`, if one did.
    pub fn of_instance(instance: &str) -> Option<&'static Mark> {
        all().find(|m| {
            instance.ends_with(&m.instance_name("")) || instance.ends_with(&m.key_name(""))
        })
    }

    /// The mark that generated the declaration called `name`, and the full
    /// name of the type it was generated for; `None` for any other
    /// declaration. For a message about one to speak of the type and its
    /// mark, which is what the user wrote.
    pub fn generated_for(name: &str) -> Option<(&'static Mark, &str)> {
        all().find_map(|m| {
            let ty = match name.find(&m.prefix("")) {
                Some(at) => &name[..at],
                None => name.strip_suffix(&m.instance_name(""))?,
            };
            Some((m, ty))
        })
    }

    /// The interface as a message names it.
    pub fn interface_shown(&self) -> &'static str {
        (self.interface.strip_prefix("Std.")).unwrap_or(self.interface)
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

/// A marked type, with what generating its instance needs once the type
/// is checked ([`generate`]).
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
    /// The values that fields' attributes name, which the instance uses.
    pub fn values(&self) -> impl Iterator<Item = &Name> {
        let ctors = match &self.decl {
            Decl::Data { ctors, .. } => ctors.as_slice(),
            _ => &[],
        };
        (ctors.iter().flat_map(|c| &c.fields).flat_map(|f| &f.attrs))
            .filter(|a| a.name.text == self.mark.with_codec)
            .filter_map(|a| a.value.as_ref())
    }

    /// Where the type's word `new` is, if it is a `new` type.
    pub fn new_type(&self) -> Option<Span> {
        match &self.decl {
            Decl::Data { new_type, .. } => new_type.map(|new| new.span),
            _ => None,
        }
    }

    /// `field` as a message names it: a `new` type's has no name, so the type.
    pub fn field_shown<'b>(&'b self, field: &'b Binder) -> &'b str {
        match self.new_type() {
            Some(_) => &self.name().text,
            None => &field.name.text,
        }
    }

    /// The constructor that holds unknown words or tags, if the type has one.
    pub fn other(&self) -> Option<&Name> {
        let Decl::Data { ctors, .. } = &self.decl else {
            return None;
        };
        (ctors.iter())
            .find(|c| attr(&c.attrs, self.mark.other).is_some())
            .map(|c| &c.name)
    }

    /// The type's name, as its declaration writes it.
    pub fn name(&self) -> &Name {
        match &self.decl {
            Decl::Data { name, .. } => name,
            _ => unreachable!("a mark is on a data type"),
        }
    }

    /// The error for a field whose type the library's `field` can't take: `e`
    /// says which instance is missing, at the field's type. Where the mark
    /// has help of its own, that says what to do about it, an instance
    /// included, so the note that one can be declared is left out. Any other
    /// error is as it was.
    pub fn field_error(&self, e: Diagnostic) -> Diagnostic {
        let Decl::Data { ctors, .. } = &self.decl else {
            return e;
        };
        let field = (ctors.iter().flat_map(|c| &c.fields)).find(|f| {
            e.kind == stitchwort_syntax::Kind::NoInstance && e.primary_span() == Some(f.ty.span())
        });
        let Some(field) = field else {
            return e;
        };
        let mut out = Diagnostic::error(
            "E-MARK-FIELD",
            format!(
                "`{}` is marked `@[{}]`, and its field `{}` doesn't fit: {}",
                self.name().text,
                self.mark.name,
                field.name.text,
                e.message
            ),
        );
        out.labels = e.labels.clone();
        out = out.with_label(self.at, "marked here");
        if !self.mark.help.is_empty() {
            out = out.with_note(self.mark.help);
        }
        let general = e.detail.as_ref().and_then(|d| d.declare_note.as_ref());
        for note in &e.notes {
            if self.mark.help.is_empty() || Some(note) != general {
                out = out.with_note(note.clone());
            }
        }
        out
    }
}

/// What a mark generates for a group of types that hold each other, or for
/// one alone: definitions, in groups that are defined together, in order,
/// and then each type's instance's equations. The last group is the
/// functions back.
pub struct Generated {
    pub groups: Vec<Vec<Definition>>,
    /// How many of the groups, the first ones, are fields' descriptions.
    /// They are the same whatever the defaults' [`Fill`]s.
    pub fields: usize,
    pub instances: Vec<Vec<Decl>>,
    /// The defaults whose [`Fill`] only computing them tells.
    pub defaults: Vec<FieldDefault>,
}

/// A default of a field, for the elaborator to decide its [`Fill`].
pub struct FieldDefault {
    /// Its type, constructor and field, by their places in the group, the
    /// type and the constructor.
    pub member: usize,
    pub ctor: usize,
    pub field: usize,
    /// The default as written.
    pub value: Expr,
    /// The equation that it is read back from its data as itself. It names
    /// the field's description, so that must be defined.
    pub reads_back: Expr,
}

/// How a reader is told what a key left out means, for a field with a
/// default.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fill {
    /// The shape holds the default's data, which is read as any data is.
    Data,
    /// The data isn't read back as the default, or can't be seen to be: a
    /// hand-written codec may write two values alike. The shape says so
    /// (`Std.Described.leftOut`), and the function back gives the default
    /// itself where the key was left out.
    Itself,
    /// The default is what a key left out means without one
    /// ([`Mark::left_out`]).
    Unsaid,
}

/// A generated definition.
pub struct Definition {
    /// The type it is for, by its place in the group. It is checked in that
    /// type's file, whose names its field types, propositions and defaults
    /// are written with.
    pub member: usize,
    pub signature: Decl,
    pub equations: Vec<Decl>,
}

/// A type to generate for.
pub struct Member<'a> {
    pub marked: &'a Marked,
    /// What each constructor's fields are.
    pub fields: Vec<Vec<FieldKind>>,
    /// Each constructor's fields' [`Fill`]s: [`Fill::Data`] where there is
    /// none.
    pub fills: Vec<Vec<Fill>>,
}

/// What a field is, which only the checked type tells.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum FieldKind {
    Proof,
    Data,
    /// Data of a type the mark's attributes choose a codec for, named as in
    /// [`Mark::codecs`].
    Number(&'static str),
    /// Data written with the codecs its attributes name, each with where it
    /// is named: one for the field's own type (`whole`), or each for a type
    /// that the field's type holds.
    Given {
        whole: bool,
        /// The one codec is for the field's own type, which is an `Option`:
        /// a key left out is its `None`, whatever the codec's shape.
        option: bool,
        codecs: Vec<(String, Span)>,
        /// Whether the instance for the field's type uses none of them.
        unused: bool,
    },
    /// Data, with a type of the group somewhere in its type.
    Holds(Held),
}

/// How a field holds a type of the group.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Held {
    /// The type with the group's parameters, by its place in the group.
    Member(usize),
    /// The library's `List`.
    List(Box<Held>),
    /// The library's `Option`.
    Option(Box<Held>),
    /// That type in any other way.
    Other(usize),
}

impl Held {
    /// The type of the group, by its place in it.
    pub(crate) fn member(&self) -> usize {
        match self {
            Held::Member(m) | Held::Other(m) => *m,
            Held::List(inner) | Held::Option(inner) => inner.member(),
        }
    }

    /// Whether the generated functions can go through it.
    fn followed(&self) -> bool {
        match self {
            Held::Member(_) => true,
            Held::Other(_) => false,
            Held::List(inner) | Held::Option(inner) => inner.followed(),
        }
    }
}

/// The source of the instances the marks of `group` ask for: one type, or
/// types that hold each other. The errors are each with its type's place in
/// the group.
pub fn generate(group: &[Member]) -> Result<Generated, Vec<(usize, Diagnostic)>> {
    if group[0].marked.mark.made == Made::Folded {
        return folded(group);
    }
    let mut errors = Vec::new();
    let mut gens = Vec::new();
    let mut forms = Vec::new();
    for m in 0..group.len() {
        match Gen::new(group, m).and_then(|mut g| Ok((g.form()?, g))) {
            Ok((form, g)) => {
                gens.push(g);
                forms.push(form);
            }
            Err(e) => errors.push((m, *e)),
        }
    }
    if errors.is_empty() {
        errors.extend(nameless_cycle(&gens));
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    let mut shapes = Shapes {
        gens: &mut gens,
        forms: &forms,
        made: BTreeMap::new(),
        definitions: Vec::new(),
    };
    for m in 0..group.len() {
        shapes.of(m, Vec::new());
    }
    let shapes = shapes.definitions;
    let defaults = (gens.iter().zip(&forms).enumerate())
        .flat_map(|(m, (g, form))| g.defaults(m, form))
        .collect();
    let mut parts: BTreeMap<Part, Vec<Definition>> = BTreeMap::new();
    let mut instances = Vec::new();
    for (member, (mut g, form)) in gens.into_iter().zip(&forms).enumerate() {
        g.functions(form);
        for (part, signature, equations) in g.definitions {
            if part == Part::Instance {
                instances.push(equations);
            } else {
                parts.entry(part).or_default().push(Definition {
                    member,
                    signature,
                    equations,
                });
            }
        }
    }
    parts.insert(Part::Shape, shapes);
    let mut groups = Vec::new();
    let fields = parts.get(&Part::Field).map_or(0, Vec::len);
    for (part, definitions) in parts {
        if matches!(part, Part::Field | Part::Shape) {
            groups.extend(definitions.into_iter().map(|d| vec![d]));
        } else {
            groups.push(definitions);
        }
    }
    Ok(Generated {
        groups,
        fields,
        instances,
        defaults,
    })
}

/// [`generate`] for a mark whose instance is a fold over the fields: no
/// definitions, and an instance for each type.
fn folded(group: &[Member]) -> Result<Generated, Vec<(usize, Diagnostic)>> {
    let mut errors = Vec::new();
    let mut instances = Vec::new();
    for m in 0..group.len() {
        match Gen::new(group, m).and_then(|g| g.fold()) {
            Ok(instance) => instances.push(vec![instance]),
            Err(e) => errors.push((m, *e)),
        }
    }
    if errors.is_empty() {
        Ok(Generated {
            groups: Vec::new(),
            fields: 0,
            instances,
            defaults: Vec::new(),
        })
    } else {
        Err(errors)
    }
}

/// An error for each `new` type of the group that holds itself through
/// `new` types only. Such a type's form is its value's, with no name of its
/// own for the form inside it to refer to.
fn nameless_cycle(gens: &[Gen]) -> Vec<(usize, Diagnostic)> {
    let next = |m: usize| {
        if !gens[m].new_type {
            return None;
        }
        match &gens[m].fields[0][0] {
            FieldKind::Holds(held) => Some(held.member()),
            _ => None,
        }
    };
    let mut errors = Vec::new();
    for (m, g) in gens.iter().enumerate() {
        let mut at = next(m);
        for _ in 0..gens.len() {
            if at == Some(m) {
                break;
            }
            at = at.and_then(next);
        }
        if at != Some(m) {
            continue;
        }
        errors.push((
            m,
            Diagnostic::error(
                "E-MARK-FIELD",
                format!(
                    "`{}` can't be marked `@[{}]`: it holds itself through `new` types only",
                    g.name.text, g.mark.name
                ),
            )
            .with_label(g.ctors[0].fields[0].ty.span(), "holds the type again")
            .with_label(g.span, "marked here")
            .with_note(format!(
                "a `new` type is written as its value, so this form would be inside itself with \
                 no name to refer to it by. Make `{}` a record, or give it an instance of `{}` \
                 by hand",
                g.name.text,
                g.mark.interface_shown()
            )),
        ));
    }
    errors
}

/// What the marks on a file's types ask for.
#[derive(Default)]
pub struct Reading {
    /// For each marked type, a placeholder for its instance: a signature
    /// without equations, which the module orders as the instance it stands
    /// for and fills in at its turn ([`generate`]).
    pub placeholders: Vec<Placeholder>,
    /// The types whose mark is refused, each at its mark: what holds one
    /// isn't told that it has no mark.
    pub refused: Vec<Name>,
    /// The errors in how a mark is used, each with its declaration's place
    /// among the file's.
    pub errors: Vec<(usize, Diagnostic)>,
}

/// The placeholder for a marked type's instance, or its instance as a key.
pub struct Placeholder {
    /// The marked type's declaration, by its place among the file's.
    pub ty: usize,
    pub signature: Decl,
    /// None for the instance the mark is for. The instance that makes a type
    /// of words a map's key needs nothing of the checked type, so it has its
    /// definition here.
    pub equations: Vec<Decl>,
    pub marked: Rc<Marked>,
}

impl Placeholder {
    /// Whether it is the instance that makes a type of words a map's key.
    pub fn is_key(&self) -> bool {
        !self.equations.is_empty()
    }
}

/// Looks up the attributes on the types of `module` in the table of marks.
pub fn read(module: &Module) -> Reading {
    let mut reading = Reading::default();
    for Attributed {
        decl: i,
        text,
        base,
    } in &module.attributed
    {
        let decl = &module.decls[*i];
        let Decl::Data {
            attrs, ctors, name, ..
        } = decl
        else {
            continue;
        };
        for mark in all() {
            if let Some(at) = attr(attrs, mark.name) {
                let marked = Marked {
                    mark,
                    decl: on_value(mark, decl.clone()),
                    at: at.span,
                    text: text.clone(),
                    base: *base,
                };
                let alone = [Member {
                    marked: &marked,
                    fields: Vec::new(),
                    fills: Vec::new(),
                }];
                match Gen::new(&alone, 0).map(|mut g| (g.instance_signature(), g.key_instance())) {
                    Ok((signature, key)) => {
                        let marked = Rc::new(marked);
                        reading.placeholders.push(Placeholder {
                            ty: *i,
                            signature,
                            equations: Vec::new(),
                            marked: marked.clone(),
                        });
                        if let Some((signature, equation)) = key {
                            reading.placeholders.push(Placeholder {
                                ty: *i,
                                signature,
                                equations: vec![equation],
                                marked,
                            });
                        }
                    }
                    Err(error) => {
                        reading.refused.push(Name {
                            text: name.text.clone(),
                            span: at.span,
                        });
                        reading.errors.push((*i, *error));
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
                reading.errors.push((
                    *i,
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
                ));
            }
        }
    }
    reading
}

/// `decl` with the attributes that say how a field is written moved from a
/// `new` type to its one field, whose name isn't written.
fn on_value(mark: &Mark, mut decl: Decl) -> Decl {
    if let Decl::Data {
        attrs,
        ctors,
        new_type: Some(_),
        ..
    } = &mut decl
    {
        let (field, own) = std::mem::take(attrs).into_iter().partition(|a| {
            let name = &a.name.text;
            mark.chooses_codec(name) || mark.either == name || mark.with_codec == name
        });
        *attrs = own;
        ctors[0].fields[0].attrs = field;
    }
    decl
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
    /// The shapes, each after those it names. They hold the defaults as
    /// data, so where a field that holds the type has one
    /// (`inside: List Folder := []`), they call the functions to data.
    Shape,
    /// The functions back, which call each other as those to data do.
    From,
    /// The instance itself.
    Instance,
}

/// A field of a constructor, as the generated code treats it.
enum Kind {
    /// A proof, decided again on reading: its proposition as written.
    Proof(String),
    /// Data whose description is the expression (cheap: a name or a
    /// projection of one).
    Data(Expr),
    /// A type of the group, inside lists and options.
    Recursive(Box<Recursive>),
}

/// For a field that holds a type of the group: the way to its data, the
/// function back, and how it holds it, which its shape follows.
struct Recursive {
    to: To,
    from: Expr,
    held: Held,
}

/// What a type's form is made of: each constructor's fields, the names its
/// constructors are written with, and the key they are written under, if
/// they are written as objects.
struct Form {
    kinds: Vec<Vec<Kind>>,
    tags: Vec<String>,
    tag_key: String,
    /// Whether a value is one word, its constructor's tag, and no object.
    words: bool,
    /// The constructor that holds a word or tag no other has.
    other: Option<usize>,
}

/// How a value that holds a type of the group becomes data.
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
    /// The types generated for together, this one among them.
    group: &'a [Member<'a>],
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
    /// How the names without one of their own are written.
    style: Option<Style>,
    attrs: &'a [Attribute],
    /// Where `text` starts in the file.
    base: u32,
    /// What each constructor's fields are.
    fields: &'a [Vec<FieldKind>],
    /// What the caller found of its fields' defaults.
    fills: &'a [Vec<Fill>],
    /// The definitions made so far: the part, signature and equations of
    /// each.
    definitions: Vec<(Part, Decl, Vec<Decl>)>,
    /// How many pairs of list and option functions there are.
    helpers: usize,
}

impl<'a> Gen<'a> {
    /// The generator for the type at `member` in `group`.
    fn new(group: &'a [Member<'a>], member: usize) -> Res<Gen<'a>> {
        let Member {
            marked,
            fields,
            fills,
        } = &group[member];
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
        if mark.made == Made::Folded && !(*record && params.is_empty()) {
            return refuse(
                "it isn't a record without parameters",
                &format!(
                    "`@[{}]` goes through a record's fields; for any other type, write its \
                     instance of `{}` by hand",
                    mark.name,
                    mark.interface_shown()
                ),
            );
        }
        let mut style = None;
        if let Some(a) = attr(attrs, mark.names)
            && let Some((written, _)) = &a.arg
        {
            style = Style::named(written);
            if style.is_none() {
                return Err(Box::new(
                    Diagnostic::error(
                        "E-MARK",
                        format!("`{}` has no style \"{written}\"", mark.names),
                    )
                    .with_label(a.span, "not one of the styles")
                    .with_note(format!(
                        "the styles are {}, each written in itself",
                        Style::listed()
                    )),
                ));
            }
        }
        other_misused(mark, name, ctors)?;
        Ok(Gen {
            group,
            mark,
            span,
            text,
            name,
            params,
            ctors,
            record: *record,
            new_type: new_type.is_some(),
            style,
            attrs,
            base: marked.base,
            fields,
            fills,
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
        self.applied(&self.name.text)
    }

    /// The type `ty` of the group, applied to the parameters, which all of
    /// the group's types have under the same names.
    fn applied(&self, ty: &str) -> Expr {
        self.call(
            ty,
            self.params
                .iter()
                .map(|p| Expr::Var(p.name.clone()))
                .collect(),
        )
    }

    /// The name of the group's type at `member`.
    fn name_of(&self, member: usize) -> &'a str {
        &self.group[member].marked.name().text
    }

    /// The type of a field that holds a type of the group as `held` says.
    ///
    /// Depth: one frame for each list or option, as the field is written.
    fn held_ty(&self, held: &Held) -> Expr {
        match held {
            Held::Member(m) | Held::Other(m) => self.applied(self.name_of(*m)),
            Held::List(inner) => self.call("Std.List", vec![self.held_ty(inner)]),
            Held::Option(inner) => self.call("Std.Option", vec![self.held_ty(inner)]),
        }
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

    fn to_data(&self, to: &To, value: Expr) -> Expr {
        match to {
            To::Function(f) => self.app(f.clone(), vec![value]),
            To::Items(items) => self.call(
                "Std.Described.Data.DList",
                vec![self.app(items.clone(), vec![value])],
            ),
        }
    }

    /// The functions to data and back for what holds a type of the group as
    /// `held` says.
    ///
    /// Depth: one frame for each list or option, as the field is written.
    fn recursive(&mut self, held: &Held) -> (To, Expr) {
        let prefix = self.mark.prefix(&self.name.text);
        let ty = self.held_ty(held);
        match held {
            Held::Member(m) | Held::Other(m) => {
                let prefix = self.mark.prefix(self.name_of(*m));
                (
                    To::Function(self.var(&format!("{prefix}to"))),
                    self.var(&format!("{prefix}from")),
                )
            }
            Held::List(inner) => {
                let (to, from) = self.recursive(inner);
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
                    stitchwort_syntax::ast::BinOp::Add,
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
                (To::Items(Expr::Var(items)), Expr::Var(from))
            }
            Held::Option(inner) => {
                let (to, from) = self.recursive(inner);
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
                (To::Function(Expr::Var(to_name)), Expr::Var(from_name))
            }
        }
    }

    /// What field `k` of `ctor` is. A data field gets a definition of its
    /// own for its description, `T.%json%field%NAME`, so that a type with
    /// no codec is found there, once, at the field.
    fn kind(&mut self, c: usize, ctor: &CtorDecl, k: usize) -> Res<Kind> {
        let field = &ctor.fields[k];
        let ty_span = field.ty.span();
        let field_kind = &self.fields[c][k];
        if *field_kind == FieldKind::Proof {
            if self.new_type {
                let written = self.written(ty_span);
                return Err(Box::new(
                    Diagnostic::error(
                        "E-MARK-FIELD",
                        format!(
                            "`{}` can't be marked `@[{}]`: it holds only a proof, which isn't \
                             written",
                            self.name.text, self.mark.name
                        ),
                    )
                    .with_label(ty_span, "a proposition")
                    .with_label(self.span, "marked here")
                    .with_note(format!(
                        "a `new` type is written as its value, and a proof has none to write. A \
                         record is written with its proofs left out, and reading one checks them \
                         again: `{{ {}: {} }}` in place of `new …`",
                        field.name.text, written
                    )),
                ));
            }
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
        if let FieldKind::Holds(held) = field_kind {
            if held.followed() {
                let (to, from) = self.recursive(held);
                let held = held.clone();
                return Ok(Kind::Recursive(Box::new(Recursive { to, from, held })));
            }
            return Err(self.not_followed(field, self.name_of(held.member())));
        }
        let given = matches!(field_kind, FieldKind::Given { .. });
        let chosen = (field.attrs.iter()).find(|a| !given && self.mark.chooses_codec(&a.name.text));
        let codec = match (chosen, field_kind) {
            (Some(a), FieldKind::Number(ty)) => (self.mark.chosen(&a.name.text))
                .find(|(t, _)| t == ty)
                .map(|(_, codec)| codec),
            _ => None,
        };
        // The numbers inside the field's type, whose codecs it is given.
        let inside: Vec<(Name, &str, &str)> = match (chosen, codec) {
            (Some(a), None) => (self.mark.chosen(&a.name.text))
                .map(|(ty, codec)| {
                    let name = self.n(&format!("%{}%number%{ty}", self.mark.name));
                    (name, ty, codec)
                })
                .collect(),
            _ => Vec::new(),
        };
        let own = Expr::Var(Name {
            text: format!("{}.described", self.mark.interface),
            span: ty_span,
        });
        let named = |(text, span): &(String, Span)| {
            Expr::Var(Name {
                text: text.clone(),
                span: *span,
            })
        };
        let described = match (field_kind, codec) {
            (
                FieldKind::Given {
                    whole: true,
                    codecs,
                    ..
                },
                _,
            ) => self.field(named(&codecs[0]), "described"),
            (FieldKind::Given { codecs, .. }, _) => (codecs.iter().rev()).fold(own, |field, c| {
                self.call(self.mark.within, vec![named(c), field])
            }),
            (_, Some(codec)) => self.field(self.var(codec), "described"),
            (_, None) => own,
        };
        let prefix = self.mark.prefix(&self.name.text);
        let name = if self.record {
            format!("{prefix}field%{}", field.name.text)
        } else {
            format!("{prefix}field%{}%{}", ctor.name.text, field.name.text)
        };
        let ty = self.call("Std.Described", vec![field.ty.clone()]);
        let ty = inside.iter().rev().fold(ty, |cod, (name, number, _)| {
            let number = self.var(&format!("Std.{number}"));
            Expr::Pi {
                name: name.clone(),
                implicit: true,
                auto: true,
                dom: Box::new(self.call(self.mark.interface, vec![number])),
                cod: Box::new(cod),
                span: self.span,
            }
        });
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
        let given =
            (inside.into_iter()).fold(self.at_params(Expr::Var(name)), |f, (x, _, codec)| {
                let arg = Expr::NamedArg(x, Box::new(self.var(codec)), self.span, Bracket::Square);
                Expr::App(Box::new(f), Box::new(arg))
            });
        Ok(Kind::Data(given))
    }

    /// The error for `field`, which holds the type `held` of the group
    /// inside something the generated functions can't go through.
    fn not_followed(&self, field: &Binder, held: &str) -> Box<Diagnostic> {
        let own = &self.name.text;
        let itself = held == own;
        Box::new(
            Diagnostic::error(
                "E-MARK-FIELD",
                format!(
                    "`{own}` can't be marked `@[{}]`: its field `{}` holds `{held}` in a way the \
                     mark can't follow",
                    self.mark.name, field.name.text
                ),
            )
            .with_label(
                field.ty.span(),
                if itself {
                    "the type itself, inside another type".to_string()
                } else {
                    format!("`{held}`, which holds `{own}`, inside another type")
                },
            )
            .with_label(self.span, "marked here")
            .with_note(format!(
                "{} directly, with the same parameters, and in `List` and `Option`. In place of a \
                 pair or another type around it, hold a record of your own marked `@[{}]`, whose \
                 field may hold `{held}` in turn; or give `{own}` an instance of `{}` by hand",
                if itself {
                    "a marked type may hold itself"
                } else {
                    "marked types may hold each other"
                },
                self.mark.name,
                self.mark.interface_shown()
            )),
        )
    }

    /// The name a field or constructor has in the format: the one its own
    /// attribute gives, exactly, or else `own` in the type's style.
    fn written_name(&self, attrs: &[Attribute], own: &str) -> String {
        attr(attrs, self.mark.rename)
            .and_then(|a| a.arg.as_ref())
            .map_or_else(
                || self.style.map_or_else(|| own.to_string(), |s| s.write(own)),
                |(arg, _)| arg.clone(),
            )
    }

    /// Where a name of the type in the format comes from, for a message, if
    /// it isn't as the program writes it.
    fn styled_from(&self, attrs: &[Attribute], own: &Name, written: &str) -> Option<String> {
        let style = attr(self.attrs, self.mark.names)?.arg.as_ref()?;
        let named = attr(attrs, self.mark.rename).is_some();
        (!named && own.text != written)
            .then(|| format!("`{}` in `{} \"{}\"`", own.text, self.mark.names, style.0))
    }

    fn clash(
        &self,
        what: &str,
        first: (&Name, &[Attribute]),
        second: (&Name, &[Attribute]),
        written: &str,
    ) -> Box<Diagnostic> {
        let label = |start: &str, (name, attrs): (&Name, &[Attribute])| match self
            .styled_from(attrs, name, written)
        {
            Some(from) => format!("{start}\"{written}\", from {from}"),
            None => format!("{start}\"{written}\""),
        };
        let (label_first, label_second) = (label("", first), label("also ", second));
        let (first, second) = (first.0, second.0);
        Box::new(
            Diagnostic::error(
                "E-MARK-NAME-CLASH",
                format!(
                    "{what} `{}` and `{}` of `{}` are both \"{written}\" in `@[{}]`'s form",
                    first.text, second.text, self.name.text, self.mark.name
                ),
            )
            .with_label(second.span, label_second)
            .with_label(first.span, label_first)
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

    /// The instance that makes the type a map's key, if it is written as
    /// words: its signature and its equation. Not for a type with
    /// parameters, which have nothing to do with its words.
    fn key_instance(&mut self) -> Option<(Decl, Decl)> {
        if self.mark.key.of_words.is_empty() || !self.params.is_empty() || !self.words() {
            return None;
        }
        let ty = self.call(self.mark.key.interface, vec![self.this()]);
        let name = self.signature(Part::Instance, &self.mark.key_name(&self.name.text), ty);
        let codec = self.var(&self.mark.instance_name(&self.name.text));
        let rhs = self.call(self.mark.key.of_words, vec![codec]);
        self.equation(&name, Vec::new(), rhs);
        let (_, signature, mut equations) = self.definitions.pop().expect("just made");
        Some((signature, equations.pop()?))
    }

    /// The instance of a mark that folds over a record's fields: `begin`
    /// takes the function from the fields to the record, `field` each
    /// field in turn, as a section, and `finish` what they make.
    fn fold(&self) -> Res<Decl> {
        let ctor = &self.ctors[0];
        if let Some(k) = self.fields[0].iter().position(|f| *f == FieldKind::Proof) {
            let field = &ctor.fields[k];
            return Err(Box::new(
                Diagnostic::error(
                    "E-MARK-FIELD",
                    format!(
                        "`{}` can't be marked `@[{}]`: its field `{}` is a fact about the others",
                        self.name.text, self.mark.name, field.name.text
                    ),
                )
                .with_label(field.ty.span(), "a proof")
                .with_label(self.span, "marked here")
                .with_note(
                    "the record is made from its fields' values, whatever they are, so nothing \
                     proves this. Give the field the fact is about a type of its own that holds \
                     the fact",
                ),
            ));
        }
        let call =
            |function: &str, args| self.call(&format!("{}.{function}", self.mark.interface), args);
        let record = Expr::Record {
            base: None,
            fields: (ctor.fields.iter())
                .map(|f| (f.name.clone(), Expr::Var(f.name.clone())))
                .collect(),
            span: self.span,
        };
        let names: Vec<Name> = ctor.fields.iter().map(|f| f.name.clone()).collect();
        let make = if names.is_empty() {
            record
        } else {
            Expr::Lam(names, Box::new(record), self.span)
        };
        let mut made = call("begin", vec![make]);
        for f in &ctor.fields {
            // At the field's type, where an error about it belongs.
            let at = |text: &str| Name {
                text: text.to_string(),
                span: f.ty.span(),
            };
            let section = at(SECTION);
            let get = Expr::Field(
                Box::new(Expr::Var(section.clone())),
                at(&f.name.text),
                NodeId::fresh(),
            );
            let get = Expr::Lam(vec![section], Box::new(get), f.ty.span());
            let step = Expr::Var(at(&format!("{}.field", self.mark.interface)));
            made = self.app(step, vec![made, get]);
        }
        Ok(Decl::Equation {
            name: self.n(&self.mark.instance_name(&self.name.text)),
            patterns: Vec::new(),
            guard: None,
            rhs: Some(call("finish", vec![made])),
            arm: None,
            span: self.span,
        })
    }

    /// Whether the type is written as words: no constructor has a field, but
    /// for the one that holds unknown words. A type that names the key for
    /// its tag asks for the object.
    fn words(&self) -> bool {
        !self.record
            && !self.ctors.is_empty()
            && (self.ctors.iter())
                .all(|c| c.fields.is_empty() || attr(&c.attrs, self.mark.other).is_some())
            && attr(self.attrs, self.mark.tag).is_none()
    }

    /// What the type's form is made of, with its fields' own definitions
    /// made: their descriptions, and the functions through the lists and
    /// options that hold a type of the group.
    fn form(&mut self) -> Res<Form> {
        let ctors = self.ctors;
        let union = !self.record;
        let tag_key = attr(self.attrs, self.mark.tag)
            .and_then(|a| a.arg.as_ref())
            .map_or_else(|| self.mark.default_tag.to_string(), |(arg, _)| arg.clone());
        let other = (ctors.iter()).position(|c| attr(&c.attrs, self.mark.other).is_some());
        // Each constructor's fields, and the names the format writes.
        let mut kinds: Vec<Vec<Kind>> = Vec::new();
        let mut tags: Vec<(String, &CtorDecl)> = Vec::new();
        for (c, ctor) in ctors.iter().enumerate() {
            let tag = self.written_name(&ctor.attrs, &ctor.name.text);
            if union && other != Some(c) {
                if let Some((_, first)) = tags.iter().find(|(t, _)| *t == tag) {
                    let (first, second) =
                        ((&first.name, &*first.attrs), (&ctor.name, &*ctor.attrs));
                    return Err(self.clash("constructors", first, second, &tag));
                }
                tags.push((tag, ctor));
            }
            let mut ctor_kinds = Vec::new();
            let mut keys: Vec<(String, &Binder)> = Vec::new();
            for (k, field) in ctor.fields.iter().enumerate() {
                let kind = self.kind(c, ctor, k)?;
                if let Some(Some(default)) = ctor.defaults.get(k)
                    && let Some(earlier) = ctor.fields[..k]
                        .iter()
                        .find(|earlier| uses_field(default, &earlier.name.text))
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
                    let key = self.key(other == Some(c), &tag_key, field);
                    if let Some((_, first)) = keys.iter().find(|(x, _)| *x == key) {
                        let (first, second) =
                            ((&first.name, &*first.attrs), (&field.name, &*field.attrs));
                        return Err(self.clash("fields", first, second, &key));
                    }
                    if union && other != Some(c) && key == tag_key {
                        return Err(Box::new(
                            Diagnostic::error(
                                "E-MARK-NAME-CLASH",
                                format!(
                                    "field `{}` of `{}` is \"{key}\" in `@[{}]`'s form, which \
                                     is the key that says which constructor a value is",
                                    field.name.text, self.name.text, self.mark.name
                                ),
                            )
                            .with_label(
                                field.name.span,
                                match self.styled_from(&field.attrs, &field.name, &key) {
                                    Some(from) => format!("\"{key}\", from {from}"),
                                    None => format!("\"{key}\""),
                                },
                            )
                            .with_note(format!(
                                "give the field another name with `@[{} \"…\"]`, or the type \
                                 another key with `@[{} \"…\"]`",
                                self.mark.rename, self.mark.tag
                            )),
                        ));
                    }
                    keys.push((key, field));
                }
                ctor_kinds.push(kind);
            }
            kinds.push(ctor_kinds);
        }
        let words = self.words();
        let mut tags: Vec<String> = tags.into_iter().map(|(tag, _)| tag).collect();
        if let Some(c) = other {
            // Written nowhere.
            tags.insert(c, ctors[c].name.text.clone());
        }
        Ok(Form {
            kinds,
            tags,
            tag_key,
            words,
            other,
        })
    }

    /// The name `field` has in the format: the tag's key in the constructor
    /// that holds unknown tags (`holds_tag`), whose field is the tag.
    fn key(&self, holds_tag: bool, tag_key: &str, field: &Binder) -> String {
        if holds_tag {
            tag_key.to_string()
        } else {
            self.written_name(&field.attrs, &field.name.text)
        }
    }

    fn field_to_data(&self, kind: &Kind, value: Expr) -> Expr {
        match kind {
            Kind::Data(described) => self.app(self.field(described.clone(), "toData"), vec![value]),
            Kind::Recursive(held) => self.to_data(&held.to, value),
            Kind::Proof(_) => unreachable!("a proof has no data"),
        }
    }

    /// The default of field `k` of constructor `c`, if it has one: the one
    /// written, or the `None` of an option whose codec is for the whole of it.
    fn default_of(&self, c: usize, k: usize) -> Option<Expr> {
        if self.none_left_out(c, k) {
            return Some(self.var("Std.Option.None"));
        }
        self.ctors[c].defaults.get(k)?.clone()
    }

    /// Whether field `k` of constructor `c` is an option that declares no
    /// default, with a codec for the whole option.
    fn none_left_out(&self, c: usize, k: usize) -> bool {
        let kind = self.fields.get(c).and_then(|fields| fields.get(k));
        !self.new_type
            && matches!(kind, Some(FieldKind::Given { option: true, .. }))
            && !matches!(self.ctors[c].defaults.get(k), Some(Some(_)))
    }

    /// What tells a reader the default of field `k` of constructor `c`.
    fn fill(&self, kind: &Kind, c: usize, k: usize) -> Fill {
        match (kind, self.default_of(c, k)) {
            (Kind::Recursive(field), Some(default)) => {
                if self.empty(&field.held, &default) {
                    Fill::Data
                } else {
                    Fill::Itself
                }
            }
            _ => (self.fills.get(c))
                .and_then(|fills| fills.get(k))
                .copied()
                .unwrap_or(Fill::Data),
        }
    }

    /// Whether the default `value` of a field that holds a type of the
    /// group is written as an empty list or `None`, or as one of those in a
    /// `new` type of the group. The generated functions give such a value
    /// back, whatever codecs the group's fields have; of any other, nothing
    /// is known before those functions are defined.
    ///
    /// Depth: one frame for each list, option or type, as the value is
    /// written.
    fn empty(&self, held: &Held, value: &Expr) -> bool {
        match (held, value) {
            (Held::List(_), Expr::List(items, _)) => items.is_empty(),
            (Held::Option(_), Expr::Var(name)) => name.text == "None",
            (Held::Member(m), Expr::App(make, value)) => {
                let Decl::Data {
                    ctors,
                    new_type: Some(_),
                    ..
                } = &self.group[*m].marked.decl
                else {
                    return false;
                };
                matches!(&**make, Expr::Var(name) if name.text == ctors[0].name.text)
                    && matches!(&self.group[*m].fields[0][0],
                        FieldKind::Holds(held) if self.empty(held, value))
            }
            _ => false,
        }
    }

    /// The type's defaults whose [`Fill`] is to be found by computing them.
    fn defaults(&self, member: usize, form: &Form) -> Vec<FieldDefault> {
        let mut defaults = Vec::new();
        for (c, kinds) in form.kinds.iter().enumerate() {
            for (k, kind) in kinds.iter().enumerate() {
                let (Kind::Data(described), Some(default)) = (kind, self.default_of(c, k)) else {
                    continue;
                };
                let back = self.app(
                    self.field(described.clone(), "fromData"),
                    vec![self.field_to_data(kind, default.clone())],
                );
                defaults.push(FieldDefault {
                    member,
                    ctor: c,
                    field: k,
                    value: default.clone(),
                    reads_back: Expr::Binary(
                        BinOp::Eq,
                        Box::new(back),
                        Box::new(self.ok(default.clone())),
                        self.span,
                    ),
                });
            }
        }
        defaults
    }

    /// The type's shape, where `member` gives the shape of a type of the
    /// group that a field holds.
    fn shape(&self, form: &Form, member: &dyn Fn(usize) -> Expr) -> Expr {
        // Depth: one frame for each list or option, as the field is written.
        fn held_shape(g: &Gen, held: &Held, member: &dyn Fn(usize) -> Expr) -> Expr {
            match held {
                Held::Member(m) | Held::Other(m) => member(*m),
                Held::List(inner) => g.call(
                    "Std.Described.Shape.SList",
                    vec![held_shape(g, inner, member)],
                ),
                Held::Option(inner) => g.call(
                    "Std.Described.Shape.SOption",
                    vec![held_shape(g, inner, member)],
                ),
            }
        }
        let shape_of = |kind: &Kind| match kind {
            Kind::Data(described) => self.field(described.clone(), "shape"),
            Kind::Recursive(field) => held_shape(self, &field.held, member),
            Kind::Proof(_) => unreachable!("a proof has no shape"),
        };
        if self.new_type {
            return shape_of(&form.kinds[0][0]);
        }
        let fields_of = |c: usize| {
            let mut fields = Vec::new();
            for (k, field) in self.ctors[c].fields.iter().enumerate() {
                let kind = &form.kinds[c][k];
                if matches!(kind, Kind::Proof(_)) {
                    continue;
                }
                let key = self.key(form.other == Some(c), &form.tag_key, field);
                let mut entries = vec![
                    (self.n("name"), self.str(&key)),
                    (self.n("shape"), shape_of(kind)),
                ];
                let fill = self.fill(kind, c, k);
                // A tag is never left out.
                if let Some(default) = self.default_of(c, k)
                    && fill != Fill::Unsaid
                    && form.other != Some(c)
                {
                    let default = match kind {
                        // At its type: `[]` says nothing of the parameters,
                        // which the group's functions take from the value.
                        Kind::Recursive(field) if !self.params.is_empty() => Expr::Ann(
                            Box::new(default.clone()),
                            Box::new(self.held_ty(&field.held)),
                            default.span(),
                        ),
                        _ => default,
                    };
                    let data = self.field_to_data(kind, default);
                    let data = if fill == Fill::Itself {
                        self.call("Std.Described.leftOut", vec![data])
                    } else {
                        data
                    };
                    let default = if self.none_left_out(c, k) {
                        self.call("Std.Described.noneLeftOut", vec![shape_of(kind), data])
                    } else {
                        self.call("Std.Option.Some", vec![data])
                    };
                    entries.push((self.n("default"), default));
                }
                fields.push(Expr::Record {
                    base: None,
                    fields: entries,
                    span: self.span,
                });
            }
            self.list(fields)
        };
        if self.record {
            return self.call(
                "Std.Described.Shape.SRecord",
                vec![self.str(&self.name.text), fields_of(0)],
            );
        }
        if form.words {
            let words = (form.tags.iter().enumerate())
                .filter(|(c, _)| form.other != Some(*c))
                .map(|(_, tag)| self.str(tag))
                .collect();
            let shape = match form.other {
                Some(_) => "Std.Described.Shape.SOpenWords",
                None => "Std.Described.Shape.SWords",
            };
            let name = self.call("Std.Option.Some", vec![self.str(&self.name.text)]);
            return self.call(shape, vec![name, self.list(words)]);
        }
        let alts = (0..self.ctors.len())
            .map(|c| Expr::Record {
                base: None,
                fields: vec![
                    (self.n("tag"), self.str(&form.tags[c])),
                    (self.n("fields"), fields_of(c)),
                ],
                span: self.span,
            })
            .collect();
        self.call(
            "Std.Described.Shape.SUnion",
            vec![
                self.str(&self.name.text),
                self.str(&form.tag_key),
                self.list(alts),
            ],
        )
    }

    /// The functions to data and back, and the instance.
    fn functions(&mut self, form: &Form) {
        let prefix = self.mark.prefix(&self.name.text);
        let ctors = self.ctors;
        let kinds = &form.kinds;
        let from_of = |g: &Self, kind: &Kind, data: Expr| match kind {
            Kind::Data(described) => g.app(g.field(described.clone(), "fromData"), vec![data]),
            Kind::Recursive(held) => g.app(held.from.clone(), vec![data]),
            Kind::Proof(_) => unreachable!("a proof has no data"),
        };

        // To data.
        let to_ty = self.arrow(self.this(), self.data_ty());
        let to_name = self.signature(Part::To, &format!("{prefix}to"), to_ty);
        let whole = self.n("%r");
        if self.new_type {
            let field = &ctors[0].fields[0];
            // By a pattern where it holds a type of the group, which must
            // be seen to be a part of what the function got.
            let (pattern, value) = if matches!(kinds[0][0], Kind::Recursive(_)) {
                let value = self.n("%a0");
                let pattern = Pattern::Ctor(
                    self.n(&self.name.text),
                    vec![Pattern::Var(value.clone())],
                    self.span,
                );
                (pattern, Expr::Var(value))
            } else {
                let value = self.field(Expr::Var(whole.clone()), &field.name.text);
                (Pattern::Var(whole.clone()), value)
            };
            let rhs = self.field_to_data(&kinds[0][0], value);
            self.equation(&to_name, vec![pattern], rhs);
        } else if self.record {
            // By a pattern, not by projections: a record that holds itself
            // must be seen to give its functions a part of what it got.
            let mut fields = Vec::new();
            let mut data = Vec::new();
            for (k, field) in ctors[0].fields.iter().enumerate() {
                if !matches!(kinds[0][k], Kind::Proof(_)) {
                    let x = self.n(&format!("%a{k}"));
                    data.push(self.field_to_data(&kinds[0][k], Expr::Var(x.clone())));
                    fields.push((field.name.clone(), Pattern::Var(x)));
                }
            }
            let pattern = Pattern::Record {
                after: None,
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
                        data.push(self.field_to_data(kind, Expr::Var(x.clone())));
                        patterns.push(Pattern::Var(x));
                    }
                }
                let pattern = Pattern::Ctor(
                    self.n(&format!("{}.{}", self.name.text, ctor.name.text)),
                    patterns,
                    self.span,
                );
                let data = if form.words && form.other == Some(c) {
                    data.pop().expect("it has one field, a text")
                } else if form.words {
                    self.call("Std.Described.Data.DText", vec![self.str(&form.tags[c])])
                } else {
                    self.case(c, data)
                };
                self.equation(&to_name, vec![pattern], data);
            }
        }

        // From data: each field read in turn under its own name, so that a
        // proof's proposition means what it says; then the value.
        let from_ty = self.arrow(self.data_ty(), self.result_ty(self.this()));
        let from_name = self.signature(Part::From, &format!("{prefix}from"), from_ty);
        // A constructor with a default that its data doesn't give back has a
        // second equation, for data read with a key left out
        // (`Std.Described.fieldsData`). The first stays as it would be
        // without one, so that what is proved of the data of a value
        // doesn't meet the question.
        let readings = ctors.iter().enumerate().flat_map(|(c, ctor)| {
            let itself = (kinds[c].iter().enumerate())
                .any(|(k, kind)| !self.new_type && self.fill(kind, c, k) == Fill::Itself);
            [(c, ctor, false), (c, ctor, true)]
                .into_iter()
                .take(if itself { 2 } else { 1 })
        });
        let readings: Vec<(usize, &CtorDecl, bool)> = if form.words {
            Vec::new()
        } else {
            readings.collect()
        };
        for (c, ctor, left_out) in readings {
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
            // Its default, likewise.
            let given = |g: &Self, k: usize| g.n(&format!("%v{k}"));
            for (k, field) in ctor.fields.iter().enumerate().rev() {
                match &kinds[c][k] {
                    Kind::Proof(proposition) => {
                        let why = format!("`{}` needs {proposition}", self.name.text);
                        body = Expr::If {
                            binder: Some(field.name.clone()),
                            cond: Box::new(field.ty.clone()),
                            then: Box::new(body),
                            otherwise: Box::new(
                                self.call("Std.Described.refuseRule", vec![self.str(&why)]),
                            ),
                            span: field.ty.span(),
                        };
                    }
                    kind => {
                        let d = self.n(&format!("%d{k}"));
                        let read = match kind {
                            Kind::Data(_) => self.app(
                                self.field(Expr::Var(taken(self, k)), "fromData"),
                                vec![Expr::Var(d.clone())],
                            ),
                            kind => from_of(self, kind, Expr::Var(d.clone())),
                        };
                        let read =
                            if left_out && self.fill(kind, c, k) == Fill::Itself {
                                Expr::If {
                                    binder: None,
                                    cond: Box::new(self.call(
                                        "Std.Described.isLeftOut",
                                        vec![Expr::Var(d.clone())],
                                    )),
                                    then: Box::new(self.ok(Expr::Var(given(self, k)))),
                                    otherwise: Box::new(read),
                                    span: self.span,
                                }
                            } else {
                                read
                            };
                        let read = if self.new_type {
                            read
                        } else {
                            let key = self.key(form.other == Some(c), &form.tag_key, field);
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
                        name: taken(self, k),
                        ty: None,
                        value: Box::new(described.clone()),
                        body: Box::new(body),
                        span: self.span,
                    };
                }
            }
            for (k, kind) in kinds[c].iter().enumerate().rev() {
                if let Some(default) = self.default_of(c, k)
                    && left_out
                    && self.fill(kind, c, k) == Fill::Itself
                {
                    body = Expr::Let {
                        name: given(self, k),
                        ty: Some(Box::new(ctor.fields[k].ty.clone())),
                        value: Box::new(default),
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
            let pattern = if left_out {
                Pattern::Ctor(
                    self.n("Std.Described.Data.DList"),
                    vec![self.list_pattern(vec![pattern])],
                    self.span,
                )
            } else {
                pattern
            };
            self.equation(&from_name, vec![pattern], body);
        }
        if form.words {
            let words = (ctors.iter().zip(&form.tags).enumerate())
                .filter(|(c, _)| form.other != Some(*c))
                .map(|(_, (ctor, tag))| {
                    let value = self.var(&format!("{}.{}", self.name.text, ctor.name.text));
                    self.call("Std.Pair.MkPair", vec![self.str(tag), value])
                })
                .collect();
            let data = self.n("%d");
            let mut read = vec![self.list(words), Expr::Var(data.clone())];
            let function = match form.other {
                Some(c) => {
                    let other = format!("{}.{}", self.name.text, ctors[c].name.text);
                    read.insert(0, self.var(&other));
                    self.mark.read_open_word
                }
                None => self.mark.read_word,
            };
            let rhs = self.call(function, read);
            self.equation(&from_name, vec![Pattern::Var(data)], rhs);
        } else if !self.new_type {
            let rhs = self.call("Std.Described.notA", vec![self.str(&self.name.text)]);
            self.equation(&from_name, vec![Pattern::Wildcard(self.span)], rhs);
        }

        // The instance.
        self.instance_signature();
        let instance = self.n(&self.mark.instance_name(&self.name.text));
        let described = Expr::Record {
            base: None,
            fields: vec![
                (
                    self.n("shape"),
                    self.at_params(self.var(&format!("{prefix}shape"))),
                ),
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
    }
}

/// The error for a constructor that is to hold unknown words or tags and
/// can't, as far as its declaration says. That its field is a text is asked
/// of the checked type (`derive_mark.rs`).
fn other_misused(mark: &Mark, ty: &Name, ctors: &[CtorDecl]) -> Res<()> {
    let mut first: Option<&CtorDecl> = None;
    for ctor in ctors {
        let Some(a) = attr(&ctor.attrs, mark.other) else {
            continue;
        };
        let refuse = |why: String, note: String| {
            Diagnostic::error(
                "E-MARK",
                format!(
                    "`{}` can't be used on `{}`: {why}",
                    mark.other, ctor.name.text
                ),
            )
            .with_label(a.span, "here")
            .with_note(note)
        };
        if let Some(first) = first {
            return Err(Box::new(
                refuse(
                    format!("`{}` of `{}` has it already", first.name.text, ty.text),
                    "one constructor holds every word or tag that no other has".to_string(),
                )
                .with_label(first.name.span, "the first"),
            ));
        }
        if ctor.fields.len() != 1 {
            let count = match ctor.fields.len() {
                0 => "no field".to_string(),
                n => format!("{n} fields"),
            };
            return Err(Box::new(refuse(
                format!("it has {count}"),
                format!(
                    "its one field, a `Text`, holds the word or tag that was read: `@[{}] {} \
                     (word: Text)`",
                    mark.other, ctor.name.text
                ),
            )));
        }
        let mut names = ctor.attrs.iter().chain(&ctor.fields[0].attrs);
        if let Some(name) = names.find(|a| a.name.text == mark.rename) {
            return Err(Box::new(
                refuse(
                    format!("`{}` is on it too", mark.rename),
                    "it is written as the text it holds, so there is nothing to name".to_string(),
                )
                .with_label(name.span, "names nothing"),
            ));
        }
        first = Some(ctor);
    }
    Ok(())
}

/// Whether a field's default uses the earlier field `name`: not where the
/// name is a record's label, or bound inside the default.
fn uses_field(default: &Expr, name: &str) -> bool {
    free_names_of(default).iter().any(|r| match r {
        Ref::Name(n) => n.text.split('.').next() == Some(name),
        Ref::Dot(..) => false,
    })
}

/// Makes the shapes of a group's types.
///
/// A shape stands alone, and inside a record's or a union's its name may
/// stand for it (`SRef`). So the shape of `Block` has that of a `Step` it
/// holds written out in it, where a `Block` is the name, and there is
/// another of `Step` alone. Each is a definition, made once for what it
/// refers to outside itself, since writing them all out would repeat them
/// for every way to one.
struct Shapes<'a, 'b> {
    gens: &'b mut [Gen<'a>],
    forms: &'b [Form],
    /// The name of the shape of a type inside those types, in order.
    made: BTreeMap<(usize, Vec<usize>), String>,
    definitions: Vec<Definition>,
}

impl Shapes<'_, '_> {
    /// The types of the group that `m` holds.
    fn held(&self, m: usize) -> Vec<usize> {
        (self.gens[m].fields.iter().flatten())
            .filter_map(|kind| match kind {
                FieldKind::Holds(held) => Some(held.member()),
                _ => None,
            })
            .collect()
    }

    /// The types of `inside` that the shape of `m` refers to by name.
    fn referred(&self, m: usize, inside: &[usize]) -> Vec<usize> {
        let mut seen = vec![m];
        let mut next = 0;
        while next < seen.len() {
            if !inside.contains(&seen[next]) {
                for held in self.held(seen[next]) {
                    if !seen.contains(&held) {
                        seen.push(held);
                    }
                }
            }
            next += 1;
        }
        seen.retain(|t| inside.contains(t));
        seen.sort_unstable();
        seen
    }

    /// The name of the shape of `m` where it is inside the types `inside`
    /// and refers to them all.
    ///
    /// Depth: at most two frames for each type of the group, since `inside`
    /// grows but at `new` types, and those can't follow each other round
    /// ([`nameless_cycle`]).
    fn of(&mut self, m: usize, inside: Vec<usize>) -> String {
        let key = (m, inside);
        if let Some(name) = self.made.get(&key) {
            return name.clone();
        }
        let mut name = format!("{}shape", self.gens[m].mark.prefix(&self.gens[m].name.text));
        for t in &key.1 {
            name.push('%');
            name.push_str(&self.gens[*t].name.text);
        }
        let mut within = key.1.clone();
        if !self.gens[m].new_type {
            within.push(m);
        }
        let held: BTreeMap<usize, Option<String>> = (self.held(m).into_iter())
            .map(|t| {
                let shape = (!within.contains(&t)).then(|| {
                    let referred = self.referred(t, &within);
                    self.of(t, referred)
                });
                (t, shape)
            })
            .collect();
        self.made.insert(key, name.clone());
        let g = &mut self.gens[m];
        let shape = g.shape(&self.forms[m], &|t| match &held[&t] {
            Some(shape) => g.at_params(g.var(shape)),
            None => g.call("Std.Described.Shape.SRef", vec![g.str(g.name_of(t))]),
        });
        let ty = g.var("Std.Described.Shape");
        let defined = g.signature(Part::Shape, &name, ty);
        g.equation(&defined, Vec::new(), shape);
        let (_, signature, equations) = g.definitions.pop().expect("just made");
        self.definitions.push(Definition {
            member: m,
            signature,
            equations,
        });
        name
    }
}

#[cfg(test)]
mod tests {
    use super::Style;

    /// `name` in each style, in the order of [`Style::ALL`].
    fn written(name: &str) -> [String; 5] {
        Style::ALL.map(|(_, style)| style.write(name))
    }

    #[test]
    fn a_name_is_written_in_each_style() {
        let all = [
            "first_time_contributor",
            "firstTimeContributor",
            "FirstTimeContributor",
            "FIRST_TIME_CONTRIBUTOR",
            "first-time-contributor",
        ];
        for name in [
            "firstTimeContributor",
            "FirstTimeContributor",
            "first_time_contributor",
        ] {
            assert_eq!(written(name), all);
        }
        for (style, _) in Style::ALL {
            assert_eq!(Style::named(style).unwrap().write("a").to_lowercase(), "a");
        }
    }

    #[test]
    fn words_split_at_capitals_and_digits_stay_with_the_word_before() {
        let snake = |name: &str| Style::Snake.write(name);
        for (name, words) in [
            ("userID", "user_id"),
            ("HTTPServer", "http_server"),
            ("last4", "last4"),
            ("line1Address", "line1_address"),
            ("SHA256Sum", "sha256_sum"),
            ("id", "id"),
            ("None_", "none"),
            ("type'", "type"),
            ("état", "état"),
        ] {
            assert_eq!(snake(name), words, "{name}");
        }
        assert_eq!(Style::Camel.write("userID"), "userId");
        assert_eq!(Style::Camel.write("HTTPServer"), "httpServer");
        assert_eq!(Style::Pascal.write("last4"), "Last4");
    }
}
