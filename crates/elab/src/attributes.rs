//! Attributes, `@[…]` (docs/proposals/attributes.md, docs/syntax.md
//! "Attributes"): **the** registry of the attributes the compiler accepts,
//! and their validation. The parser keeps attributes on data types,
//! constructors, fields and definitions (and refuses them anywhere else);
//! here each one is either consumed by its target or refused, never
//! silently dropped.
//!
//! Valid `js.*` attributes don't change the checked core declarations, the
//! kernel's judgments, or evaluation: they say how a data type crosses the
//! JavaScript boundary, resolved once into the type's [`JsRepr`], which only
//! the JS backend reads (§4.4, §4.6). They aren't hashed (D598).

use std::rc::Rc;

use stitchwort_core::js_repr::{self, Clash, JsRepr, PROTO, Requested};
use stitchwort_core::registry::Builtin;
use stitchwort_core::{DataId, Term};
use stitchwort_syntax::ast::{self, Attribute, Decl};
use stitchwort_syntax::{Diagnostic, Span};

use crate::{Elaborator, Result};

/// What an attribute can be written on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Target {
    /// A data type with constructors (not a record).
    DataType,
    Ctor,
    /// A constructor's or a record's field that has a property in JS.
    Field,
    /// A record type.
    Record,
    /// A `new` type, for what a record's field can have: its one field has no
    /// name to write it before. What a record can have, it can too.
    NewType,
    Interface,
    /// A plain definition (not a theorem, instance, synonym or export).
    Definition,
    /// An exported definition.
    Export,
    /// A local `def` (a local theorem can't have attributes).
    Local,
    /// A top-level theorem.
    Theorem,
    /// An instance.
    Instance,
}

impl Target {
    fn describe(self) -> &'static str {
        match self {
            Target::DataType => "a data type",
            Target::Ctor => "a constructor",
            Target::Field => "a field",
            Target::Record => "a record",
            Target::NewType => "a `new` type",
            Target::Interface => "an interface",
            Target::Definition => "a definition",
            Target::Export => "an exported definition",
            Target::Local => "a local definition",
            Target::Theorem => "a theorem",
            Target::Instance => "an instance",
        }
    }
}

/// `@[noReceiver]`: the definition, in a type's namespace, isn't meant to
/// be called with `.` or `|>`, so `L-RECEIVER-FIRST` doesn't apply to
/// it (D309): a helper, or a `Prop` whose order reads better as it is.
pub(crate) const NO_RECEIVER: &str = "noReceiver";

/// `@[tailrec]`: every recursive call of the definition must be a tail call
/// (docs/proposals/tailrec.md), checked by `tailrec.rs`.
pub(crate) const TAILREC: &str = "tailrec";

/// `@[reading]`: the theorem, `test = True ↔ P` or `test = False ↔ P`,
/// says what its test reads as (docs/proposals/bool-as-proposition.md §5),
/// checked and filed by `reading.rs`.
pub(crate) const READING: &str = "reading";

/// `@[time "f"]`: the theorem, `∀ … => T ≤ g …`, declares `g` as `f`'s
/// time function, a bound on the calls `f` makes (`time.rs`,
/// `Elaborator::declare_time_of`): for a definition whose time can't be
/// derived because it computes with a quotient.
pub(crate) const TIME: &str = "time";

/// `@[nativeTime "f"]`: the definition is the trusted time of `f`, a
/// definition the runtimes replace with a native (`Array.getOr`), so that
/// `f.time` is what the native costs rather than what `f`'s definition
/// would (`time.rs`, `Elaborator::declare_native_time`). Only in the
/// standard library, and not proved: the audit checks it.
pub(crate) const NATIVE_TIME: &str = "nativeTime";

/// `@[shared.read "the database"]`: the definition reads something others may
/// change meanwhile; the string says what, for messages, and ties it to the
/// definitions that write it and the one that does several of these as one
/// (`lint_split.rs`).
pub(crate) const SHARED_READ: &str = "shared.read";

/// `@[shared.write "the database"]`: the definition changes it.
pub(crate) const SHARED_WRITE: &str = "shared.write";

/// `@[shared.whole "the database"]`: the definition runs the computation it
/// is given as one step, with nobody else in between.
pub(crate) const SHARED_WHOLE: &str = "shared.whole";

/// `@[shared.apart]`, in the standard library only: the definition runs the
/// functions it is given for others, later and each by itself, as a server
/// runs its handler. So a check made before it, which only decides whether it
/// starts, is not a read that their writes rest on (`lint_split.rs`). The name
/// is provisional.
pub(crate) const SHARED_APART: &str = "shared.apart";

/// `@[audit.byWord]`, in the standard library only: a value of the type, or
/// a call of the definition, pairs a text sent to something outside with
/// what the author says it means; an instance of the interface says how
/// what is outside treats a type. An operation that answers with a value of
/// a marked type is marked with it. `stitchwort audit` lists the definitions
/// of a program that make or perform one ([`crate::library::ByWord`]).
pub(crate) const BY_WORD: &str = "audit.byWord";

/// `@[audit.given]`, in the standard library only: of two instances of the
/// interface for one type, what is outside is treated by the one the compiler
/// finds, so a call given another is its author's word
/// ([`crate::given_instances`]). On a definition: the same of every instance
/// that a call of it takes, of whatever interface.
pub(crate) const GIVEN: &str = "audit.given";

/// `@[loop.moved]`, in the standard library only: the theorem is an equation
/// `translate m (F … f …) = F … (x => translate m (f x)) …` of a loop `F`, by which a law
/// about loops fits one that was moved whole into a larger row
/// ([`crate::moved_loop`]). The name is provisional.
pub(crate) const LOOP_MOVED: &str = "loop.moved";

/// `@[thunk.eta]`, in the standard library only: the theorem is
/// `(() => run ()) = run`, for any `run`, named by the message where that is
/// all that two sides differ in (`Ctx::thunk_note`). The name is provisional.
pub(crate) const THUNK_ETA: &str = "thunk.eta";

/// `@[moved.pure]`, in the standard library only: the theorem is the equation
/// of a program that performs nothing, moved to other abilities, with its
/// result. `byComputing` rewrites with it where its sides differ in such a move
/// ([`crate::moved_pure`]), and the note for two that do names it (`moves_note`
/// in `check/messages.rs`). The name is provisional.
pub(crate) const MOVED_PURE: &str = "moved.pure";

/// `@[auto.help "TEXT"]`, in the standard library only: a note for an error
/// that says an automatic argument of a call of the definition can't be
/// settled, a proof that stays undecided or an instance that doesn't fit the
/// others ([`Elaborator::auto_help`]), or that `cases`, written as an argument
/// of the call, doesn't prove it. Not for one that is false or that there
/// is no instance for, which the error says itself. Also for an ability that
/// an argument performs and its parameter's type hasn't, and for a proof that
/// doesn't fit, where a call of the definition is one of the two types and its
/// own implicit row has been given abilities, or is given a program that was
/// moved to its row from a smaller one, where the other type's isn't.
pub(crate) const AUTO_HELP: &str = "auto.help";

/// One attribute the compiler knows.
#[derive(Clone, Copy)]
pub(crate) struct Spec {
    pub(crate) name: &'static str,
    /// Where it may be written.
    targets: &'static [Target],
    /// What its string argument means, for messages: `"KEY"`; empty for an
    /// attribute that takes none (`@[js.optional]`).
    pub(crate) argument: &'static str,
    /// One line, for messages and the reference.
    pub(crate) doc: &'static str,
}

/// Every attribute the compiler accepts (D597: a closed set). All but
/// `js.optional` take one string. Bare names (`@[inline]`) are reserved for language-level
/// attributes; `js.` is the JavaScript backend's. What else a new one touches
/// is listed in docs/codes/README.md.
pub(crate) const REGISTRY: &[Spec] = &[
    Spec {
        name: NO_RECEIVER,
        targets: &[Target::Definition],
        argument: "",
        doc: "a definition in a type's namespace that isn't called with `.` or `|>` (a helper, \
              or a `Prop`), so it may take the type's value after another parameter without \
              the warning `L-RECEIVER-FIRST`",
    },
    Spec {
        name: TAILREC,
        targets: &[Target::Definition, Target::Export, Target::Local],
        argument: "",
        doc: "every recursive call of the definition is a tail call, so it runs as a loop \
              (constant frames) on every backend; a call that isn't one is `E-TAILREC`",
    },
    Spec {
        name: READING,
        targets: &[Target::Theorem],
        argument: "",
        doc: "a theorem `test = True ↔ P` (or `= False`) that says what its test reads as, so \
              a fact about the test can be taken apart and built like `P`, and `.read` gives \
              `P`; one per test, declared with the test's function",
    },
    Spec {
        name: TIME,
        targets: &[Target::Theorem],
        argument: "DEFINITION",
        doc: "a theorem `∀ … => T ≤ g …`, where `T` is the time derived from the named \
              definition's body (on every representative of a quotient it computes with), \
              that makes `g` that definition's time, `f.time`: a bound, proved",
    },
    Spec {
        name: NATIVE_TIME,
        targets: &[Target::Definition],
        argument: "DEFINITION",
        doc: "in the standard library only: the definition, taking the named runtime native's \
              parameters and returning a `Nat`, is that native's time, `f.time`, trusted rather \
              than proved (an `Array` operation's cost on the machine)",
    },
    Spec {
        name: crate::walk::WALK,
        targets: &[Target::Theorem],
        argument: "",
        doc: "a theorem `R … (() => f x…) post` that a walk (`byWalking`) uses at a call of `f` \
              in family `R`; one per function and family",
    },
    Spec {
        name: crate::walk::WALK_BIND,
        targets: &[Target::Theorem],
        argument: "",
        doc: "a family's lemma for `() => j (p())`, from a lemma about `p` and one about `j` of \
              each value, that a walk uses at a call whose value is used",
    },
    Spec {
        name: crate::walk::WALK_DONE,
        targets: &[Target::Theorem],
        argument: "",
        doc: "a family's lemma for `() => x`, that a walk uses at a value",
    },
    Spec {
        name: crate::walk::WALK_WEAKEN,
        targets: &[Target::Theorem],
        argument: "",
        doc: "a family's lemma from one post to a weaker one, that a walk uses where a lemma's \
              post isn't the goal's",
    },
    Spec {
        name: crate::lint::ALLOW,
        targets: &[
            Target::Definition,
            Target::Export,
            Target::Theorem,
            Target::Instance,
        ],
        argument: "LINT",
        doc: "the lint of that name (`match-some`) doesn't report on the declaration; one \
              `allow` per lint, as many as needed (docs/syntax.md, \"Lints\")",
    },
    Spec {
        name: crate::marks::MARK,
        targets: &[Target::Interface],
        argument: "NAME",
        doc: "in the standard library only: declares the mark `@[NAME]`, which gives a record \
              its instance of the interface, made by the interface's `begin`, `field` (given \
              each of the record's fields) and `finish` (docs/syntax.md, \"Marks\")",
    },
    Spec {
        name: crate::marks::MARK_HELP,
        targets: &[Target::Interface],
        argument: "TEXT",
        doc: "beside `@[mark]`: what the type of a marked record's field must be, and what to do \
              with one that isn't, for the error about such a field",
    },
    Spec {
        name: crate::marks::MARK_WORDS,
        targets: &[Target::Interface],
        argument: "TEXT",
        doc: "beside `@[mark]`: for each interface that the type of a marked record's field may \
              need, the library function that gives its instance from a `Spelling`, and the one \
              that gives it from a `Spelling.Open`, for the error about a field whose type's \
              constructors have no fields, or one of them a text for any other word",
    },
    Spec {
        name: "json",
        targets: &[Target::DataType, Target::Record],
        argument: "",
        doc: "the type converts to and from JSON: it gets its `Json.Codec`, written from its \
              declaration; one whose constructors all have no fields is text, the \
              constructor's name (docs/syntax.md, \"Marks\")",
    },
    Spec {
        name: "json.name",
        targets: &[Target::Ctor, Target::Field],
        argument: "NAME",
        doc: "a field's key, or a constructor's tag, in the JSON of a type marked `@[json]` \
              (without it, the Stitchwort name)",
    },
    Spec {
        name: "json.names",
        targets: &[Target::DataType, Target::Record],
        argument: "STYLE",
        doc: "the style that a type marked `@[json]` writes its names in, its fields' keys and \
              its constructors' words or tags: `snake_case`, `camelCase`, `PascalCase`, \
              `SCREAMING_SNAKE_CASE` or `kebab-case`; `json.name` on one gives it exactly",
    },
    Spec {
        name: "json.tag",
        targets: &[Target::DataType],
        argument: "KEY",
        doc: "the key that says which constructor a JSON object is, for a type marked \
              `@[json]` (without it, `tag`); a type whose constructors all have no fields \
              is an object only with this, and text without it",
    },
    Spec {
        name: "json.other",
        targets: &[Target::Ctor],
        argument: "",
        doc: "on one constructor, whose one field is a `Text`, of a type marked `@[json]`: it \
              holds any word or tag that no other constructor has, and is written as that; \
              without it an unknown one is refused",
    },
    Spec {
        name: "json.text",
        targets: &[Target::Field, Target::NewType],
        argument: "",
        doc: "a `Nat` or `Int` field of a type marked `@[json]`, or each one inside the \
              field's type (`List Nat`), is written as text, `\"123\"`, so no reader loses \
              its digits",
    },
    Spec {
        name: "json.digits",
        targets: &[Target::Field, Target::NewType],
        argument: "",
        doc: "a `Nat` or `Int` field of a type marked `@[json]`, or each one inside the \
              field's type (`List Nat`), is written as a JSON number with all its digits, \
              which readers that keep numbers as floats round past 2^53",
    },
    Spec {
        name: "json.as",
        targets: &[Target::Field, Target::NewType],
        argument: "VALUE",
        doc: "the `Json.Codec` that a field of a type marked `@[json]` is written and read with, \
              by its name, such as `Json.seconds`: one for the field's type, or for a type it \
              holds (each `Instant` of a `List Instant`)",
    },
    Spec {
        name: "json.either",
        targets: &[Target::Field, Target::NewType],
        argument: "",
        doc: "a whole number, or each one inside the field's type, is read as a number or in \
              quotes, `3` or `\"3\"`; it is written as without this, so a `Nat` or an `Int` \
              still needs `json.text` or `json.digits`",
    },
    Spec {
        name: "js.tag",
        targets: &[Target::DataType],
        argument: "KEY",
        doc: "the key of the property that says which constructor a JS object is (without it, \
              `$tag`)",
    },
    Spec {
        name: "js.enum",
        targets: &[Target::DataType],
        argument: "",
        doc: "a type whose constructors have no fields crosses as a string union, each \
              constructor as a string (its name, or its `js.name`), instead of as tagged \
              objects",
    },
    Spec {
        name: "js.name",
        targets: &[Target::Ctor, Target::Field],
        argument: "NAME",
        doc: "a constructor's tag value, or a field's key, in JS (without it, the Stitchwort \
              name, with each `'` as `$`)",
    },
    Spec {
        name: SHARED_READ,
        targets: &[Target::Definition],
        argument: "WHAT",
        doc: "the definition reads what the string names, which others may change meanwhile, so \
              `L-SPLIT-TRANSACTION` can tell when a write rests on it",
    },
    Spec {
        name: SHARED_WRITE,
        targets: &[Target::Definition],
        argument: "WHAT",
        doc: "the definition changes what the string names, which others use too",
    },
    Spec {
        name: SHARED_WHOLE,
        targets: &[Target::Definition],
        argument: "WHAT",
        doc: "the definition runs the computation it is given as one step on what the string \
              names: nobody else comes in between",
    },
    Spec {
        name: SHARED_APART,
        targets: &[Target::Definition],
        argument: "",
        doc: "in the standard library only: the definition runs the functions it is given for \
              others, later and each by itself, as a server does, so for \
              `L-SPLIT-TRANSACTION` a check that only decides whether it starts is not a read \
              that their writes rest on",
    },
    Spec {
        name: THUNK_ETA,
        targets: &[Target::Theorem],
        argument: "",
        doc: "in the standard library only: the equation `(() => run ()) = run`, which the \
              message names where two sides differ in nothing else",
    },
    Spec {
        name: MOVED_PURE,
        targets: &[Target::Theorem],
        argument: "",
        doc: "in the standard library only: the equation of a program that performs nothing, \
              moved to other abilities, with its result, which the message names where two \
              sides differ in such a move",
    },
    Spec {
        name: LOOP_MOVED,
        targets: &[Target::Theorem],
        argument: "",
        doc: "in the standard library only: an equation that moves a loop from its function's \
              abilities to a larger row, `translate m (xs.map f) = xs.map (x => translate m (f \
              x))`, by which a law about the loop fits `rows.map .view` where `view` performs \
              less than the program",
    },
    Spec {
        name: BY_WORD,
        targets: &[
            Target::DataType,
            Target::Record,
            Target::Interface,
            Target::Definition,
        ],
        argument: "",
        doc: "in the standard library only: what a value of the type, an instance of the \
              interface, or a call of the definition says of something outside the program is \
              its author's word, so `stitchwort audit` lists the definitions of a program that \
              make one",
    },
    Spec {
        name: GIVEN,
        targets: &[Target::Interface, Target::Definition],
        argument: "",
        doc: "in the standard library only: something outside the program is treated by the \
              instance the compiler finds for a type, so `stitchwort audit` lists the \
              definitions of a program that pass a call another one by name: an instance of \
              the interface, or any that a call of the definition takes",
    },
    Spec {
        name: AUTO_HELP,
        targets: &[Target::Definition],
        argument: "TEXT",
        doc: "in the standard library only: what to write instead, for the error that an \
              automatic argument of a call of the definition can't be settled, a proof that \
              isn't decided as the program is compiled or an instance that doesn't fit the \
              other arguments",
    },
    Spec {
        name: "js.optional",
        targets: &[Target::Field],
        argument: "",
        doc: "a constructor field of type `Option T` crosses as an optional property `f?: T`, \
              absent for `None`, instead of `f: T | undefined`",
    },
    Spec {
        name: "js.unboxed",
        targets: &[Target::Record],
        argument: "",
        doc: "a record without parameters, with exactly one field that has a property, crosses \
              as that field's own JS form (a `Text` field as a `string`), not as an object, and \
              its TypeScript type is an alias of the field's",
    },
];

/// What a definition's attributes say.
#[derive(Default)]
pub(crate) struct DefinitionAttributes {
    /// `@[noReceiver]`.
    pub(crate) no_receiver: bool,
    /// Where `@[tailrec]` is written, if it is.
    pub(crate) tailrec: Option<Span>,
    /// Where `@[reading]` is written, if it is.
    pub(crate) reading: Option<Span>,
    /// `@[time "f"]`: the definition named, and where it is written.
    pub(crate) time: Option<(String, Span)>,
    /// `@[nativeTime "f"]`: the native named, and where it is written.
    pub(crate) native_time: Option<(String, Span)>,
    /// A walk attribute (`@[walk]`, `@[walk.bind]`, …) and where it is
    /// written, if there is one (`walk.rs`).
    pub(crate) walk: Option<(&'static str, Span)>,
    /// `@[shared.read "…"]`, `@[shared.write "…"]`, `@[shared.whole "…"]` or
    /// `@[shared.apart]`: which, and the string, empty for the last.
    pub(crate) shared: Option<(&'static str, String)>,
    /// `@[auto.help "…"]`: the string.
    pub(crate) auto_help: Option<String>,
}

/// Where a group of attributes is written, for checking and for messages.
#[derive(Clone, Copy)]
enum Place<'a> {
    Target(Target),
    /// A record type: no tag, so only `js.unboxed` applies to it.
    Record,
    /// A `new` type.
    NewType,
    /// Something no attribute applies to: `"a theorem"`.
    Other(&'a str),
}

/// The attributes of one place, checked: each one's spec and argument.
struct Checked<'a> {
    attrs: Vec<(Spec, &'a Attribute, &'a str)>,
}

impl Checked<'_> {
    fn get(&self, name: &str) -> Option<(&Attribute, &str)> {
        self.attrs
            .iter()
            .find(|(spec, ..)| spec.name == name)
            .map(|(_, a, arg)| (*a, *arg))
    }
}

/// The attributes there are: the registry's, and the marks the library
/// declares.
fn known_names() -> impl Iterator<Item = &'static str> {
    let declared = crate::marks::all().filter(|m| m.made == crate::marks::Made::Folded);
    (REGISTRY.iter().map(|s| s.name)).chain(declared.map(|m| m.name))
}

/// The note listing what there is.
fn known() -> String {
    let names: Vec<String> = known_names().map(|name| format!("`{name}`")).collect();
    let list = match names.as_slice() {
        [init @ .., last] if !init.is_empty() => format!("{} and {last}", init.join(", ")),
        _ => names.join(""),
    };
    format!("the attributes are {list}")
}

/// The spec of attribute `a`, or `E-ATTRIBUTE-UNKNOWN`.
fn spec(a: &Attribute) -> Result<Spec> {
    if let Some(spec) = REGISTRY.iter().find(|s| s.name == a.name.text) {
        return Ok(*spec);
    }
    if let Some(mark) = crate::marks::all().find(|m| m.name == a.name.text) {
        return Ok(Spec {
            name: mark.name,
            targets: &[Target::DataType, Target::Record],
            argument: "",
            doc: "the type gets the instance the library's mark gives, written from its \
                  declaration",
        });
    }
    let mut d = Diagnostic::error(
        "E-ATTRIBUTE-UNKNOWN",
        format!("unknown attribute `{}`", a.name.text),
    )
    .with_label(a.name.span, "not an attribute the compiler knows");
    let near = known_names()
        .map(|name| (crate::scope::edit_distance(name, &a.name.text), name))
        .filter(|(d, _)| *d <= 3)
        .min();
    if let Some((_, best)) = near {
        d = d.with_note(format!("did you mean `{best}`?"));
    }
    Err(d.with_note(known()))
}

/// Why a field of a marked type doesn't convert, by the instance that is
/// missing: of the mark's interface, unless the variant says another.
#[derive(Clone, PartialEq, Eq)]
pub(crate) enum FieldProblem {
    Function,
    /// A number that one of the mark's attributes would write, by its name
    /// in the mark's table.
    Number(&'static str),
    /// The type of a map's keys, which the program declares: the instance
    /// of the keys' interface to write, `None` where another note shows it
    /// ([`crate::interfaces::words_note`]).
    Key {
        write: Option<String>,
    },
    /// The type of a map's keys, which is the library's.
    LibraryKey,
    /// The type of a map's keys, which is one of the marked type's
    /// parameters.
    ParameterKey,
    /// A type that needs an instance of some other interface, which the
    /// instance for the field's type asks for.
    Asked,
    /// A type of the library's, which a program can neither mark nor give
    /// an instance.
    Library,
    /// A type the program declares, named alone: it can be marked.
    Unmarked,
    /// The program's, without a mark, and its constructors, of which this is
    /// the first, have no fields: marked, it is written as words.
    UnmarkedWords(String),
    /// A type with an instance of the module's that isn't checked yet,
    /// since it needs the marked type's.
    Waits,
    Other,
}

/// The error for a proof field of the type `ty`, marked with `mark`, whose
/// fact can't be decided: `d` is the search's error, in the function that
/// reads a value, where the fact is decided again.
///
/// `later` are the module's decision procedures that are checked after the mark.
pub(crate) fn mark_proof_error(
    mark: &crate::marks::Mark,
    ty: &str,
    d: &Diagnostic,
    later: &[String],
) -> Diagnostic {
    let mut out = Diagnostic::error(
        "E-MARK-FIELD",
        format!(
            "`{ty}` is marked `@[{}]`, and this fact about its fields can't be decided when a \
             value is read",
            mark.name
        ),
    );
    if let Some(span) = d.primary_span() {
        out = out.with_label(span, "no way to decide this");
    }
    for name in later {
        out = out.with_note(format!(
            "`{name}` is an instance in this module, but it's checked after the mark on `{ty}`, \
             since it converts a `{ty}` or uses what does. If it decides this fact, the two wait \
             for each other: move what it converts out of `{name}`"
        ));
    }
    out.with_note(
        "a proof field isn't written: reading a value checks the fact again, so it needs a \
         `Decidable` instance; state it with a function that returns a `Bool`, or give the type \
         its conversion by hand",
    )
}

/// The error for the field `field` (as a message names it) of `marked`: its
/// type, written at `span`, needs an instance of `missing` for `wanted`,
/// which has none.
pub(crate) fn mark_field_error(
    marked: &crate::marks::Marked,
    field: &str,
    wanted: &str,
    missing: &str,
    span: Span,
    problem: FieldProblem,
) -> Diagnostic {
    let (mark, ty) = (marked.mark, &marked.name().text);
    let interface = mark.interface_shown();
    let is_key = matches!(
        problem,
        FieldProblem::Key { .. } | FieldProblem::LibraryKey | FieldProblem::ParameterKey
    );
    let holds = if is_key {
        "has keys of type".to_string()
    } else if wanted.starts_with(['A', 'E', 'I', 'O', 'U']) {
        "holds an".to_string()
    } else {
        "holds a".to_string()
    };
    let out = Diagnostic::error(
        "E-MARK-FIELD",
        format!(
            "`{ty}` is marked `@[{}]`, and {} `{wanted}`, which {} `{missing}`",
            mark.name,
            // A `new` type's field has no name.
            if marked.new_type().is_some() {
                holds
            } else {
                format!("its field {field} {holds}")
            },
            if problem == FieldProblem::Waits {
                "needs this one's"
            } else {
                "has no"
            }
        ),
    )
    .with_label(
        span,
        if problem == FieldProblem::Waits {
            format!("`{wanted}` can't convert before `{ty}` does")
        } else if is_key {
            format!("`{wanted}` can't be a key")
        } else {
            format!("`{wanted}` doesn't convert")
        },
    );
    match problem {
        FieldProblem::Number(number) => {
            let list: Vec<String> = (mark.codecs.iter())
                .filter(|(_, ty, _)| *ty == number)
                .map(|(attribute, ..)| format!("`@[{attribute}]`"))
                .collect();
            out.with_note(format!(
                "`{number}` can be any size, and most JSON readers keep a number as a float, \
                 which is exact only up to 2^53: use `Safe{number}`, which stays inside that, or \
                 say how the {}",
                if marked.new_type().is_some() {
                    format!(
                        "number is written, with {} before the type, beside the mark: `@[{}, {}] \
                         type {ty}`",
                        list.join(" or "),
                        mark.name,
                        (mark.codecs.iter())
                            .find(|(_, ty, _)| *ty == number)
                            .map_or("", |(attribute, ..)| attribute),
                    )
                } else {
                    format!(
                        "field's numbers are written, with {} before its name",
                        list.join(" or ")
                    )
                }
            ))
        }
        FieldProblem::Key { write } => {
            let how = "a map is written as an object, whose keys are text, so the type of its \
                       keys says how a key is written and read back";
            out.with_note(match write {
                Some(write) => format!("{how}:\n{write}"),
                None => how.to_string(),
            })
        }
        FieldProblem::LibraryKey => out.with_note(format!(
            "a map is written as an object, whose keys are text. `{wanted}` is the library's and \
             has no `{missing}`, and a program can't give it one: make the key a type of your own \
             and give that type its instance of `{missing}`, or hold a list of records, each with \
             a key and its value"
        )),
        FieldProblem::ParameterKey => out.with_note(format!(
            "`{wanted}` is a parameter of `{ty}`, and the mark asks only for each parameter's \
             `{interface}`: give `{ty}` its instance of `{interface}` by hand, which can ask for \
             the key's `{missing}` too"
        )),
        FieldProblem::Asked => out.with_note(format!(
            "the instance of `{interface}` for the field's type asks for it: give `{wanted}` an \
             instance of `{missing}`, or the field another type"
        )),
        FieldProblem::Function => out.with_note(
            "a function can't be written out: keep it out of the type, or give the type its \
             conversion by hand",
        ),
        FieldProblem::Library => out.with_note(format!(
            "`{wanted}` is the library's and has no `{interface}`, and a program can't give it \
             one: hold it in a type of your own (`type Reading = new {wanted}`) and give that \
             type its instance of `{interface}` by hand"
        )),
        FieldProblem::Unmarked => out.with_note(format!(
            "only marked types convert: mark `{wanted}` with `@[{}]` where it is declared, or \
             give it an instance of `{interface}` by hand",
            mark.name
        )),
        FieldProblem::UnmarkedWords(first) => out.with_note(format!(
            "only marked types convert: {}",
            mark_gives_words(mark, wanted, &first)
        )),
        FieldProblem::Waits => out.with_note(format!(
            "`{wanted}`'s instance of `{interface}` is checked after `{ty}`'s, which it uses. Mark \
             `{wanted}` with `@[{}]` too, and the two are made together, or give `{ty}` its \
             instance by hand",
            mark.name
        )),
        FieldProblem::Other => out.with_note(format!(
            "only marked types convert: give `{wanted}` an instance of `{interface}`, or the \
             field another type"
        )),
    }
}

/// What marking `ty` does, a type whose constructors, `first` and any others,
/// have no fields.
pub(crate) fn mark_gives_words(mark: &crate::marks::Mark, ty: &str, first: &str) -> String {
    format!(
        "mark `{ty}` with `@[{}]` where it is declared, and each value is the name of its \
         constructor, `\"{first}\"`, or the word that `@[{} \"…\"]` before the constructor gives",
        mark.name, mark.rename
    )
}

/// The error for the attribute `chosen` on the field `field`, whose type
/// `ty`, written at `span`, has no number for it to write. `note` says what to
/// do instead, if it is known.
pub(crate) fn mark_no_number(
    mark: &crate::marks::Mark,
    chosen: &stitchwort_syntax::ast::Name,
    field: &str,
    ty: &str,
    span: Span,
    note: Option<String>,
) -> Diagnostic {
    let types: Vec<String> = (mark.numbers().iter())
        .map(|number| format!("`{number}`"))
        .collect();
    let types = types.join(" or ");
    Diagnostic::error(
        "E-MARK-FIELD",
        format!(
            "`{}` can't be used on {field}: its type is `{ty}`, which has no {types} to write",
            chosen.text
        ),
    )
    .with_label(chosen.span, "says how a number is written")
    .with_label(span, "no number it applies to")
    .with_note(note.unwrap_or_else(|| {
        format!(
            "`{}` applies to a field whose type is {types}, or holds one as a value (`List Nat`, \
             `Option Int`); the keys of a map are always written as text",
            chosen.text
        )
    }))
}

/// Checks the attributes written at `place`: each known, allowed there, with
/// its argument, and none twice.
fn check<'a>(attrs: &'a [Attribute], place: Place) -> Result<Checked<'a>> {
    let mut out = Checked { attrs: Vec::new() };
    for a in attrs {
        let spec = spec(a)?;
        let allowed = match place {
            Place::Target(t) => spec.targets.contains(&t),
            Place::Record => spec.targets.contains(&Target::Record),
            Place::NewType => {
                spec.targets.contains(&Target::Record) || spec.targets.contains(&Target::NewType)
            }
            Place::Other(_) => false,
        };
        if !allowed {
            let applies: Vec<&str> = spec.targets.iter().map(|t| t.describe()).collect();
            let (what, why) = match place {
                Place::Target(Target::DataType) if spec.name == "js.unboxed" => (
                    "a data type with constructors",
                    Some("only a record with one field can cross as that field's value"),
                ),
                Place::Target(t) => (t.describe(), None),
                Place::Record if spec.name == "js.tag" => (
                    "a record",
                    Some("a record crosses as an object without a tag"),
                ),
                Place::Record if spec.name == "js.enum" => (
                    "a record",
                    Some("a record has fields, and a string union has none"),
                ),
                Place::Record => ("a record type", None),
                Place::NewType => ("a `new` type", None),
                Place::Other(what) => (what, None),
            };
            let mut d = Diagnostic::error(
                "E-ATTRIBUTE",
                format!("`{}` can't be used on {what}", spec.name),
            )
            .with_label(a.span, format!("on {what}"));
            if let Some(why) = why {
                d = d.with_note(why);
            }
            return Err(d.with_note(format!(
                "`{}` applies to {}: {}",
                spec.name,
                applies.join(" or "),
                spec.doc
            )));
        }
        let twice = || {
            let (_, first, _) = out.attrs.iter().find(|(s, ..)| s.name == spec.name)?;
            Some(
                Diagnostic::error(
                    "E-ATTRIBUTE",
                    format!("`{}` is written twice here", spec.name),
                )
                .with_label(a.span, "again here")
                .with_label(first.span, "first here"),
            )
        };
        if crate::marks::Mark::takes_value(spec.name) {
            if a.value.is_none() {
                return Err(Diagnostic::error(
                    "E-ATTRIBUTE",
                    format!("`{}` needs the name of a value", spec.name),
                )
                .with_label(
                    a.span,
                    match a.arg {
                        Some(_) => "a string, not a name",
                        None => "no name",
                    },
                )
                .with_note(format!(
                    "write `@[{} {}]`, without quotes: {}",
                    spec.name, spec.argument, spec.doc
                )));
            }
            if let Some(error) = twice() {
                return Err(error);
            }
            out.attrs.push((spec, a, ""));
            continue;
        }
        if spec.argument.is_empty() {
            if a.arg.is_some() || a.value.is_some() {
                return Err(Diagnostic::error(
                    "E-ATTRIBUTE",
                    format!("`{}` takes no argument", spec.name),
                )
                .with_label(a.span, "has an argument")
                .with_note(format!("write `@[{}]`: {}", spec.name, spec.doc)));
            }
            if let Some(error) = twice() {
                return Err(error);
            }
            out.attrs.push((spec, a, ""));
            continue;
        }
        let Some((arg, _)) = &a.arg else {
            return Err(Diagnostic::error(
                "E-ATTRIBUTE",
                format!("`{}` needs a string", spec.name),
            )
            .with_label(
                a.span,
                match a.value {
                    Some(_) => "a name, not a string",
                    None => "no argument",
                },
            )
            .with_note(format!(
                "write `@[{} \"{}\"]`: {}",
                spec.name, spec.argument, spec.doc
            )));
        };
        if spec.name == crate::lint::ALLOW {
            if crate::lint::by_name(arg).is_none() {
                let mut d =
                    Diagnostic::error("E-ATTRIBUTE", format!("there's no lint called `{arg}`"))
                        .with_label(a.span, "not a lint");
                if let Some(near) = crate::lint::nearest(arg) {
                    d = d.with_note(format!("did you mean `{near}`?"));
                }
                return Err(d.with_note(format!("the lints are {}", crate::lint::names())));
            }
        } else if let Some(error) = twice() {
            return Err(error);
        }
        out.attrs.push((spec, a, arg));
    }
    Ok(out)
}

/// `E-ATTRIBUTE` for an empty string.
fn non_empty(a: &Attribute, arg: &str, what: &str) -> Result<()> {
    if arg.is_empty() {
        return Err(
            Diagnostic::error("E-ATTRIBUTE", format!("{what} can't be the empty string"))
                .with_label(a.span, "empty"),
        );
    }
    Ok(())
}

/// Where each field of each constructor is written: its binder's name, and
/// the binder's attributes.
type FieldSites<'a> = Vec<Vec<(Span, &'a [Attribute])>>;

impl Elaborator {
    /// A definition (or theorem, instance, synonym, export) with attributes:
    /// `noReceiver` applies to a plain definition, `tailrec` to a plain or
    /// exported one, `reading` to a theorem, and `allow` to any of these or
    /// an instance (`js.name` on an export is stage 3 of
    /// docs/proposals/attributes.md); any other is refused, or unknown.
    pub(crate) fn definition_attributes(&self, signature: &Decl) -> Result<DefinitionAttributes> {
        let Decl::Signature {
            attrs,
            theorem,
            export,
            synonym,
            instance,
            ..
        } = signature
        else {
            return Ok(DefinitionAttributes::default());
        };
        if attrs.is_empty() {
            return Ok(DefinitionAttributes::default());
        }
        self.declare_marks();
        let place = if *synonym {
            Place::Other("a type synonym")
        } else if *instance {
            Place::Target(Target::Instance)
        } else if *export {
            Place::Target(Target::Export)
        } else if *theorem {
            Place::Target(Target::Theorem)
        } else {
            Place::Target(Target::Definition)
        };
        let checked = check(attrs, place)?;
        if let Some((a, _)) = checked.get(BY_WORD) {
            self.library_only(a)?;
        }
        if let Some((a, _)) = checked.get(GIVEN) {
            self.library_only(a)?;
        }
        if let Some((a, _)) = checked.get(AUTO_HELP) {
            self.library_only(a)?;
        }
        if let Some((a, _)) = checked.get(SHARED_APART) {
            self.library_only(a)?;
        }
        if let Some((a, _)) = checked.get(LOOP_MOVED) {
            self.library_only(a)?;
        }
        if let Some((a, _)) = checked.get(THUNK_ETA) {
            self.library_only(a)?;
        }
        if let Some((a, _)) = checked.get(MOVED_PURE) {
            self.library_only(a)?;
        }
        Ok(DefinitionAttributes {
            no_receiver: checked.get(NO_RECEIVER).is_some(),
            tailrec: checked.get(TAILREC).map(|(a, _)| a.span),
            reading: checked.get(READING).map(|(a, _)| a.span),
            time: checked.get(TIME).map(|(a, arg)| (arg.to_string(), a.span)),
            native_time: (checked.get(NATIVE_TIME)).map(|(a, arg)| (arg.to_string(), a.span)),
            walk: [
                crate::walk::WALK,
                crate::walk::WALK_BIND,
                crate::walk::WALK_DONE,
                crate::walk::WALK_WEAKEN,
            ]
            .into_iter()
            .find_map(|tag| checked.get(tag).map(|(a, _)| (tag, a.span))),
            shared: [SHARED_READ, SHARED_WRITE, SHARED_WHOLE, SHARED_APART]
                .into_iter()
                .find_map(|tag| checked.get(tag).map(|(_, arg)| (tag, arg.to_string()))),
            auto_help: checked.get(AUTO_HELP).map(|(_, arg)| arg.to_string()),
        })
    }

    /// `E-ATTRIBUTE` for an attribute that only the library may use, written
    /// outside it.
    fn library_only(&self, a: &Attribute) -> Result<()> {
        if self.unit.loading_prelude {
            return Ok(());
        }
        Err(Diagnostic::error(
            "E-ATTRIBUTE",
            format!("only the standard library can use `{}`", a.name.text),
        )
        .with_label(a.span, "here"))
    }

    /// A local definition's attributes: only `tailrec` applies. Where
    /// `@[tailrec]` was written, if it was.
    pub(crate) fn local_attributes(&self, signature: &Decl) -> Result<Option<Span>> {
        let Decl::Signature { attrs, theorem, .. } = signature else {
            return Ok(None);
        };
        if attrs.is_empty() {
            return Ok(None);
        }
        self.declare_marks();
        let place = if *theorem {
            Place::Other("a local theorem")
        } else {
            Place::Target(Target::Local)
        };
        Ok(check(attrs, place)?.get(TAILREC).map(|(a, _)| a.span))
    }

    /// After data type `d` is admitted: checks the attributes on it, its
    /// constructors and its fields, and with any, resolves and checks the
    /// type's representation (§4.6) and keeps it. A type with none is
    /// resolved by the JS backend when an export reaches it (D612).
    pub(crate) fn data_attributes(&mut self, decl: &Decl, d: DataId) -> Result<()> {
        let is_mark = |a: &Attribute| crate::marks::Mark::of(&a.name.text).is_some();
        let Decl::Data {
            attrs,
            ctors,
            record,
            interface,
            new_type,
            ..
        } = decl
        else {
            return Ok(());
        };
        if *interface && let Some(a) = attrs.iter().find(|a| a.name.text == crate::marks::MARK) {
            check(attrs, Place::Target(Target::Interface))?;
            if !self.unit.loading_prelude {
                return Err(Diagnostic::error(
                    "E-ATTRIBUTE",
                    "only the standard library can declare a mark so far",
                )
                .with_label(a.span, "here"));
            }
            return Ok(());
        }
        // Read from the library's source when an audit asks; like a mark, it
        // says nothing about JavaScript.
        let is_word = |a: &Attribute| [BY_WORD, GIVEN].contains(&a.name.text.as_str());
        if let Some(a) = attrs.iter().find(|a| is_word(a)) {
            let place = if *interface {
                Place::Target(Target::Interface)
            } else if *record {
                Place::Record
            } else {
                Place::Target(Target::DataType)
            };
            check(attrs, place)?;
            self.library_only(a)?;
            let mut rest = decl.clone();
            if let Decl::Data { attrs, .. } = &mut rest {
                attrs.retain(|a| !is_word(a));
            }
            // Depth: once more, since `rest` has no such attribute.
            return self.data_attributes(&rest, d);
        }
        let marked = attrs.iter().any(is_mark)
            || ctors.iter().any(|c| {
                c.attrs.iter().any(is_mark) || c.fields.iter().any(|b| b.attrs.iter().any(is_mark))
            });
        if !marked {
            return self.js_attributes(decl, d);
        }
        // A mark's attributes are read where its instance is generated
        // (`marks.rs`); here only that each is where it may
        // be. They say nothing about JavaScript, so the type's form there
        // is decided without them.
        let mut rest = decl.clone();
        let Decl::Data { attrs, ctors, .. } = &mut rest else {
            unreachable!()
        };
        let split = |attrs: &mut Vec<Attribute>, place: Place| -> Result<()> {
            let marks: Vec<Attribute> = attrs.iter().filter(|a| is_mark(a)).cloned().collect();
            check(&marks, place)?;
            attrs.retain(|a| !is_mark(a));
            Ok(())
        };
        let on_type = if new_type.is_some() {
            Place::NewType
        } else if *record {
            Place::Record
        } else {
            Place::Target(Target::DataType)
        };
        split(attrs, on_type)?;
        for ctor in ctors {
            split(&mut ctor.attrs, Place::Target(Target::Ctor))?;
            for field in &mut ctor.fields {
                split(&mut field.attrs, Place::Target(Target::Field))?;
            }
        }
        self.js_attributes(&rest, d)
    }

    /// [`Self::data_attributes`], for a declaration without a mark's
    /// attributes.
    fn js_attributes(&mut self, decl: &Decl, d: DataId) -> Result<()> {
        let Decl::Data {
            attrs,
            ctors,
            record,
            interface,
            name,
            ..
        } = decl
        else {
            return Ok(());
        };
        let any = !attrs.is_empty()
            || ctors
                .iter()
                .any(|c| !c.attrs.is_empty() || c.fields.iter().any(|b| !b.attrs.is_empty()));
        if !any {
            return self.new_type_unboxed(d);
        }
        let first = attrs
            .iter()
            .chain(ctors.iter().flat_map(|c| &c.attrs))
            .chain(ctors.iter().flat_map(|c| &c.fields).flat_map(|b| &b.attrs))
            .next()
            .expect("some attribute");
        // Each attribute is known, whatever else is wrong.
        for a in attrs
            .iter()
            .chain(ctors.iter().flat_map(|c| &c.attrs))
            .chain(ctors.iter().flat_map(|c| &c.fields).flat_map(|b| &b.attrs))
        {
            spec(a)?;
        }
        if *interface {
            return Err(Diagnostic::error(
                "E-ATTRIBUTE",
                format!("`{}` can't be used on an interface", first.name.text),
            )
            .with_label(first.span, "on an interface")
            .with_note("an interface's dictionaries never cross the JS boundary"));
        }
        let g = &self.ev();
        let data = g.data(d);
        if let Some(builtin) = g.env.registry().boundary_form(d) {
            return Err(Diagnostic::error(
                "E-ATTRIBUTE",
                format!(
                    "`{}` can't be used on `{}` or inside it",
                    first.name.text,
                    data.name()
                ),
            )
            .with_label(first.span, "here")
            .with_note(format!(
                "`{}` has a JavaScript form of its own (DESIGN.md §12), which attributes can't \
                 change",
                builtin.name()
            )));
        }
        let mut requested = Requested::default();
        let type_attrs = check(
            attrs,
            if *record {
                Place::Record
            } else {
                Place::Target(Target::DataType)
            },
        )?;
        if let Some((a, key)) = type_attrs.get("js.tag") {
            non_empty(a, key, "a tag key")?;
            if key == PROTO {
                return Err(Diagnostic::error(
                    "E-ATTRIBUTE",
                    "the tag key can't be \"__proto__\"",
                )
                .with_label(a.span, "here")
                .with_note("assigning `__proto__` sets an object's prototype instead of making a property"));
            }
            requested.tag_key = Some(key.to_string());
        }
        if let Some((a, _)) = type_attrs.get("js.enum") {
            if let Some((tag, _)) = type_attrs.get("js.tag") {
                return Err(Diagnostic::error(
                    "E-ATTRIBUTE",
                    "`js.tag` means nothing with `js.enum`",
                )
                .with_label(tag.span, "a string union has no tag key")
                .with_label(a.span, "crosses as a string")
                .with_note(
                    "remove `js.tag`: with `js.enum` a value is its string, not an object",
                ));
            }
            if ctors.is_empty() {
                return Err(Diagnostic::error(
                    "E-ATTRIBUTE",
                    format!(
                        "`js.enum` can't be used on `{}`: it has no constructors",
                        name.text
                    ),
                )
                .with_label(a.span, "no strings to list")
                .with_note("a type without constructors has no values to cross"));
            }
            for (c, ctor) in ctors.iter().enumerate() {
                let core = &data.ctors()[c];
                for (i, binder) in ctor.fields.iter().enumerate() {
                    let n = &binder.name;
                    if !core.field_erased.get(i).copied().unwrap_or(false) {
                        return Err(Diagnostic::error(
                            "E-ATTRIBUTE",
                            format!(
                                "`js.enum` can't be used on `{}`: constructor `{}` has the \
                                     field `{}`",
                                name.text, ctor.name.text, n.text
                            ),
                        )
                        .with_label(n.span, "a field, so it has a property in JavaScript")
                        .with_label(a.span, "every constructor must be without fields")
                        .with_note(
                            "a string union can't hold a field's value: remove `js.enum` to \
                                 cross as tagged objects, or the field. A proof or a type \
                                 field, which has no property, is allowed",
                        ));
                    }
                }
            }
            requested.string_enum = true;
        }
        if let Some((a, _)) = type_attrs.get("js.unboxed") {
            unboxed_record(data, name, ctors, a, g.env.registry().data(Builtin::Option))?;
            requested.unboxed = true;
        }
        // Where each core field is written: the binders' names in order.
        let mut sites: FieldSites = Vec::new();
        let option = g.env.registry().data(Builtin::Option);
        for (c, ctor) in ctors.iter().enumerate() {
            let core = &data.ctors()[c];
            let ctor_attrs = check(&ctor.attrs, Place::Target(Target::Ctor))?;
            let mut tag = None;
            if let Some((a, value)) = ctor_attrs.get("js.name") {
                non_empty(
                    a,
                    value,
                    if requested.string_enum {
                        "a constructor's string"
                    } else {
                        "a constructor's tag"
                    },
                )?;
                tag = Some(value.to_string());
            }
            let mut keys = Vec::new();
            let mut optionals = Vec::new();
            let mut ctor_sites = Vec::new();
            for (b, binder) in ctor.fields.iter().enumerate() {
                // Empty when no field has a default.
                let default = ctor.defaults.get(b).and_then(Option::as_ref);
                // A group `(@[…] x y: T)` is lowered to a field per name,
                // each with a copy of the attributes (D3679): the next field
                // carrying this one's very attributes was written with it.
                let next = ctor.fields.get(b + 1);
                if let (Some(a), Some(next)) = (binder.attrs.first(), next)
                    && next.attrs.first().is_some_and(|n| n.span == a.span)
                {
                    return Err(Diagnostic::error(
                        "E-ATTRIBUTE",
                        "attributes on a field apply to one field, and these are on several",
                    )
                    .with_label(a.span, "on all of these fields")
                    .with_note(format!(
                        "write each field in brackets of its own: `({} …) ({}: …)`",
                        binder.name.text, next.name.text
                    )));
                }
                let n = &binder.name;
                let i = ctor_sites.len();
                ctor_sites.push((n.span, binder.attrs.as_slice()));
                if binder.attrs.is_empty() {
                    keys.push(None);
                    optionals.push(false);
                    continue;
                }
                let field_attrs = check(&binder.attrs, Place::Target(Target::Field))?;
                // Only a field with a property can have attributes: the
                // kernel's erasure decides, not implicitness (§4.2).
                if core.field_erased.get(i).copied().unwrap_or(false) {
                    let what = if core.field_sorts.get(i) == Some(&stitchwort_core::Sort::Prop) {
                        "a proof"
                    } else {
                        "a type"
                    };
                    let a = &binder.attrs[0];
                    return Err(Diagnostic::error(
                        "E-ATTRIBUTE",
                        format!(
                            "`{}` can't be used on `{}`: it's {what}, so it has no \
                                 property in JavaScript",
                            a.name.text, n.text
                        ),
                    )
                    .with_label(a.span, format!("`{}` is {what}", n.text)));
                }
                let mut key = None;
                if let Some((a, value)) = field_attrs.get("js.name") {
                    non_empty(a, value, "a field's key")?;
                    key = Some(value.to_string());
                }
                keys.push(key);
                let optional = field_attrs.get("js.optional");
                if let Some((a, _)) = optional {
                    let is_option = matches!(
                        core.fields[i].1.strip_loc(),
                        Term::Data(od, _) if Some(*od) == option
                    );
                    if *record {
                        return Err(Diagnostic::error(
                            "E-ATTRIBUTE",
                            format!(
                                "`js.optional` can't be used on the record field `{}`",
                                n.text
                            ),
                        )
                        .with_label(a.span, "on a record field")
                        .with_note(
                            "a record's `Option` field already crosses as an optional \
                                 property, `f?: T`",
                        ));
                    }
                    if !is_option {
                        return Err(Diagnostic::error(
                            "E-ATTRIBUTE",
                            format!(
                                "`js.optional` can't be used on `{}`: its type isn't `Option _`",
                                n.text
                            ),
                        )
                        .with_label(a.span, "this field isn't an `Option`")
                        .with_note(
                            "`js.optional` applies to a constructor field written with the \
                                 type `Option T` itself: it makes the property optional, `f?: T`",
                        ));
                    }
                    // A missing property already asks for the default
                    // (docs/proposals/named-arguments.md §5.3, D1114).
                    if default.is_some() {
                        return Err(Diagnostic::error(
                            "E-ATTRIBUTE",
                            format!(
                                "`js.optional` can't be used on `{}`: it has a default value",
                                n.text
                            ),
                        )
                        .with_label(a.span, "on a field with a default")
                        .with_note(
                            "a field with a default is already optional in JavaScript: a \
                                 missing property is the default, and `undefined` is `None`",
                        ));
                    }
                }
                optionals.push(optional.is_some());
            }
            if ctor_sites.len() != core.fields.len() {
                // Not written as declared (a type the compiler made): the
                // spans would be wrong, and nothing here is written anyway.
                return Ok(());
            }
            sites.push(ctor_sites);
            requested.ctors.push((tag, keys));
            requested.optional.push(optionals);
        }
        if requested.unboxed
            && let Some(renamed) = ctors
                .iter()
                .flat_map(|c| &c.fields)
                .flat_map(|b| &b.attrs)
                .find(|a| a.name.text == "js.name")
        {
            let (unboxed, _) = type_attrs.get("js.unboxed").expect("checked above");
            return Err(Diagnostic::error(
                "E-ATTRIBUTE",
                "`js.name` means nothing with `js.unboxed`",
            )
            .with_label(renamed.span, "an unboxed record's field has no key")
            .with_label(unboxed.span, "crosses as the field's value")
            .with_note(
                "remove `js.name`: with `js.unboxed` a value is its field's, not an object",
            ));
        }
        let repr = js_repr::resolve(data, &requested).map_err(|clashes| {
            let repr = js_repr::names(data, &requested);
            clash_diagnostic(data, &repr, &clashes[0], ctors, &sites, name.span)
        })?;
        self.tables
            .js_repr
            .insert(&self.session.owners, d, Rc::new(repr));
        Ok(())
    }
}

impl Elaborator {
    /// A `new` type crosses the JS boundary as its field, as `js.unboxed`
    /// asks of a record (docs/proposals/microtypes-2.md): where that would
    /// be allowed, which is without type parameters and with a field that
    /// isn't an `Option` (`unboxed_record`). Otherwise it crosses as an
    /// object, as a record without the attribute does.
    fn new_type_unboxed(&mut self, d: DataId) -> Result<()> {
        let g = &self.ev();
        let data = g.data(d);
        if !data.new_type() || !data.params().is_empty() || data.unboxed_field() != Some(0) {
            return Ok(());
        }
        let option = g.env.registry().data(Builtin::Option);
        if matches!(data.ctors()[0].fields[0].1.strip_loc(), Term::Data(od, _) if Some(*od) == option)
        {
            return Ok(());
        }
        let requested = js_repr::Requested {
            unboxed: true,
            ..Default::default()
        };
        let repr = js_repr::names(data, &requested);
        self.tables
            .js_repr
            .insert(&self.session.owners, d, Rc::new(repr));
        Ok(())
    }
}

/// The checks of `js.unboxed` (attribute `a`) on record `data`, declared as
/// `name` with `ctors` (D1065): no parameters, exactly one field with a
/// property in JS, and that field not an `Option`. Whether the field's type
/// crosses at all is the JS backend's to say, when an export reaches it.
fn unboxed_record(
    data: &stitchwort_core::globals::Data,
    name: &ast::Name,
    ctors: &[ast::CtorDecl],
    a: &Attribute,
    option: Option<DataId>,
) -> Result<()> {
    let refuse = |why: String| {
        Diagnostic::error(
            "E-ATTRIBUTE",
            format!("`js.unboxed` can't be used on `{}`: {why}", name.text),
        )
    };
    if let Some((x, _)) = data.params().first() {
        return Err(refuse("it has type parameters".into())
            .with_label(a.span, "here")
            .with_note(format!(
                "a microtype has no parameters (yet): declare a record for each type `{x}` \
                 stands for"
            )));
    }
    let ctor = &data.ctors()[0];
    let written: Vec<Span> = ctors
        .iter()
        .flat_map(|c| &c.fields)
        .map(|b| b.name.span)
        .collect();
    let site = |i: usize| written.get(i).copied().unwrap_or(name.span);
    let runtime: Vec<usize> = (0..ctor.fields.len())
        .filter(|&i| !ctor.field_erased[i])
        .collect();
    match runtime.as_slice() {
        [] => Err(
            refuse("it has no field with a property in JavaScript".into())
                .with_label(a.span, "crosses as its one field's value")
                .with_note(
                    "a proof or a type field has no property, and `js.unboxed` needs exactly one \
                 field that has one",
                ),
        ),
        [i] => {
            let is_option = matches!(
                ctor.fields[*i].1.strip_loc(),
                Term::Data(od, _) if Some(*od) == option
            );
            if is_option {
                return Err(
                    refuse(format!("its field `{}` is an `Option`", ctor.fields[*i].0))
                        .with_label(site(*i), "an `Option`, which crosses as `T | undefined`")
                        .with_label(a.span, "here")
                        .with_note(
                            "unboxed, an `Option` of this record would have two values that are \
                     `undefined` (`None` and `Some None`): leave out `js.unboxed`, so it \
                     crosses as an object",
                        ),
                );
            }
            Ok(())
        }
        [_, second, ..] => Err(refuse(format!(
            "it has {} fields with a property in JavaScript",
            runtime.len()
        ))
        .with_label(site(*second), "a second field")
        .with_label(a.span, "crosses as its one field's value")
        .with_note(
            "`js.unboxed` needs exactly one field with a property; proof and type fields \
             don't count",
        )),
    }
}

/// `E-JS-NAME-CLASH` for `clash`, at the attribute or name that made it.
fn clash_diagnostic(
    data: &stitchwort_core::globals::Data,
    repr: &JsRepr,
    clash: &Clash,
    ctors: &[ast::CtorDecl],
    sites: &FieldSites,
    type_span: Span,
) -> Diagnostic {
    let site = |(c, field): (usize, Option<usize>)| -> Span {
        match field {
            Some(i) => sites
                .get(c)
                .and_then(|s| s.get(i))
                .map_or(type_span, |(span, attrs)| {
                    attrs
                        .iter()
                        .find(|a| a.name.text == "js.name")
                        .map_or(*span, |a| a.span)
                }),
            None => ctors.get(c).map_or(type_span, |ctor| {
                ctor.attrs
                    .iter()
                    .find(|a| a.name.text == "js.name")
                    .map_or(ctor.name.span, |a| a.span)
            }),
        }
    };
    let mut d = Diagnostic::error("E-JS-NAME-CLASH", clash.message(data, repr))
        .with_label(site(clash.at()), "here");
    if let Some(other) = clash.other() {
        d = d.with_label(site(other), "and here");
    }
    d.with_note(clash.note(repr))
}
