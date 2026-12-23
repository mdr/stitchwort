# How a library declares a mark of its own

**Status:** a design paper for Matt's decisions (SW-7742, Fable, 23 December
2026). Nothing is built. It follows
[deriving-from-shape.md](deriving-from-shape.md) (§5.1 and §10) and D4169,
D4170, D4171 and D4175: marks, not macros; only marked types convert;
libraries declare their own. Labels: **[read]** from this repository,
**[web]** from a page fetched today (linked), **[guess]** an estimate. No
build or test was run for this paper. Sizes are agent time.

## 1. The page that stands alone

**The problem.** `@[json]` works, but the compiler knows it by name: one
table in the parser's crate names `json`, `Std.Json.Codec` and its four
field attributes [read: `crates/syntax/src/marks.rs`, `MARKS`]. A database
library that wants `@[row]`, or `Std.Args` wanting `@[args]`, can't have
one without a compiler change.

**The change.** A mark is declared in the library, on its interface, and
its options are the fields of an ordinary record. The compiler writes the
instance after the type is checked (as it writes `Show` today), not while
parsing. The examples, way 2 of three (§2), with invented library names:

```
-- The library author writes this, once.
--| Values of this type are rows of a table.
@[mark "row"]
interface Sql.Row (a: Type) = { described: Described a }

--| What `@[row.…]` may say on a field.
type Sql.Row.OnField = {
  --| This column is the table's key.
  key: Bool := False,
  --| The column's SQL type, instead of the one its Stitchwort type gives.
  column: Option Text := None
}

def Sql.Row.read [auto row: Sql.Row a] (cells: List Sql.Cell): Result a Sql.Error := …
```

```
-- The library's user writes this.
import Sql (Row)

@[row]
type Parcel = {
  @[row.key, row.name "tracking_id"] tracking: Text,
  postcode: Text,
  @[row.as Sql.Row.bigint] grams: Nat
}
```

```
--| A command line's options are this record's fields.
@[mark "args"]
interface Args.Command (a: Type) = { described: Described a }

type Args.Command.OnType = { --| The program's name in the usage line.
  command: Text }
type Args.Command.OnField = {
  --| A one-letter form, `-w`.
  short: Option Text := None,
  --| Taken by position, not by `--name`.
  positional: Bool := False,
  --| What the help calls the value: `--width N`.
  metavar: Option Text := None
}
```

```
--| Formats Sprig files in place.
@[args, args.command "toyfmt"]
type Options = {
  --| The widest a line may be.
  @[args.short "w", args.metavar "N"] width: SafeNat := 80,
  --| Files or folders to format.
  @[args.positional] paths: List Path
}
```

`Args.parse` and `Sql.Row.read` are ordinary functions, as `Json.decode`
is: they walk `described.shape`, where each field now carries its doc and
its options, and call `fromData`. No library code runs in the compiler.

**What it should do.** A new format needs no compiler work: about 15 lines
of declarations and its walking functions [guess]. For the user, `@[row]`
and `@[args]` look and fail exactly as `@[json]` does. JSON itself is
declared this way in std, so there is no built-in mark. Four limits of
tonight's `@[json]` go with the move (§3): proof fields recognised by
spelling, no two marked types that hold each other, recursion only through
`List` and `Option`, and `stitchwort fmt` refusing a file with a misused
mark.

**What the user sees.**

| | |
|---|---|
| Source | `@[row]` on the type, `@[row.x …]` on fields, constructors or the type. `row` is in scope where `Sql.Row` is imported (Q4) |
| A field of an unmarked type | as today, `E-MARK-FIELD` at the field: "`Parcel` is marked `@[row]`, but `owner: Owner` has no `Sql.Row` instance; mark `Owner` with `@[row]`, or …" |
| A misspelt option, `@[row.kye]` | `E-ATTRIBUTE-UNKNOWN`: "no attribute `row.kye`; did you mean `row.key`?", noting "on a field `row` takes `key`, `column`, `name` and `as`" |
| A misspelt or unimported mark, `@[rwo]` | `E-ATTRIBUTE-UNKNOWN` with the nearest; for one not imported, "`row` is `Sql.Row`'s mark: `import Sql (Row)`", as for `List.map` today [read: docs/syntax.md] |
| A wrong argument, `@[row.key "yes"]` | the type error of `{ key = "yes" }`, at the argument |
| An option on a type without the mark | an error, as today for `json.name` |
| Hover on `@[row]` | the interface's doc and "writes `instance Sql.Row Parcel`"; on `row.key`, the record field's doc and type; go to definition lands on each. New work: the language server knows nothing of attributes today [read: `crates/lsp/src/lib.rs`] |

## 2. Three ways to write the declaration

The user's side is the same in all three. They differ for the library
author and for the tools.

**Way 1: a declaration of its own** (§5.1 of the earlier paper sketched it).

```
--| Values of this type are rows of a table.
mark row derives Sql.Row = {
  --| This column is the table's key.
  key on field,
  column: Text on field
}
mark args derives Args.Command = {
  command: Text on type,
  short: Text on field, positional on field, metavar: Text on field
}
```

It reads plainly and says where each option goes. It is new syntax: a
keyword, both formatters, and a place in the self-hosted formatter's
slices (inside one, with proofs, or refused, which is Matt's scope call,
D3688), plus docs, outline and rename for a new kind of declaration.

**Way 2: an attribute on the interface, options as records** (§1). No new
syntax, so nothing for either formatter. Docs, hover, rename, defaults and
argument types are those of record fields, which exist; a misspelt option
is a misspelt field. The cost is a convention: the options are found by
name, `OnType`, `OnConstructor` and `OnField` in the interface's namespace,
each optional. An option's argument is whatever the field's type takes: a
`Bool` field is a bare flag, an `Option Text` one takes a string.

**Way 3: a value.** `def Sql.Row.mark: Described.Mark := { name = "row",
onField = [Described.flag "key", Described.text "column"] }`, and the same
list for `args`. Also no new syntax, but the compiler must run library
code to learn which attributes exist, each option's doc is a string no
tool reads, and a mistake in the list is found by the user of the library.

Way 2 is the recommendation: least to build, and what a tool shows for an
option is what it already shows for a field.

## 3. When marks are known: generation moves to the elaborator

Today the instance is written while the file is lowered, from syntax
alone, before any library is loaded [read: `parser/entry.rs`,
`marks::expand`]. A library's mark can't be known there, whatever its
declaration looks like. So generation becomes a derive pass, run after the
marked type's group is declared, generating source that is then checked:
the place `Show`, `DecEq`, `Ord` and `Finite` are derived now [read:
`crates/elab/src/derive_show.rs`]. Lean does the same: a deriving handler
runs when the type is already in the environment, builds an `instance`
command and elaborates it [web: [Deriving
Instances](https://lean-lang.org/doc/reference/latest/Type-Classes/Deriving-Instances/)].
Rust's derive macros are where `@[json]` is now, given tokens and no
types [web: [procedural
macros](https://doc.rust-lang.org/reference/procedural-macros.html)], and
have the same limits.

**Simpler there.**
- *Proof fields* by their sort: a field whose type is a proposition. Today
  it is any field whose type mentions an earlier field, so a data field
  that depends on one (`items: Vec count Nat`) is wrongly left out [read].
- *Types that hold each other*: the pass sees the whole group, as derived
  `DecEq` does, and gives each type's shape an `SRef` to the others.
- *Recursion through any container*: the pass can ask whether `Map Text`
  has an instance and write the helper, as `Show`'s nested helpers do.
- *Capture*: generated code names `Described` and the interface by
  identity, not by text a user's own `Std` could shadow.
- *The ordering rule* I added to `instance_edges` goes. A derive runs
  after its type, a type after the types it holds, and a field's failed
  instance is waited for by the existing `derive_waiting` [read].
- *The field check* asks "is there an instance of `Sql.Row` for `Owner`?"
  directly; today the type's name is cut out of another error's text.
- *`row.as`, and `json.text` today*, go by the field's type, not how it
  is spelt, so an alias of `Nat` works.

**What breaks.**
- *The formatter*: nothing; less than today. It formats source and treats
  attributes by shape. Mark errors stop being lowering errors, so `fmt` no
  longer refuses a file with a misused mark.
- *The language server*: generated declarations leave the lowered module,
  so they vanish from outline and symbols, as derived `Show` is absent
  today. Hover and go-to-definition on attributes are new work.
- *Hashes*: generated names and terms of marked types change again (only
  tonight's). Unmarked code is untouched [guess: no generated name is
  referred to by hand-written code]. The check cache must record that a
  marked type relies on the mark's declaration and option records.
- *Reliance and failure reports* map generated names to the type through
  `marks::shown_name`; they would use the derive passes' naming instead.

**How much of `marks.rs` survives.** It is 1,125 lines. The builders of
`shape`, `to`, `from` and the recursion helpers produce source syntax,
which is also what a derive pass produces, so they move nearly whole:
about 60% [guess]. What goes: the `MARKS` table, the guesses from syntax
(`holds`, the proof-field rule), the hook in `entry.rs`, the
`instance_edges` rule, `mark_field_error`'s reading of message text, and
the five closed entries in the attribute registry.

## 4. A mark is no more than this

"Derive this interface from the type's description, with these options."
Checking that against JSON, rows and arguments, the compiler needs to
know three things, the same for every mark:

1. **The interface**, with a field `described: Described a`. Each field's
   description is found through an instance of *the same* interface, which
   is what enforces D4170, per format.
2. **`m.name "…"`** on a field or constructor: the name the format writes.
   Every format has names (keys, columns, `--options`), and only the
   compiler can report two that collide at the right place.
3. **`m.as CODEC`** on a field: use this named value of the interface
   instead of the instance found. It covers `json.text` and `json.digits`
   (`@[json.as Json.text]`), a `bigint` column, and `Args.choice`, with no
   table of them anywhere. Haskell's `DerivingVia` does this job by
   coercing between types with the same representation [web: [deriving
   via](https://downloads.haskell.org/ghc/latest/docs/users_guide/exts/deriving_via.html)];
   naming a codec value needs no such rule.

Everything else is a **note**: the option records' fields, and each
field's `--|` doc, copied into the shape (`Field` gains `doc: Text` and
`notes: List Described.Note`, a name and a `Data`; types and constructors
likewise). The compiler checks a note's spelling and type and gives it no
meaning. `json.tag` becomes a note that `Json.ofData` reads; `args.short`
is one `Args.parse` reads. Notes are read untyped, by name
(`field.note "short"`): a library's misspelling there is caught by its own
tests, not its users.

So the smallest design has no option kinds, no targets syntax, and no
hook for library code. Two comparisons shaped it. Rust declares a derive's
helper attributes in a list, inert and in scope only inside an item with
that derive [web: procedural macros, above]; serde then puts every option
under one name and reports "unknown serde field attribute `x`" itself
[web: [attr.rs](https://raw.githubusercontent.com/serde-rs/serde/master/serde_derive/src/internals/attr.rs)].
Here the mark's name is the prefix and the compiler reports it, so every
library's errors read alike. GHC's `Generic` gives one representation per
type to every library, with `DeriveAnyClass` and default signatures to
derive a class from it [web:
[generics](https://downloads.haskell.org/ghc/latest/docs/users_guide/exts/generics.html)]:
that is this design with D4170 removed, and its field metadata has no
room for a library's options. Unison has no type classes ("Unison does not
support typeclasses" [web: [Unison for Scala
devs](https://www.unison-lang.org/compare-lang/unison-for-scala-devs/)]),
so nothing to derive; nothing taken.

**One thing a library can't yet say: its own refusals.** `Std.Args` wants
"a `Bool` option's default must be `False`"; a row wants "a union can't be
a row"; JSON wants "the tag's key is also a field's key" (compiler-made
today, `E-MARK-NAME-CLASH`). The addition, if wanted (stage 3): the
interface may have a second field, `checks: Described.Shape →
List Described.Complaint`, a pure function the compiler evaluates on the
generated shape, reporting each complaint at the field it names. That is
library code run at compile time: total, pure, with no access to syntax,
so not a macro, but it is a step past "the compiler knows three things".

## 5. Stages

| | What | Size |
|---|---|---|
| 1 | Generation as a derive pass; `@[mark "json"]` on `Json.Codec` in std, read by the elaborator; `json.name`, `json.as`, and `json.tag` as a note; proof fields by sort; the examples and guide moved to `json.as`. The tag-and-key clash stays a compiler rule until stage 3. This is the least that moves JSON onto it, and `MARKS` is deleted | 3 h [guess] |
| 2 | Notes and docs in `Shape`; option records for any mark; unknown-option and import messages; a test library's `@[row]` in `examples/` with no compiler change | 2 h [guess] |
| 3 | A library's own refusals (`checks`), if Q3 is yes; JSON's tag clash moves onto it | 2 h [guess] |
| 4 | Groups of marked types that hold each other; recursion through any container with an instance | 1.5 h [guess] |
| 5 | Hover, go to definition and `stitchwort doc` for marks and options | 1 h [guess] |
| 6 | `@[args]` in `Std.Args` (args.md's record form), the first real second format | its own ticket |

Stage 1 can be cut in two (the move, then the declaration) if a smaller
first merge is wanted; the first half alone fixes the four limits in §1.

## 6. Questions for Matt

- **Q1: how a library writes its mark.** Way 2 (an attribute on the
  interface, options as records named `OnField` and so on), way 1 (a
  `mark` declaration, new syntax in both formatters), or way 3 (a value).
  [rec: way 2]
- **Q2: `@[json.as Json.text]` in place of `@[json.text]` and
  `@[json.digits]`.** D4176 named the two short forms. One general form
  serves every library's named codecs and needs no list; the short forms
  would need a third kind of option that only JSON uses so far. The
  refusal of a plain `Nat` field would offer `SafeNat`,
  `@[json.as Json.text]` and `@[json.as Json.digits]`. [rec: yes]
- **Q3: may a library refuse a marked type in its own words** (§4, the
  `checks` field), or do its rules wait until the value is used, as an
  ordinary error from `Args.parse`? Without it, `@[row]` on a union
  compiles and fails when run. [rec: yes, as stage 3]
- **Q4: does a mark need an import?** Today `@[json]` works in any file.
  Declared in a library, `row` would be in scope where `Sql.Row` is
  imported, as a type's constructors come with the type, and `@[json]`
  would need `import Std (Json)`, which a file using it has anyway. The
  alternative is every loaded library's marks everywhere, where two
  libraries' `row` clash with no way to choose. [rec: needs the import]

## 7. Not verified

- Whether the check cache already records what a derive pass relied on;
  §3's hash and cache lines are from reading `marks.rs` and the derive
  passes, not from a run.
- Whether the elaborator can evaluate `checks` and read its result back
  with the machinery tests and `byComputing` use: assumed, not read.
- The 60% and every size: guesses, from having written the syntactic
  version in SW-7692.
- Unison: from a web search and the quoted line of its comparison page,
  not the page read in full; no page on
  deriving was found, which is not proof there is none.
