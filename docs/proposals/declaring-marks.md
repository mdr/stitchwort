# How a library declares a mark of its own

**Status:** a design paper for Matt's decisions (SW-7742, Fable, 23 December
2026). Nothing is built. It follows [deriving-from-shape.md](deriving-from-shape.md)
(§5.1, §10) and D4169, D4170, D4171, D4175. Labels: **[read]** from this
repository, **[web]** from a page fetched today, **[guess]** an estimate. No
build or test was run. Sizes are agent time.

## 1. The page that stands alone

**The problem.** `@[json]` works, but the compiler knows it by name: one
table names `json`, `Std.Json.Codec` and its four field attributes [read:
`crates/syntax/src/marks.rs`, `MARKS`]. A database library wanting `@[row]`,
or `Std.Args` wanting `@[args]`, can't have one without a compiler change.

**The change.** A library declares its mark on its interface, and the
mark's options as the fields of an ordinary record. The compiler writes
the instance after the type is checked, as it writes `Show`, not while
parsing. Both examples, way 2 of three (§2); the library names are invented:

```
-- The library author, once:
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

-- The library's user:
import Sql (Row)
@[row]
type Parcel = {
  @[row.key, row.name "tracking_id"] tracking: Text,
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
  positional: Bool := False
}

--| Formats Sprig files in place.
@[args, args.command "toyfmt"]
type Options = {
  --| The widest a line may be.
  @[args.short "w"] width: SafeNat := 80,
  --| Files or folders to format.
  @[args.positional] paths: List Path
}
```

`Sql.Row.read` and `Args.parse` are ordinary functions, as `Json.decode`
is: they walk `described.shape`, where each field carries its doc and its
options, then call `fromData`. No library code runs in the compiler.

**What it should do.** A new format needs no compiler work: about 15 lines
of declarations plus its walking functions [guess]. `@[row]` and `@[args]`
look and fail exactly as `@[json]` does, and JSON is declared the same way
in std, so no mark is built in. Four limits of tonight's `@[json]` go with
the move (§3): proof fields recognised by spelling, no two marked types
that hold each other, recursion only through `List` and `Option`, and
`stitchwort fmt` refusing a file with a misused mark.

**What the user sees.**

| | |
|---|---|
| A field of an unmarked type | as today, `E-MARK-FIELD` at the field: "`owner: Owner` has no `Sql.Row` instance; mark `Owner` with `@[row]` …" |
| A misspelt option, `@[row.kye]` | `E-ATTRIBUTE-UNKNOWN`: "did you mean `row.key`?", with a note: "on a field, `row` takes `key`, `column`, `name` and `as`" |
| A mark not imported, or misspelt | "`row` is `Sql.Row`'s mark: `import Sql (Row)`", as for `List.map` today [read: docs/syntax.md]; else the nearest name |
| A wrong argument, `@[row.key "yes"]` | the type error of `{ key = "yes" }`, at the argument |
| An option without its mark | an error, as today for `json.name` |
| Hover on `@[row]`, on `row.key` | the interface's doc and "writes `instance Sql.Row Parcel`"; the record field's doc and type. Go to definition lands on each. New work: the language server knows nothing of attributes [read: `crates/lsp/src/lib.rs`] |

## 2. Three ways to write the declaration

The user's side is the same in all three.

**Way 1: a declaration of its own**, as §5.1 of the earlier paper sketched:

```
mark row derives Sql.Row = { key on field, column: Text on field }
mark args derives Args.Command = { command: Text on type, short: Text on field, positional on field }
```

It reads plainly. It is new syntax: a keyword, both formatters, a place in
the self-hosted formatter's slices (inside one with proofs, or refused:
Matt's scope, D3688), and docs, outline and rename for a new kind of thing.

**Way 2: an attribute on the interface, options as records** (§1). No new
syntax, so nothing for either formatter. Docs, hover, rename, defaults and
argument types are a record field's, which exist; a misspelt option is a
misspelt field. A `Bool` field is a bare flag; an `Option Text` one takes a
string. The cost is a convention: the records are found by name (`OnType`,
`OnConstructor`, `OnField` in the interface's namespace, each optional).

**Way 3: a value.** `def Sql.Row.mark: Described.Mark := { name = "row",
onField = [Described.flag "key", Described.text "column"] }`, likewise
`args`. No new syntax, but the compiler must run library code to learn
which attributes exist, and an option's doc is a string no tool reads.

Way 2 is the recommendation: least to build, and a tool shows for an
option what it already shows for a field.

## 3. When marks are known: generation moves to the elaborator

Today the instance is written while the file is lowered, from syntax,
before any library loads [read: `parser/entry.rs`]; no library's mark can
be known there. So generation becomes a derive pass: after the marked
type's group is declared, it generates source, which is then checked, as
for `Show`, `DecEq` and `Ord` [read: `crates/elab/src/derive_show.rs`].
Lean's deriving handlers run at the same point, with the type in the
environment, and elaborate an `instance` command they build [web:
[Lean](https://lean-lang.org/doc/reference/latest/Type-Classes/Deriving-Instances/)].
Rust's derives are where `@[json]` is now: tokens, no types [web:
[Rust](https://doc.rust-lang.org/reference/procedural-macros.html)].

**Simpler there.**
- *Proof fields* by sort. Today any field whose type mentions an earlier
  one is taken for a proof, so `items: Vec count Nat` is left out [read].
- *Types that hold each other*: the pass sees the group, as derived
  `DecEq` does, and each shape refers to the others by `SRef`.
- *Recursion through any container* that has an instance, with a helper
  for each, as `Show` has.
- *Capture*: generated code names `Described` and the interface by
  identity, not by text.
- *The ordering rule* I added to `instance_edges` goes: a derive runs
  after its type, a type after the types it holds, and a field's failed
  instance is waited for by `derive_waiting` [read].
- *The field check* asks whether `Owner` has a `Sql.Row` instance; today
  the type's name is cut out of another error's text.
- *`m.as`* goes by the field's type, so an alias of `Nat` works.

**What breaks.**
- *The formatter*: nothing. Mark errors stop being lowering errors, so
  `fmt` no longer refuses a file with a misused mark.
- *The language server*: generated declarations leave the lowered module,
  so they are absent from outline and symbols, as derived `Show` is.
- *Hashes*: marked types' generated names and terms change (tonight's
  only); other code is untouched [guess]. The check cache must record that
  a marked type relies on the mark's declaration and its option records.
- *Failure and reliance reports* name the type through
  `marks::shown_name`; they would use the derive passes' naming.

**How much of `marks.rs` survives:** about 60% of its 1,125 lines [guess].
The builders of `shape`, `to`, `from` and the helpers produce source
syntax, which a derive pass also produces, so they move nearly whole.
What goes: `MARKS`, the guesses from syntax, the hook in `entry.rs`, the
`instance_edges` rule, `mark_field_error`'s reading of message text, and
the five closed entries in the attribute registry.

## 4. A mark is no more than this

"Derive this interface from the type's description, with these options."
For JSON, rows and arguments the compiler must know three things, the same
for every mark:

1. **The interface**, with a field `described: Described a`. Each field's
   description is found through *the same* interface: that is D4170.
2. **`m.name "…"`**: the name the format writes. Every format has names
   (keys, columns, `--options`), and only the compiler can point at two
   that collide.
3. **`m.as CODEC`** on a field: use this named value of the interface, not
   the instance found. It covers `json.text` and `json.digits`
   (`@[json.as Json.text]`), a `bigint` column and `Args.choice`, with no
   table. Haskell's `DerivingVia` does this by coercion between types of
   one representation [web:
   [GHC](https://downloads.haskell.org/ghc/latest/docs/users_guide/exts/deriving_via.html)];
   naming a value needs no such rule.

Everything else is a **note**: the option records' fields and each field's
`--|` doc, copied into the shape (`Field` gains `doc` and `notes`, a list
of name and `Data`; types and constructors likewise). The compiler checks
a note's spelling and type and gives it no meaning: `json.tag` becomes a
note `Json.ofData` reads, `args.short` one `Args.parse` reads, by name
(`field.note "short"`). So there are no option kinds and no hook.

Two comparisons shaped this. Rust lists a derive's helper attributes in
its declaration, inert and in scope only under that derive [web: Rust,
above]; serde puts all its options under one name and words "unknown serde
field attribute" itself [web:
[attr.rs](https://raw.githubusercontent.com/serde-rs/serde/master/serde_derive/src/internals/attr.rs)].
Here the mark's name is the prefix and the compiler words the error, so
every library's read alike. GHC's `Generic` gives every library one
representation of a type, and `DeriveAnyClass` derives a class from it
[web: [GHC](https://downloads.haskell.org/ghc/latest/docs/users_guide/exts/generics.html)]:
this design without D4170, and with no room for a library's options.
Unison "does not support typeclasses" [web:
[Unison](https://www.unison-lang.org/compare-lang/unison-for-scala-devs/),
as a search quoted it], so it has nothing to derive.

**What a library can't yet say: its own refusals.** `Std.Args` wants "a
`Bool` option's default must be `False`", a row "a union can't be a row",
JSON "the tag's key is also a field's key" (compiler-made today). If
wanted (Q3): the interface may have a second field, `checks: Shape → List
Described.Complaint`, a pure function the compiler evaluates on the
generated shape, reporting each complaint at the field it names. That is
library code run at compile time: total, and with no sight of syntax, so
not a macro, but a step past "the compiler knows three things".

## 5. Stages

| | What | Size [guess] |
|---|---|---|
| 1 | Generation as a derive pass; `@[mark "json"]` on `Json.Codec` in std; `json.name`, `json.as`, `json.tag` as a note; proof fields by sort; `MARKS` deleted. The least that moves JSON onto it. JSON's tag clash stays a compiler rule until stage 3 | 3 h |
| 2 | Docs and notes in `Shape`; option records for any mark; the messages of §1; a test library's `@[row]` in `examples/` | 2 h |
| 3 | A library's own refusals, if Q3 is yes | 2 h |
| 4 | Marked types that hold each other; recursion through any container | 1.5 h |
| 5 | Hover, go to definition and `stitchwort doc` for marks and options | 1 h |
| 6 | `@[args]` in `Std.Args`, the first real second format | own ticket |

Stage 1 can be cut in two: the move alone fixes the four limits in §1.

## 6. Questions for Matt

- **Q1: how a library writes its mark.** Way 2 (an attribute on the
  interface, options as records), way 1 (a `mark` declaration, new syntax
  in both formatters) or way 3 (a value). [rec: way 2]
- **Q2: `@[json.as Json.text]` in place of `@[json.text]` and
  `@[json.digits]`** (D4176 named the short forms). One general form
  serves every library's named codecs; the short forms need a kind of
  option only JSON uses. A refused plain `Nat` would offer `SafeNat`,
  `@[json.as Json.text]` and `@[json.as Json.digits]`. [rec: yes]
- **Q3: may a library refuse a marked type in its own words** (§4), run
  by the compiler? Without it `@[row]` on a union compiles and fails
  when run. [rec: yes, as stage 3]
- **Q4: does a mark need an import?** `@[json]` works in any file today.
  Declared in a library, `row` would be in scope where `Sql.Row` is
  imported, as constructors come with their type, and `@[json]` would
  need `import Std (Json)`, which a file using JSON has anyway. Otherwise
  two libraries' `row` clash with no way to choose. [rec: yes]

## 7. Not verified

- Whether the check cache records what a derive pass relied on, and
  whether the elaborator can evaluate `checks` and read the result back
  as tests and `byComputing` do: assumed, not read.
- Unison: a search and the one line it quoted; no page on deriving found.
