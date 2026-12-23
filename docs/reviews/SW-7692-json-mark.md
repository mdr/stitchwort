# Review: `@[json]` writes a type's `Json.Codec` (SW-7692)

Reviewed: `lane/SW-7692` at `4c0f686430` (two commits over `7cf997b483`), by
reading `crates/syntax/src/marks.rs`, the changes to `attributes.rs`,
`module.rs`, `entry.rs` and std's `Described` and `Json`, and by about 60
programs run with the branch's compiler. The programs that show something are
in [SW-7692-probes](SW-7692-probes/). No cargo build, and nothing run through
the language server.

## Verdict: merge after fixes

One wrong result (finding 1), which needs fixing or refusing before merge.
Findings 2 and 3 are refusals of ordinary, valid types with a message that
doesn't say why; both have a small fix and should go in the same lane.
The rest are follow-ups.

What held up: every round trip I tried apart from finding 1 gave the same
JSON back (records, unions with brace and bracket constructors, new types of
new types and of `Option`, two type parameters, a parameterised type nested
in itself, recursion through `Option (Option T)`, `List (Option T)`,
`List (List T)`, two types named `Item` in two namespaces one holding the
other, keys with `"` and `\` in them). Fields renamed to each other's names
swap correctly. A repeated key and a repeated tag are refused by the reader,
unknown keys are skipped, a missing key is refused by name. Generated code
means the library's names whatever the user has: a file with its own
`Json`, `Described`, `Result`, `Some`, `name`, `shape`, `value`, fields
called `value`, `name`, `shape`, `tag`, `described`, `default`, `fields`,
`fromData`, and no `import Std (Json)`, converts correctly, and `Std` can't
be redefined (`E-STD-NAMESPACE`). A proof field is rebuilt by `if ok: P`
in ordinary checked code, so the kernel checks every value a reader builds;
nothing in the elaborator trusts a generated name (the three recognisers in
`marks.rs` are used only for wording and ordering).

## Wrong results

### 1. An optional field with a default doesn't come back as `None`

`default-on-option.sw`:

```
@[json]
type D = { b: Option Text := Some "dflt", c: Option (Option Text) := Some None }
```

`{ b = None, c = None }` is written `{}`, and `{}` reads as
`(Some "dflt", Some None)`. Written then read is another value, silently.
Reading `{"b":null}` does give `None`, so the reader is right and the writer
loses the value: a `None` in a field with a default has to be written as
`null`, not left out. The mark is what puts a default beside an `SOption`
shape (`fields_of` in `marks.rs`), and `Json.ofData` leaves out every `None`
field. Fix in `Json.ofData` (write `null` for a `None` field that has a
default), or refuse a default on an `Option` field in `marks.rs` until then.
For `Option (Option a)` that isn't enough: `null` already means `Some None`,
so with a default there is no JSON left for `None`, and that case wants the
refusal.

## Refusals of valid types

### 2. A type with a parameter that isn't a `Type` can't be marked

`value-parameter.sw`:

```
@[json]
type Bounded (max: Nat) = { value: SafeNat, ok: value.value ≤ max }
```

gives `E-UNSOLVED` twice at `@[json]`, "the compiler couldn't work out what
goes here ... a `_` in a declaration's type must be worked out from the type
alone", then `test "b" not run (it uses ``Bounded.%instJson``, which depends
on ``Bounded.%json%shape``...)`. The same for `(f: Type → Type)`
(`higher-kinded-parameter.sw`). Cause: `with_params` binds every parameter
as `[max: _]`, and nothing in `Std.Described.Shape` or `Std.Described
SafeNat` settles `max`. A type parameter is settled only by its own
`[auto: Json.Codec a]`. Fix: bind each parameter with the type it was
written with (`p.ty.clone()`), not a hole. A record with a bound as a
parameter and a proof about it is exactly what proof fields are for, so this
is worth doing before merge.

### 3. An instance declared below the marked type isn't waited for

`instance-below.sw`: `Pair = { a: Colour, b: Colour, differ: a ≠ b }` marked,
with `instance Colour.instDecEq: DecEq Colour` further down the file, gives
`E-MARK-FIELD`, "this fact about its fields can't be decided when a value is
read". With the instance above the type it works, and a plain `def` using
`if h: a ≠ b` above the instance works too. This is `module.rs`'s change:
a generated definition now waits only for instances whose head it names, and
`Pair.%json%from` names `Pair`, the constructors and the proposition, not
`Colour`. Fix: narrow the edges only against other marks' generated
instances (the case the change was made for), and keep waiting for every
hand-written instance; or count the marked type's own declaration's mentions
for each of its generated definitions.

### 4. A default that names an earlier field

`default-names-field.sw`: `type Dd = { a: SafeNat, b: SafeNat := a }` is
valid unmarked; marked it is `E-UNKNOWN-NAME` `a` at the default, because the
default is copied into the shape, where no field is in scope. Either refuse
it in `marks.rs` in words (`E-MARK-FIELD`: a default that depends on other
fields can't be part of the type's form) or leave such a field without a
default in the shape and fill it in the reader. Not needed for merge.

### 5. A field with the name of a type parameter

`parameter-named-as-field.sw`: `type Box (value: Type) = { value: value, n:
SafeNat }` is valid unmarked; marked it is "expected `Type`, but this has
type `value✝`" at the parameter. The reader's `fun value => …` captures the
`[value := value]` of the next field's description. This is the one capture
I found. Fix: take the fields' descriptions (`T.%json%field%X [a := a]`)
in `let`s with `%` names before the first lambda. Rare; follow-up.

## Wording

6. **A proof that mentions no earlier field, and a dependent data field.**
   `ok: 1 = 1` or `ok: 0 < n` (`n` a parameter) is `E-UNIVERSE`, "expected
   something of type `Type`, but this has type `Prop`", plus an `E-UNSOLVED`
   at the mark (`proof-without-field.sw`); the proposal's §10 says it is
   "refused as having no codec", which isn't what happens. `i: Fin n.value`
   is "`if h: …` needs a proposition ... use `if c then … else …` for a
   `Bool`" at the field's type (`dependent-data-field.sw`): the user wrote no
   `if`. Both are only refusals, never a wrong codec (see "Proof fields by
   syntax" below), but neither mentions the mark or what to do.
   `mark_field_error` could reword both, as it does `NoInstance`.
7. **Notes that point the wrong way** (`field-notes.sw`): `b: Float` says
   "mark `Float` with `@[json]` where it is declared"; `f: List Int` and
   `d: Map Text Nat` say "holds a `Int`/`Nat` ... say how the field is
   written with `@[json.text]` or `@[json.digits]`", which is then refused
   ("applies to a field whose type is written `Nat` or `Int` itself"); "a
   `Int`". For a library type the note should not offer marking it, and for
   a number inside a container only `SafeNat`/`SafeInt` is a way out.
8. **Generated names show** in three places: the "not run" line of a test
   (`it uses ``H.%instJson``, which depends on ``H.%json%shape``` ), the
   summary (`2 errors: in ``H`` and ``H``` and three identical lines
   `Bounded  needs ``Bounded``` ), and `check --index`, which lists all of
   `Proj.Main.Item.%json%from`, `…%json%to`, `…%instJson` and the rest as
   declarations at the mark's range, so an editor outline or symbol search
   built from the index will list about eight per marked type (not tried in
   an editor). `doc`, `lint` and `search` are clean.
9. **The user's own `List`, `Option`, `Nat` or `Int`** (`own-list.sw`):
   `holds` and the `json.text` table go by the written name, so a file's own
   `List` holding the type is "these patterns match a `List`, but the
   argument has type `List T`" at the mark, and `@[json.text]` on the file's
   own `Nat` is "expected `Std.Described Nat`, but this has type
   `Std.Described Std.Nat`". Refusals; rare.
10. **An unmarked type at a use** (`Json.encodeText plain`): the note is the
    general "an instance of `Json.Codec` for `Plain` can be declared in
    `Main`"; it could say to mark the type.
11. One error per marked type: `marks.rs` stops at a type's first problem.

The ten likely mistakes otherwise read well: `@[json]` on a `def` or a
synonym, `json.name` without or with an unquoted argument, `json.tag` on a
record, the mark twice, `json.name` on a type, a field called `tag`, a mark
beside a hand-written instance (`E-INSTANCE-OVERLAP` at the mark, pointing at
both), a function field, a tuple field, two marked types holding each other.

## The questions asked

**`module.rs` (5).** It can't change a program without marks: the new branch
is taken only for a signature whose name has `.%json%` in it or ends
`.%instJson`, and source can't write one (`def A.%json%x` is `E-PARSE`). It
only removes edges, so it can't let a cycle through. What it can do is
finding 3.

**The formatter (6).** `fmt` exits 2 with the mark's error for misuse found
by syntax (`E-MARK`, `E-MARK-NAME-CLASH`, the held-inside `E-MARK-FIELD`),
and formats normally when the misuse is found by types (a `Nat` field). So
format-on-save stops working while, say, `@[json.name "…"]` is on a field
and `@[json]` isn't on the type yet. Simple to avoid: `expand` shouldn't run
inside `lowered_module`. Make it a step the checking entries call
(`parse_module_recovering`'s callers in the driver), and let `fmt`'s
`parse_module_within` return the module as written. That also keeps
generated declarations out of the formatter's same-program comparison and
out of anything else that reads a lowered module to show it.

**The two calls (7).** The path in refusals as a second commit changing
`fromData`'s type: yes. It is the right end state (`parcels[1].weight: …`),
outside std only one example and the proposal's sample write `fromData` by
hand, and `Json.Codec.via`
keeps its `Text` reason. Proof fields by syntax for now: acceptable. A
field wrongly taken for a proof must be a `Prop` to get past `if h: …`, and
a `Prop` has no data to lose; a proof not recognised is a `Prop` where a
`Type` is wanted. So a misreading is always a refusal. The cost is findings
4 and 6 and the false refusals; deciding by the field's sort in the
elaborator is the end state.

**`marks.rs` for library marks (8).** The generator (`Gen`: syntax of a
`type` in, declarations out, everything at absolute `Std.` names, proofs
re-decided) would be kept; where it runs and what feeds it would not. It
runs while a file is lowered, from a `const` table, before any library file
is known, so a mark a library declares can't reach it; and `shown_name`,
`generated_field` and `generated_reader` find generated names by scanning for
the table's mark names. With declared marks, expansion has to happen after
imports are resolved, with the table built from loaded declarations, and a
generated declaration should carry what it is (a field on the `Decl`, say)
instead of being recognised by its name. Moving `expand` out of the parser,
as the formatter wants anyway, is the first half of that. Two parts of the
table are JSON's own and won't generalise as they stand: `codecs`
(`json.text` chooses a named codec by the field's written type) and the
hard-coded `List`/`Option` recursion, which a second format would share only
if its interface also holds a `Std.Described`.

## Not done

The language server itself, the self-hosted formatter (`tools/fmt`), native
and JavaScript runs beyond one `run` and one `run --js` of a project `main`
(both printed the expected JSON), and the check cache and hash snapshots.

## Aside

`type Std = | S` is `E-INTERNAL`, "deriving `==` for `Std` failed", on tonight's
main too (the note inside is `E-STD-NAMESPACE`). Worth a
small ticket.
