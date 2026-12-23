# Deriving code from a type's shape

**Status:** a design paper for Matt's decisions (SW-3382, 23 December 2026,
Fable; D3614 put the idea on the backlog, D4165 asked for this paper as
groundwork for microservices). Nothing in the compiler or std changed. The
experiments are in [deriving-from-shape/](deriving-from-shape/) and check
with today's compiler.

Labels: **[run]** checked or run today with the release compiler;
**[read]** from this repository's code or docs; **[web]** from a page
fetched today (link beside it); **[guess]** an estimate with no measurement
behind it. Sizes are agent time: hours of lane work.

## 0. The page that stands alone

**The problem.** A JSON codec, a config reader, a database row decoder, a
command line's record form and a test generator are all the same program:
walk a type's constructors and fields, by name. Today only the compiler can
do that walk. It does it for `==`, `<`, printing and `Finite` in 10,285
lines of Rust [read], and D3614 rightly refused to add a library's own walk
(`Args`) to that pile. So a service's author writes every codec by hand:
`Parcel.toJson`, `Booking.fromJson`, four `JObject [...]` literals and four field lists in
[microservices/layered.sw](microservices/layered.sw).

**What you'd write.** Nothing on the type, and one call where the JSON is:

```
type Booking = { postcode: Text, grams: Nat }

let booking: Booking := Json.decode request.body     -- Err "$.grams: expected a number"
{ status = 201, body = Json.encode booked }
```

**The recommendation.** One more derived interface, the last one the
compiler needs to know: `Described`. For each type the compiler derives a
plain value that describes it (`Booking.shape`: its constructors, field
names, docs, defaults) and a pair of functions between the type and one
universal value, `Data` ("constructor 0, fields `[DText …, DNat …]`"),
with the proof that going there and back loses nothing. Everything else is
ordinary library code: `Json.encode` is a function over `Shape` and `Data`
that anyone can read, step through, test and prove about. The same
description serves config readers, rows, `Args`' record form and
generators. Not macros, for now: nothing a service needs requires them, and
the description is exactly what a macro would be handed if we add them
later.

**Why this one.** I built the two "description as a value" designs by hand
and ran them [run]:

- *Typed codes* ([codes.sw](deriving-from-shape/codes.sw), 417 lines): a
  record, a union, a refined type whose decoder checks the proof, a new
  type and `Page a`, one generic encoder and decoder, error paths, and the
  round-trip theorem **proved once for every record and union**, in about
  140 lines that went through at the first or second attempt. It cannot
  describe a recursive type: the kernel refuses the fixpoint it needs
  (`E-POSITIVITY`), and the Haskell-style knot does not tie in a total
  language ([knot.sw](deriving-from-shape/knot.sw)).
- *A universal value* ([data.sw](deriving-from-shape/data.sw), 200 lines):
  the recommended design. It handles `Tree` with a `List Tree` inside,
  passes the termination checker with no annotations, and reports
  `$.children[0].weight: expected a number`.

**Its cost.** Speed: the generic codec is interpreted. A two-field record's
encode-and-decode costs 0.07 µs written by hand and 0.4 to 0.7 µs through
the description, 6 to 10 times more [run]; against a request that takes 7 µs
before any JSON text is parsed this is tolerable, and a compiler pass can
win it back later [guess]. Scope: a type customises its description once
for every format (as Rust's serde does), not per format. Build: about 20 to
30 lane-hours for the interface, the derivation, `Json` over it and the
proofs [guess], in five stages of which the first needs no compiler change.

**Your decisions** (§6): description as data or macros; derived for every
type or only where asked; whether wire names live in attributes on the
type.

## 1. What people want to write

### 1.1 A library's user

The types of `layered.sw`, and what each should mean on the wire. Nothing
is written on a type unless it wants something unusual.

```
type UserId = new Text                                  -- "ada": a new type is its contents
type Weight = { grams: Nat, ok: 0 < grams ∧ grams ≤ 30000 }
                                                        -- {"grams":1200}: the proof has no key,
                                                        -- and decoding 5000000 is refused
type Booking = { postcode: Text, grams: Nat }           -- {"postcode":"EH1 1AA","grams":1200}
type ParcelError =                                      -- {"tag":"NoSuchParcel","id":7}
  | WeightRefused (grams: Nat)
  | CourierRefused (why: Text)
  | NoSuchParcel (id: ParcelId)
type Page (a: Type) = { items: List a, next: Option Nat }
                                                        -- {"items":[…]}: a missing Option is None
type Tree = | Leaf (weight: Nat) | Node (label: Text) (children: List Tree)
type Settings = { port: Nat := 8080, logLevel: Text := "info" }
                                                        -- {} decodes: missing fields take defaults
```

Renaming and tagging, where a wire format already exists (the JS boundary
has this today as `@[js.name]` and `@[js.tag]` [read]):

```
@[wire.tag "type"]
type Shape = | @[wire.name "DOT"] Dot | Circle (@[wire.name "center_x"] centerX: Nat)
```

Errors. A decoder that meets the wrong value says where (both run today in
the experiments); a type that can't be described says which field stops it,
as `==` does today [run, for `==` on `Weight`]:

```
Err "$.children[0].weight: expected a number"
Err "$: missing field 'grams'"
Err "$.tag: no case 'Lost'"

[E-INSTANCE-NONE] Error: no `Described` instance for `Route`
  Note: it isn't derived for `Route`: its field `handler` is a function; write the instance by hand
```

### 1.2 A library's author

The author of `Std.Json`, `Config`, `Sql.Row` or `Args` wants to write a
total function over a type's constructors and fields, once, with no
compiler work, and to prove a law about it once for all types:

```
def Json.encode [auto described: Described a] (x: a): Json
def Json.decode [auto described: Described a] (json: Json): Result a Json.Error
theorem Json.decodeEncode ∀ [auto described: Described a] (x: a): Json.decode (Json.encode x) = Ok x
```

## 2. What we have

- **Derived instances** [read]. `DecEq`, `Ord`, `Show`, `Finite`, the
  index and induction helpers are written in Rust (`crates/elab/src/derive*.rs`,
  10,285 lines). Each generates *source*, which is elaborated like any
  definition, so the kernel checks it and nothing is trusted
  (`derive.rs`, module doc). They handle recursive, mutual and nested
  types by generating one helper per container (`T.%m1%show`). Their cost
  has needed three papers (derived-instances-rethink.md: cubic in a
  constructor's fields).
- **`T.iso`** [read]. Every record already gets its isomorphism with the
  tuple of its fields, round trips proved (docs/syntax.md, "`T.iso`";
  D4016), and `Std.Iso` carries instances along it. It stops at proof
  fields, several constructors and recursion, which are exactly the cases
  a codec needs.
- **The JS boundary** [read] is a record-to-JSON mapping inside the
  compiler: records as objects, `$tag` for unions, `@[js.name]`,
  `@[js.tag]`, `@[js.unboxed]`, defaults for missing properties, and a
  proof field "re-established by a decision procedure once the fields it's
  about are decoded" (docs/syntax.md). It is the design to copy for
  refined types, and it is the fifth walk over a type's shape that the
  compiler owns.
- **Attributes** [read] are a closed set: an unknown one is
  `E-ATTRIBUTE-UNKNOWN`, and they are not part of content hashes.
- **Interfaces and instance search** [read]: an interface is a record;
  instances may have `[auto]` prerequisites; two instances with the same
  head are refused (interfaces.md §5.6). So "a generic instance unless a
  hand-written one exists" cannot be said with two instances; a module's
  own instance replacing the derived one is already a rule for `DecEq`.
- **Records with defaults, `Std.Args`** [read]: defaults exist in the
  language; `Args` is combinators only since D3614, and its record form
  (A2) was dropped for want of this mechanism.
- **Erasure** [read]: proofs and type formers are erased at run time
  (docs/core.md); no description of a type exists in a running program
  unless a program builds one as a value.
- **The kernel** [run]. It accepts a universe of codes with a function
  from codes to types (`Code.Value: Code → Type`, by large elimination,
  over three types defined together), dependent matches on it, and a
  code type in `Type 1` that holds a `Type`. It refuses a data type that
  recurs through a type-computing function: `type Mu (code: Code) = | Roll
  (value: Code.In (Mu code) code)` is `E-POSITIVITY`, "inside `Code.In`,
  which is a definition, not a data type". That rule is sound and ordinary
  (Lean and Rocq have it); lifting it is a kernel change I don't recommend.
- **The optimiser** [read, run]. `crates/rt/src/opt.rs` inlines small
  non-recursive functions, resolves matches on known constructors and
  specialises recursive functions for known closures and dictionaries
  (SW-2135, SW-7258). It does not specialise a recursive function for a
  known *data* argument, so an interpreter over a constant description
  stays an interpreter (§4, measured).

## 3. The options, on the same example

`Booking` and `Tree` throughout; "author" is the JSON library's author.

### (a) A derived description as a value, codecs generic over it

Haskell's `GHC.Generics` gives each type a representation type built from
`U1`, `K1`, `M1`, `:+:` and `:*:`, with names held in types
[web: [GHC.Generics](https://hackage-content.haskell.org/package/base-4.22.1.0/docs/GHC-Generics.html)];
generics-sop makes it one n-ary sum of n-ary products
[web: [generics-sop](https://hackage.haskell.org/package/generics-sop)];
Scala 3's `Mirror` gives element types, labels, `fromProduct` and `ordinal`,
used with `inline` and `summonInline` at compile time
[web: [derivation](https://docs.scala-lang.org/scala3/reference/contextual/derivation.html)];
Rust's facet gives each type a `SHAPE` constant read at run time, and
bevy_reflect a run-time `Reflect`
[web: [facet](https://docs.rs/facet/latest/facet/), [bevy_reflect](https://docs.rs/bevy_reflect/latest/bevy_reflect/)].
Two sub-kinds matter here.

*Typed, one layer, recursion through the field's own instance* (Haskell's
`K1`). The author writes one instance per representation piece. This is
[knot.sw](deriving-from-shape/knot.sw) [run]: the code needs `Type 1`
(accepted), and then a recursive type's code and its encoder each mention
the other. Haskell ties that with laziness. Here it is `E-TYPE-MISMATCH`
(the code has no body yet while the encoder is checked), and if it were
let through, a codec that is a recursive *value* is not a structurally
recursive *function*, so termination has nothing to hold on to.

*Untyped, first-order* (facet, bevy_reflect, and serde's data model in
spirit): §5's recommendation. The compiler derives:

```
def Tree.shape: Shape := SUnion [
  { tag = "Leaf", fields = [{ name = "weight", shape = SNat }] },
  { tag = "Node", fields = [{ name = "label", shape = SText }, { name = "children", shape = SList SSelf }] }]
def Tree.toData: Tree → Data
  | Leaf weight => DCase 0 [DNat weight]
  | Node label children => DCase 1 [DText label, DList (Tree.allToData children)]
def Tree.fromData: Data → Option Tree
theorem Tree.thereAndBack ∀ (tree: Tree): Tree.fromData (Tree.toData tree) = Some tree
```

and the author writes `Json.ofData: Shape → Data → Json` and `Json.toData:
Shape → Json → Result Data Text`, 100 lines in
[data.sw](deriving-from-shape/data.sw) [run].

### (b) A universe of codes interpreted into types

The dependently typed tradition: Altenkirch and McBride, "Generic
Programming within Dependently Typed Programming" (2002/2003); Chapman,
Dagand, McBride and Morris, "The Gentle Art of Levitation" (ICFP 2010)
[web, search results only]. [codes.sw](deriving-from-shape/codes.sw) is
this [run]:

```
type Code = | CNat | CText | CBool | CList (item: Code) | CRecord (fields: Fields) | CUnion (alts: Cases)
def Code.Value: Code → Type                      -- CRecord … ↦ (Text, (Nat, ()))
def Code.encode: (code: Code) → Code.Value code → Json
def Code.decode: (code: Code) → (path: Text) → Json → Result (Code.Value code) Text

interface Shaped (a: Type) = {
  code: Code,
  toValue: a → Code.Value code,
  fromValue: Code.Value code → Result a Text,    -- refuses a refined value
  thereAndBack: ∀ (x: a) => fromValue (toValue x) = Ok x
}
```

It is the most pleasant to prove about: a value of `Code.Value code`
cannot be malformed, so the generic functions have no junk cases, and
termination is free because the recursion is on the code. Everything in
§1.1 except `Tree` works. Recursive types need a fixpoint of codes, which
the kernel refuses (§2), and the literature's known pain is the same one:
generic libraries over codes don't reach native data types, which is why
Ko, Chen and Lin, "Datatype-Generic Programming Meets Elaborator
Reflection" (ICFP 2022), bridge the two with metaprograms
[web: [ICFP 2022](https://icfp22.sigplan.org/details/icfp-2022-papers/9/Datatype-Generic-Programming-Meets-Elaborator-Reflection)].

### (c) Macros or elaborator reflection

Lean 4 registers deriving handlers of type `Array Name → CommandElabM
Bool`; libraries can add their own, and core's `ToJson`/`FromJson` handlers
build syntax and elaborate it
[web: [deriving](https://lean-lang.org/doc/reference/latest/Type-Classes/Deriving-Instances/), [FromToJson.lean](https://raw.githubusercontent.com/leanprover/lean4/master/src/Lean/Elab/Deriving/FromToJson.lean)].
Serde's derive is a procedural macro
[web: [serde derive](https://serde.rs/derive.html)]; Idris 2 derives with
`%runElab` [web: [elab-util](https://stefan-hoeck.github.io/idris2-pack-docs/docs/elab-util/docs/Language.Reflection.Derive.html)];
aeson offers Template Haskell's `deriveJSON` beside `Generic`
[web: [Data.Aeson.TH](https://hackage-content.haskell.org/package/aeson-2.3.3.0/docs/Data-Aeson-TH.html)].
The author writes a program that produces syntax:

```
derive Json.Codec for (type: TypeInfo) :=            -- invented syntax
  let arms := type.constructors.map (c => quote(| $(c.pattern) => JObject [$(c.fields.map fieldEntry)]))
  quote(instance $(type.name).jsonCodec: Json.Codec $(type.ref) := { encode = match $arms, decode = … })
```

This is what our own `derive_show.rs` is, moved into the language. It is
the most general (it can make new declarations: lenses, builders, typed
queries) and the fastest at run time (direct code). It needs the most:
compile-time execution of user code in the elaborator, a syntax or term
type with quotation and hygiene, and tool support for code that has no
source. The law is proved per generated instance, never once. And a
generated decoder for a recursive type has the termination problem in
every instance: it finds a field by name and recurses into what it found,
which is not a structural call, so each needs a `decreasing` measure and
its proof.

### (d) A small template language

The library gives a function for each constructor and each field, and
`deriving` folds them: `deriving Json.Codec` expands to `Codec.union
[Codec.case "Leaf" …]`. It is (a)'s typed variant written as combinators,
and meets the same knot for recursive types, since the result is a
recursive value. The contrasts decline the feature instead: Gleam's
language server writes the decoder into your file as a code action
[web: [language server](https://gleam.run/documentation/language-server-reference/)];
Elm's guide has decoders written by hand
[web: [Elm guide](https://guide.elm-lang.org/effects/json.html)]; PureScript
derives `Generic` and uses `genericEncodeJson`
[web: [argonaut-generic](https://github.com/purescript-contrib/purescript-argonaut-generic)],
which is (a); Zig's `std.json` switches on `@typeInfo(T)` and loops over a
struct's fields at compile time
[web: [stringify.zig](https://raw.githubusercontent.com/ziglang/zig/0.14.0/lib/std/json/stringify.zig)],
which is (a) with the interpreter run by the compiler.

### (e) Code generation outside the compiler

A tool, or an editor action as in Gleam, writes `Booking.toJson` into the
file. No language change and fast code, but the generated text is ours to
keep in step with the type, it is noise in review, and a law must be
proved per copy. Worth having as an *escape* (§5.5), not as the mechanism.

## 4. How they compare

| | (a) universal value | (b) typed codes | (c) macros | (d) templates | (e) outside |
|---|---|---|---|---|---|
| Library author writes | total functions over `Shape`, `Data` | total functions over `Code` | a syntax generator | combinators | a generator tool |
| Recursive, nested types | yes [run] | no: `E-POSITIVITY` [run] | yes, with a measure each | no: the knot [run] | yes, with a measure each |
| Refined field checked | yes, in `fromData` | yes [run] | yes | yes | yes |
| Law proved once for all types | yes; needs "data fits shape" (§5.4) | yes, proved [run] | no: per instance | per combinator | no |
| Run-time cost against hand-written | 6 to 10× [run] | 2.5 to 7× [run] | 1× | about 1× [guess] | 1× |
| Read, step, debug | ordinary code | ordinary code, dependent types | generated code with no source | ordinary code | ordinary code, much of it |
| New compiler machinery | one derivation | one derivation | staging, quotation, hygiene | a `deriving` form | none |
| New trusted code | none | none | none (kernel checks output) | none | none |
| Editor, formatter, search, hashes | nothing new (§4.3) | nothing new | all four need work | formatter pair, slices | nothing new |

### 4.1 What the experiments showed [run]

All with `/private/tmp/…/sw-now/stitchwort`, std from this worktree.

- **Typed codes work in the language as it is.** Three code types defined
  together, a function from codes to types, dependent matches and nested
  recursion through `List` all checked without annotations; the whole
  417-line file elaborates in 0.43 s, and checks in about 0.3 s, tests
  included.
- **The round trip is provable once.** `Code.faithfulRecord` and
  `Code.faithfulUnion` say that decoding undoes encoding for every record
  and union whose names differ; with `faithfulNat`, `faithfulText` and
  `faithfulList` every code is covered, and `roundTrip` lifts a faithful
  code to `fromJson (toJson x) = Ok x` for the described type. About 140
  lines, 14 theorems, no `cases` search heavier than one contradiction.
  The condition is real and I had not seen it before writing the proof:
  **fields are found by name, so two fields with one name, or a field
  called `tag` in a union, break the law**. For a given type the condition
  is closed by `byComputing` (its names are literals); giving `Booking`
  two `postcode` fields makes exactly that step fail, with "this statement
  is false; a counterexample" [run].
- **A refined type costs one line of proof.** `Weight.parseOwn` (parsing a
  weight's own grams gives it back) is `Decidable.elimEq` applied once;
  the decoder then refuses 5,000,000 g with the type's own message.
- **A parameterised type's description is a function of its parameter's**
  (`Page.shaped [auto shaped: Shaped a]`), and its law follows from the
  parameter's by one `rewrite`.
- **Recursive types stop typed codes twice over**: `E-POSITIVITY` for the
  fixpoint, and the knot for the one-layer form (§3 a, b).
- **The universal value reaches them.** In `data.sw` the decoder recurses
  on the JSON: each entry of an object is decoded where it stands, then
  the fields are put in declared order, so no call goes through a lookup
  and the termination checker accepts it as written. `SSelf` is resolved
  only when descending. `Tree.thereAndBack` is two short theorems.
- **Speed.** 2,000,000 encode-and-decode round trips of a `Booking`,
  `build --native --optimize`, user time, load 22 to 30:

  | | time | per round trip | against hand |
  |---|---|---|---|
  | written by hand | 0.13 s | 0.07 µs | 1× |
  | typed codes, paths built only on error | 0.33 s | 0.16 µs | 2.5× |
  | typed codes, as in the file | 0.88 s | 0.44 µs | 6.8× |
  | universal value, paths built only on error | 0.85 s | 0.42 µs | 6.5× |
  | universal value, as in the file | 1.32 s | 0.66 µs | 10× |

  So the description does not disappear. Two separate costs: building the
  path text for every field although nothing failed (a third to a half of
  it; a real library adds the path segment as an error travels out), and
  interpreting a constant description (the rest).

### 4.2 Proving, errors, check time, trust

- *Proving.* (b) is easiest, done. (a) needs one more notion, "this data
  fits this shape", because `Data` can be malformed where `Code.Value`
  cannot; the same proof with that hypothesis threaded through, plus a
  derived per-type fact that `toData x` fits `T.shape` [guess: 4 to 6
  lane-hours, from the 140 lines above]. (c) and (e) can only prove each
  instance.
- *Errors.* Decode errors with paths work in both experiments. "No
  instance" errors are instance search's, with the derivation's reason as
  a note, as for `DecEq` today.
- *Check time per derived type.* A shape literal, two small functions and
  a proof that is one `rewrite` per constructor: nothing like the derived
  `DecEq` laws' cubic cost. `codes.sw`'s 60-odd declarations, five types
  and their built-in derived instances took 0.43 s together [run]; I did
  not time one derived description alone.
- *Trust.* None added by any option: the derivation emits source the
  kernel checks, as today's do.
- *Compile-time execution.* (a) and (b) need none. (c) needs all of it,
  with limits to design (time, purity, what a macro may read).

### 4.3 Tools

With (a), `Json.encode` is a library function: go to definition lands in
readable code, a goal mentioning it unfolds like any other, `stitchwort
search` finds it by type, and hashes are those of ordinary definitions.
`T.shape` is a constant a hover can print. There is no new syntax, so
neither formatter changes and no slice of `tools/fmt` moves; wire-name
attributes (§6, question 3) would be new attribute names only, which the
formatters already print. With (c) each of these needs a design: where
"go to definition" of generated code goes, how a goal shows it, what the
formatter does with quotations, and what a generated definition's hash
depends on.

## 5. Recommendation

**(a) with a universal value: one derived interface, `Described`; every
shape-driven library is plain code over it.** (b) loses recursive types,
which rules it out however well it proves. (c) is the only option that
does everything, but it is a second language inside the language, and
nothing in `layered.sw` needs it. If macros come later, `Shape` is the
type a macro would be given, so this is a step towards them, not a
detour.

### 5.1 The interface (std; the last built-in derivation)

```
--| Any value of a described type: which constructor, and its fields in declared order.
type Data = | DNat (number: Nat) | DInt (number: Int) | DText (text: Text) | DBool (bool: Bool)
  | DList (items: List Data) | DCase (index: Nat) (fields: List Data)

type Shape = | SNat | SInt | SText | SBool | SList (item: Shape) | SOption (item: Shape)
  | SUnion (name: Text) (alts: List Alt) | SRef (name: Text)      -- a type of the same group
type Alt = { tag: Text, fields: List Field }
type Field = { name: Text, shape: Shape, doc: Text, default: Option Data, wire: List (Text, Text) }

interface Described (a: Type) = {
  shape: Shape,
  toData: a → Data,
  fromData: Data → Result a Text,                -- re-establishes proof fields, or refuses
  thereAndBack: ∀ (x: a) => fromData (toData x) = Ok x,
  fits: ∀ (x: a) => (toData x).Fits shape,
  sound: shape.Sound                             -- names differ; closed by computing
}
```

The compiler derives it as it derives `Show`: generated source, kernel
checked, a helper per container for nested types, `[auto]` prerequisites
for type parameters, a note saying why not when it can't (a function
field, an index, a field whose type depends on an earlier data field). A
`new` type has its contents' description. A proof field has no data and is
re-established in `fromData` by its decision procedure, as at the JS
boundary. A module's own `Described` instance replaces the derived one.
(`data.sw` uses a simpler `SSelf`; the real `Shape` names its references,
or a parameter's shape placed inside another would capture the wrong
"self".)

### 5.2 Declaring a derivable library: `Std.Json`

There is nothing to declare. The library is functions:

```
def Json.encode [auto described: Described a] (x: a): Json :=
  Json.ofData described.shape (described.toData x)

def Json.decode [auto described: Described a] (json: Json): Result a Json.Error :=
  (Json.toData described.shape json).andThen (data => described.fromData data |> .mapErr Json.Error.refused)

--| Decoding undoes encoding, for every described type.
theorem Json.decodeEncode ∀ [auto described: Described a] (x: a): Json.decode (Json.encode x) = Ok x
```

with `Json.ofData` and `Json.toData` as in `data.sw`. `Config.read`,
`Sql.Row.decode`, `Args.record` and `Gen.any` have the same form and need
no compiler work each.

### 5.3 `layered.sw` with it

Gone: `Parcel.toJson`, `Booking.fromJson`, `Json.field`, `Json.asNat`,
`Json.asText`, `parcelTo` and every `JObject [...]` literal outside the
library; roughly 25 of the file's lines, and every later type costs none.

```
type Booking = { postcode: Text, grams: Nat }
type Booked = { id: ParcelId, pence: Nat }
type ParcelView = { postcode: Text, grams: Nat, pence: Nat }

def Parcel.view (parcel: Parcel): ParcelView :=
  { postcode = parcel.postcode, grams = parcel.weight.grams, pence = parcel.pence }

def ParcelError.toApi (error: ParcelError): ApiError := match error with
  | WeightRefused _ => { status = 422, code = "weight_refused", message = "a parcel weighs between 1 g and 30 kg", details = Json.encode error }
  | CourierRefused _ => { status = 502, code = "courier_refused", message = "the courier won't take it", details = Json.encode error }
  | NoSuchParcel _ => { status = 404, code = "no_such_parcel", message = "no such parcel", details = Json.encode error }

def ApiError.toResponse (error: ApiError): Response := { status = error.status, body = Json.encode error }

def ParcelController.book (tokens: Map Text UserId) (request: Request): {Parcels, Courier, Log, Throw ApiError} Response :=
  let user := authenticate tokens request
  let Ok booking := Json.decode request.body else why => throw (badBody why.message)
  let (id, pence) := calling (() => ParcelService.book user booking)
  { status = 201, body = Json.encode ({ id, pence }: Booked) }

def ParcelController.show … := { status = 200, body = Json.encode (calling (() => ParcelService.show user (ParcelId n))).view }

-- in the service: Log.info ("parcel booked", Json.encode ({ id, pence }: Booked))
-- in the tests:   post "s3cret" (Json.encode ({ postcode = "EH1 1AA", grams = 1200 }: Booking))
```

What stays by hand is the part that is a decision, not plumbing:
`Parcel.view` (the wire shows three of a parcel's facts and hides its
owner), and the status and code for each error. A bad body now answers
`400 $.grams: expected a number` instead of `expected a number`. (`let Ok
x := … else why => …` is written as I'd want it; today's `let … else` does
not bind the other case.)

### 5.4 The round trip

The statement is §5.2's, with no conditions for the caller: `sound` and
`fits` are fields of `Described` that the derivation proves. The library
proves once that `Json.toData shape (Json.ofData shape data) = Ok data`
for sound shapes and fitting data; `codes.sw` is that proof in the typed
setting. Two honest limits: it is the law for the JSON *value*, and a
printer and parser of JSON text need their own (that is `Std.Json`'s work,
not this paper's); and the other direction (`encode (decode json) = json`)
is false by design, since unknown fields are skipped and field order is
free.

### 5.5 Built-ins, limits

- **Should `Show`, `DecEq`, `Ord`, `Finite` move onto it? No.** `DecEq` and
  `Ord` carry laws stated about the type's own constructors that `==`,
  `auto` and the cost proofs compute with, and their speed matters;
  through `Data` both would get worse. `Show` could move and would lose a
  field type's own `Show` instance for nothing gained. What should move is
  the next would-be built-in: `Args`' record form, and in time the JS
  boundary's codec, which is this design with the walk in Rust.
- **What it can't do.** Make declarations (lenses, builders, typed query
  builders): that needs (c). Per-format customisation of one type: a type
  says once what its data is (a `Timestamp` as text), and every format
  sees that, as with serde's data model; a format-specific exception is a
  hand-written codec for the enclosing type. Functions, indexed families
  and fields whose types depend on earlier data: no description. Generated
  test values for refined types: `Gen.any` would have to guess a `Weight`,
  so those want a hand-written generator. Speed within a factor of two of
  hand-written code, until the optimiser learns to specialise an
  interpreter for a constant description; where that matters before then,
  a `stitchwort` code action that writes the codec out (option e) is the
  escape.

### 5.6 Stages

| Stage | What | Lane-hours [guess] | Shows |
|---|---|---|---|
| 1 | `Std.Described` (`Data`, `Shape`, the interface, instances for std's types by hand) and `Json.encode`/`decode` over it, with hand-written instances for `layered.sw`'s types. No compiler change. | 4 to 6 | the end state's user code, minus the derivation |
| 2 | The compiler derives `Described`: records, unions, parameters, new types, proof fields, recursion, nesting, defaults and docs. `layered.sw` rewritten as §5.3. | 6 to 10 | §1.1 entire |
| 3 | `Json.decodeEncode`, proved once (`Fits`, `Sound`, the derived `fits`). | 4 to 6 | the law |
| 4 | A second and third consumer: `Args.record` (the A2 that D3614 dropped) and a config or environment reader. | 4 to 6 | that the description is general, not JSON-shaped |
| 5 | Speed, only if a service benchmark asks: paths built on the way out; specialising a recursive function for a constant data argument in `opt.rs`. | 4 to 8 | the factor against hand-written |

**What would tell us to stop.** After stage 1: if the hand-written
instances read worse than hand-written codecs, the interface is wrong.
After stage 2: if nested containers beyond `List` and `Option` (a `Map
Text Tree`) need a helper the derivation can't generate. After stage 3: if
the law needs a condition a user must discharge. After stage 4: if the
second consumer needs things `Shape` can only carry as untyped strings.
Any of these is evidence for (c), and nothing built is wasted by it.

## 6. Questions that are Matt's

1. **Description as data, or macros?** *Recommend: data* (§5). Its cost:
   generic code runs 6 to 10 times slower than hand-written until stage 5,
   and libraries cannot generate declarations. Macros' cost: staging,
   quotation, hygiene and tool support, perhaps ten times the build
   [guess], and no law proved once. This is D3614's "maybe it's macros",
   answered "not yet, and here is the bridge".
2. **Derived for every type, or only where asked?** *Recommend: for every
   type whose constructors are visible, derived the first time something
   asks for it*, as `==` and printing are for every type (D3609), with no
   syntax. Its cost: any such type can be turned into JSON without its
   author having said so, and a secret in a record prints in a log unless
   the type writes its own instance. The alternative is a marker
   (`deriving Described`, or an attribute), which is new syntax for both
   formatters and a line on most service types.
3. **Do wire names live on the type?** *Recommend: yes, as open
   attributes* (`@[wire.name "center_x"]`, `@[wire.tag "type"]`) that the
   compiler copies into `Shape` uninterpreted and libraries read, one
   spelling for every format, with `@[js.name]` becoming the same thing in
   time. Its cost: attributes stop being a closed set, so a misspelt one
   is caught by a library's check of the shape, not by `E-ATTRIBUTE-UNKNOWN`,
   unless libraries declare the names they read. The alternative, options
   passed at each call (`Json.encodeWith snakeCase`), needs no language
   change and covers conventions but not one odd field. This decides
   whether `Field` carries `wire` in stage 1.

## 7. Gaps worth tickets whatever is decided

- `List.lookup` has no lemmas in std (found, skipped past a prefix, absent);
  `codes.sw` proves three for its own `find` (`Json.findHere`,
  `Json.findSkip`).
- `let Ok x := e else …` cannot name the other case (§5.3).
- `()` has no eta by computing: `(v.fst, v.snd.fst, ())` and `v` differ for
  `byComputing` until `v` is matched, though pairs have eta (met in
  `Booking.faithful`'s first version).
- A theorem's implicit type variable is `E-UNKNOWN-NAME` when it is also
  named in an explicit `[a := a]`; writing `[a: Type]` fixes it.
- `Empty.absurd` is refused in a proof (`E-UNIVERSE`); `never.impossible`
  works. The message could say so.
- `cases` is a keyword, so a union's natural field name is taken (known;
  met again).
- The optimiser doesn't specialise a recursive function for a constant
  data argument (§4.1): the general fix for interpreters over
  descriptions, parsers over grammars, and `Args` over its option list.
- `==` is not derived for a record with a dependent proof field
  (`Weight`); known, and a `Described` instance would give one for free
  (`toData x == toData y`), with a proof from `thereAndBack`.

## 8. What I couldn't verify

- The universal-value design's round-trip theorem is not proved; §5.4
  rests on the typed proof carrying over.
- `data.sw` handles one recursive type with `SSelf`; mutual groups,
  parameters inside recursive types and containers other than `List` are
  designed (§5.1), not run.
- Speed was measured on one two-field record, in memory, on a loaded
  machine; no JSON text was parsed or printed.
- Web: the conclusions of "Optimizing Generics Is Easy!" (PEPM 2010) and
  any aeson statement comparing `Generic` with Template Haskell were not
  found; GHC ticket #11068 says efficient generic code "relies on the
  optimizer being able to completely remove the generic representation",
  which is not guaranteed
  ([ticket](https://mailman.haskell.org/archives/list/ghc-tickets@haskell.org/thread/UP5VTEZUHE3FWEV5ZKV3NA7FMVAVRH3M)).
  The two older universe papers' details come from search results, not
  the papers. That Lean's kernel checks derived instances is inferred from
  the handler calling `elabCommand`. Gleam's decoder action is v1.7 or
  v1.8 by different readings of its roadmap.
- The stage sizes are guesses from this session's experiments (both files
  written and proved inside the paper's 45 minutes) and from
  `derive_show.rs` being 627 lines.
