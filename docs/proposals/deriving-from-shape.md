# Deriving code from a type's shape

**Status:** a design paper for Matt's decisions (SW-3382, Fable; D3614
put the idea on the backlog, D4165 asked for this paper as groundwork for
microservices). Revised on 23 December 2026 after his answers D4169 to
D4171: §0, §4.4, §5 and §6 are the design those answers give. Nothing in
the compiler or std changed. The experiments are in
[deriving-from-shape/](deriving-from-shape/) and check with today's
compiler.

**Read with [first-service.md](first-service.md)** (SW-7711, 23 Dec 2026),
which set the service papers side by side. Where they differed, the first
version takes one spelling; these are the orchestrator's choices for the first
version, easy to change, and not decisions of Matt's. Whether logging and
sign-in belong to the framework is undecided (D4181). In §5.5's code, read
`request.body` as `Bytes` and `Json.decode request.body` as `request.json
Booking`; `status: Nat` as http.md's `Status`; a response literal as
`Http.created value`; `throw` as std's `Throw.throw` (SW-7705).

Labels: **[run]** checked or run today with the release compiler;
**[read]** from this repository's code or docs; **[web]** from a page
fetched today (link beside it); **[guess]** an estimate with no measurement
behind it. Sizes are agent time: hours of lane work.

## 0. The page that stands alone

**The problem.** Turning a record into JSON, reading settings, reading a
database row, a command line's record form and a test generator are all
the same program: walk a type's constructors and fields, by name. Today
only the compiler can do that walk. It does it for `==`, `<`, printing and
`Finite` in 10,285 lines of Rust [read], and D3614 rightly refused to add a
library's own walk (`Args`) to that pile. So a service's author writes
every conversion by hand: `Parcel.toJson`, `Booking.fromJson`, four
`JObject [...]` literals and four field lists in
[microservices/layered.sw](microservices/layered.sw).

**What you'd write.** A mark on each type that goes into JSON, and one
call where the JSON is:

```
@[json]
type Booking = { postcode: Text, grams: Nat }

let booking: Booking := Json.decode request.body     -- Err "$.grams: expected a number"
{ status = 201, body = Json.encode booked }
```

The mark is a promise the compiler checks: every field of `Booking` can
itself go into JSON. It also tells a reader that this type is part of what
the service says to the outside, and must stay convertible. A type that
can't keep the promise is refused where it is marked:

```
[E-MARK-FIELD] Error: `Route` can't be marked `@[json]`: its field `handler` has no JSON form
  13 │ type Route = { path: Text, handler: Request → {Log} Response }
     │                            ── a function: there is no `Json.Codec (Request → {Log} Response)`
  Note: mark a type that holds only the data (here `path`), and convert to it
```

**The design in short.**

- *One mark for each format.* `@[json]` promises JSON; a database library's
  `@[row]` promises a row. They are different promises with different
  names for the fields, and a type carries the ones it means (Matt's
  leaning, 23 Dec 2026; §5.1).
- *A name in the JSON that differs from the field's* is written on the
  field: `@[json.name "tracking_id"] trackingId: Text` (D4171).
- *Libraries work from a description of the type* (D4169, no macros). For
  a marked type the compiler builds a plain value describing it (its
  constructors, field names, defaults) and a pair of functions to and from
  one universal value; `Json.encode` is ordinary library code over those.
  An unmarked type gets no description, so no library can walk it.
- *The check is ordinary instance search.* The mark asks for a `Json.Codec`
  instance for each field's type. Functions have none, so they are
  refused; `Nat`, `Text`, lists and other marked types have one. A sample
  shows today's compiler already refuses the function field this way
  ([marked-refused.sw](deriving-from-shape/marked-refused.sw)) [run].
- *A library outside std adds its own format* by declaring its mark and
  its field attributes in its own source (`attribute row derives
  Sql.Row`); the compiler knows the form, not the names. A misspelt mark
  or attribute is still an unknown-attribute error.

**Where this differs from the first version of this paper.** It
recommended converting every type with no mark. Matt's answer (D4170)
was the opposite: many types have no sensible JSON form, the mark
documents the type, and the compiler should enforce it. Everything below
is written to that.

**Its cost.** A line on each type that crosses the boundary (six in
`layered.sw`). Speed: the generic conversion is interpreted; a two-field
record's encode-and-decode costs 0.07 µs written by hand and 0.4 to 0.7 µs
through the description, 6 to 10 times more [run], tolerable against a
request that takes 7 µs before any JSON text is parsed. Build: about 26 to
42 agent hours in seven stages [guess], of which the first needs no
compiler change.

**Your decisions** (§6): how the mark is spelt; how numbers too big for
other systems are written.

## 1. What people want to write

### 1.1 A library's user

The types of `layered.sw`, and what each should be in JSON. A type that
goes into JSON is marked (§5.1); nothing else is written unless it wants
something unusual.

```
@[json] type UserId = new Text                          -- "ada": a new type is its contents
@[json] type Weight = { grams: Nat, ok: 0 < grams ∧ grams ≤ 30000 }
                                                        -- {"grams":1200}: the proof has no key,
                                                        -- and decoding 5000000 is refused
@[json] type Booking = { postcode: Text, grams: Nat }   -- {"postcode":"EH1 1AA","grams":1200}
@[json]
type ParcelError =                                      -- {"tag":"NoSuchParcel","id":7}
  | WeightRefused (grams: Nat)
  | CourierRefused (why: Text)
  | NoSuchParcel (id: ParcelId)
@[json] type Page (a: Type) = { items: List a, next: Option Nat }
                                                        -- {"items":[…]}: a missing Option is None
@[json] type Tree = | Leaf (weight: Nat) | Node (label: Text) (children: List Tree)
@[json] type Settings = { port: Nat := 8080, logLevel: Text := "info" }
                                                        -- {} decodes: missing fields take defaults
```

Renaming and tagging, where the JSON's names are already fixed by someone
else (the JS boundary has this today as `@[js.name]` and `@[js.tag]`
[read]):

```
@[json, json.tag "type"]
type Shape = | @[json.name "DOT"] Dot | Circle (@[json.name "center_x"] centerX: Nat)
```

Errors. A decoder that meets the wrong value says where (both run today in
the experiments); a marked type that can't be converted says which field
stops it (§5.2):

```
Err "$.children[0].weight: expected a number"
Err "$: missing field 'grams'"
Err "$.tag: no case 'Lost'"

[E-MARK-FIELD] Error: `Route` can't be marked `@[json]`: its field `handler` has no JSON form
```

### 1.2 A library's author

The author of `Std.Json`, `Config`, `Sql.Row` or `Args` wants to write a
total function over a type's constructors and fields, once, with no
compiler work, to prove a law about it once for all types, and to say
which types it can handle:

```
def Json.encode [auto codec: Json.Codec a] (x: a): Json
def Json.decode [auto codec: Json.Codec a] (json: Json): Result a Json.Error
theorem Json.decodeEncode ∀ [auto codec: Json.Codec a] (x: a): Json.decode (Json.encode x) = Ok x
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
spirit): the design of §5. For a type that asks, the compiler derives:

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
proved per copy. Worth having as an *escape* (§5.8), not as the mechanism.

## 4. How they compare

| | (a) universal value | (b) typed codes | (c) macros | (d) templates | (e) outside |
|---|---|---|---|---|---|
| Library author writes | total functions over `Shape`, `Data` | total functions over `Code` | a syntax generator | combinators | a generator tool |
| Recursive, nested types | yes [run] | no: `E-POSITIVITY` [run] | yes, with a measure each | no: the knot [run] | yes, with a measure each |
| Refined field checked | yes, in `fromData` | yes [run] | yes | yes | yes |
| Law proved once for all types | yes; needs "data fits shape" (§5.6) | yes, proved [run] | no: per instance | per combinator | no |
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
  instance" errors are instance search's; the mark turns them into an
  error at the type that names the field (§5.2).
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
A marked type's description is a constant a hover can print. The mark and
the names in the JSON are attributes, which both formatters already
print; the one new piece of syntax is a library's `attribute` declaration
(§5.1), which both must learn. With (c) each of these needs a design: where
"go to definition" of generated code goes, how a goal shows it, what the
formatter does with quotations, and what a generated definition's hash
depends on.

### 4.4 What other languages do about the mark [web]

Checked today against each project's own docs or source; "ran" means a
small probe was compiled, not a page read.

| | Marked? | A field that can't convert | Renaming | Same name twice | NaN, infinity | Big whole numbers |
|---|---|---|---|---|---|---|
| Rust serde | yes, `#[derive(Serialize)]` on each type [(docs)](https://serde.rs/derive.html) | compile error at the derive, the field labelled: ``the trait bound `fn() -> u32: serde::Serialize` is not satisfied`` (ran) | `#[serde(rename = "…")]` [(docs)](https://serde.rs/field-attrs.html); a misspelt one is ``unknown serde field attribute `abc` `` [(test)](https://github.com/serde-rs/serde/blob/master/test_suite/tests/ui/unknown-attribute/field.stderr) | not an error: writes `{"x":1,"x":2}` (ran); reading warns since [1.0.215](https://github.com/serde-rs/serde/releases/tag/v1.0.215) | written as `null` [(source)](https://github.com/serde-rs/json/blob/master/src/ser.rs) | all digits, as a number (ran, `u128`) |
| Swift `Codable` | yes, `: Codable` on each type [(docs)](https://developer.apple.com/documentation/foundation/encoding-and-decoding-custom-types) | compile error on the type, `does not conform to protocol 'Decodable'`, with a note on the property: `cannot automatically synthesize 'Decodable' because 'NonCodable' does not conform` [(test)](https://github.com/swiftlang/swift/blob/main/test/decl/protocol/special/coding/struct_codable_nonconforming_property.swift) | a `CodingKeys` enum inside the type | not checked here | encoding throws by default [(source)](https://github.com/swiftlang/swift-foundation/blob/main/Sources/FoundationEssentials/JSON/JSONEncoder.swift) | not checked here |
| Kotlin | yes, "Serializable classes have to be explicitly marked" [(docs)](https://github.com/Kotlin/kotlinx.serialization/blob/v1.8.0/docs/basic-serialization.md) | compile-time: "Serializer was not found for type 'X'. To use a context serializer as the fallback, explicitly annotate type or property with '@Contextual'" [(source)](https://github.com/JetBrains/kotlin/blob/master/plugins/kotlinx-serialization/kotlinx-serialization.k2/src/org/jetbrains/kotlinx/serialization/compiler/fir/checkers/KtDefaultErrorMessagesSerialization.kt) | `@SerialName` | a compile-time diagnostic, "duplicate serial name for property" (same file; error or warning not confirmed) | encoding throws unless `allowSpecialFloatingPointValues` [(source)](https://github.com/Kotlin/kotlinx.serialization/blob/master/formats/json/commonMain/src/kotlinx/serialization/json/internal/JsonExceptions.kt) | not checked here |
| Lean 4 | yes, `deriving ToJson` on each type | error at the `deriving` clause: `failed to synthesize instance of type class ToJson NoJ` (ran) | none found | not checked here | written as the strings `"NaN"`, `"Infinity"` [(source)](https://github.com/leanprover/lean4/blob/master/src/Lean/Data/Json/FromToJson/Basic.lean) | a `Nat` in full as a number (ran, 2^70); `UInt64` as a string, "because JavaScript cannot represent 64-bit numbers" (same file) |
| Go `encoding/json` | **no**: "Each exported struct field becomes a member of the object" [(source)](https://github.com/golang/go/blob/master/src/encoding/json/encode.go) | found only when the program runs: `json: unsupported type: func()` | a tag, `json:"name"` | not checked here | a run-time `UnsupportedValueError` | not checked here |

What this says for us:

- *The four with a mark all check it the way §5.2 does*: the mark asks
  for the format's instance for each field's type, and a missing one is a
  compile error. The one without a mark, Go, is the one that finds a
  function field only when the program runs.
- *Where the error points varies*, and the best of them (Swift, serde)
  name the type and the field. Lean's names only the missing instance.
  §5.2's message follows the better ones.
- *JSON's own rules*: RFC 8259 §6 says "Numeric values that cannot be
  represented in the grammar below (such as Infinity and NaN) are not
  permitted", and that whole numbers within ±(2^53 − 1) "are interoperable
  in the sense that implementations will agree exactly on their numeric
  values" [(RFC)](https://www.rfc-editor.org/rfc/rfc8259.txt). Nobody
  agrees what to do outside those: `null`, a string, or an error for NaN;
  digits or a string for big numbers (protobuf's JSON form writes every
  64-bit integer as a string [(docs)](https://protobuf.dev/programming-guides/json/)).
- *Keys that aren't text*: serde fails at run time with "key must be a
  string" (ran); Swift and Kotlin (with an option) fall back to an array
  of alternating keys and values. §5.2 refuses at compile time and points
  at a list of pairs.

## 5. The design

**Libraries work from a description of each type (option (a) with a
universal value; D4169), and a type gets a description only where it is
marked for a format (D4170).** (b) loses recursive types, which rules it
out however well it proves. (c), macros, is the only option that does
everything, but it is a second language inside the language, and nothing
in `layered.sw` needs it. If macros come later, `Shape` is the type a
macro would be given.

### 5.1 The mark

Three spellings, on a record, a union and a type with a parameter.

*A. An attribute named for the format* (recommended):

```
@[json]
type Booking = { postcode: Text, grams: Nat }

@[json]
type ParcelError =
  | WeightRefused (grams: Nat)
  | CourierRefused (why: Text)
  | NoSuchParcel (id: ParcelId)

@[json]
type Page (a: Type) = { items: List a, next: Option Nat }
```

*B. One attribute that names the library's interface:*

```
@[derive Json.Codec]
type Booking = { postcode: Text, grams: Nat }

@[derive Json.Codec]
type Page (a: Type) = { items: List a, next: Option Nat }
```

*C. A clause after the type:*

```
type Booking = { postcode: Text, grams: Nat } deriving Json.Codec

type ParcelError =
  | WeightRefused (grams: Nat)
  | CourierRefused (why: Text)
  | NoSuchParcel (id: ParcelId)
  deriving Json.Codec
```

A is the shortest, sits above the type where `@[js.unboxed]` already sits
[read], and gives the field attributes a matching name (`@[json.name]`).
Its cost is that a library must declare its mark (below). B needs no
declaration, but the field's attribute has nothing short to be called
(`@[name Json.Codec "tracking_id"]`), and the mark reads as an instruction
to the compiler, not a fact about the type. C is new syntax for both
formatters and their proofs, comes after the last constructor of a long
union where a reader may not see it, and still needs attributes for the
names. A fourth, a separate line `instance Booking.json: Json.Codec
Booking := derived`, can sit far from the type, so it documents nothing.

**One mark for each format.** Matt's leaning (23 Dec 2026): "separate
marks might make sense, it could be completely different convention on
wire to DB". One mark for every format ("this type is plain data") would
be one line fewer on a type used two ways, but it promises too much and
too little at once: a `Map Text Nat` is fine in JSON and has no column in
a row, and the two need different names for the same field. So each
format has its own mark and its own names, and a field may carry both:

```
@[json, row]
type Parcel = {
  @[json.name "trackingId", row.name "tracking_id"] tracking: Text,
  postcode: Text,
  grams: Nat
}
```

That keeps the door open. Often two types and a function between them
are better: when the stored record and the one shown outside hold
different facts, or will change at different times. `layered.sw` is that
case: a stored `Parcel` has an owner and a proved weight, and what a
caller sees is three plain facts, so §5.5 gives it a `ParcelView` and
marks only that. One type with two marks suits a record that really is
the same facts in both places, spelt differently.

**How a library adds a format.** The compiler does not know `json` or
`row`. A library declares its mark and its field attributes beside its
interface, and std's JSON does the same (the syntax is invented here):

```
--| Values of this type can be written as JSON and read back.
attribute json derives Json.Codec
--| The key (for a field) or the tag's value (for a constructor) in the JSON, instead of its own name.
attribute json.name (name: Text) on field, constructor
--| The key that says which constructor an object is, instead of "tag".
attribute json.tag (key: Text) on type
```

An attribute is usable where its library is imported. So the set of
attributes a file may use is still known before the file is checked, and a
misspelt one is still `E-ATTRIBUTE-UNKNOWN` with a suggestion, as today
[read]: `@[jsn]`, `@[json.nmae "x"]`. A field attribute on a type without
its mark (`@[json.name]` and no `@[json]`) is an error too: it would do
nothing. This is one piece of compiler work, done once; a new format
after it needs none.

**The description is built only where a mark asks.** The alternative is to
build one for every type and let the mark be only a checked promise. The
difference is what an unmarked type risks. With a description for every
type, any library function can walk any value: a helper that logs "whatever
it is given" prints a `Credentials` record's fields, and the mark on other
types did nothing to stop it. With descriptions only where marked, an
unmarked type cannot be walked by any such library, and a marked type that
holds it is refused. So: only where marked, and the description lives
inside the format's instance (§5.3), not in an instance of its own. Two
limits to say plainly. The mark is on the type, not the field: a marked
record with `password: Text` sends the password. The protection is a type
of its own, left unmarked (`type Password = new Text`), which no marked
type can then hold. And printing is derived for every type today (D3609),
so `"${credentials}"` in a log line shows the secret whatever this paper
decides; that is a separate question.

### 5.2 What the compiler checks

Short examples first. All of these are in a type marked `@[json]`:

```
postcode: Text                      -- fine: Text has a JSON form
items: List Booking                 -- fine if Booking is marked
handler: Request → Response         -- refused: a function
task: () → {IO} Nat                 -- refused: a function (what it may do makes no difference)
ok: 0 < grams ∧ grams ≤ 30000       -- fine: no key; checked again when read
sorted: ∀ (i: Nat) => …             -- refused: can't be checked when read
item: Type                          -- refused: a type is not a value at run time
counts: Map Text Nat                -- fine: an object
byId: Map ParcelId Parcel           -- refused: JSON keys are text; use List (ParcelId, Parcel)
ratio: Float                        -- refused in the first version (below)
at: Timestamp                       -- refused until Timestamp is marked or given a conversion
```

**The rule.** For a type marked `@[m]`, where the library said `attribute
m derives I`:

1. *Every data field's type needs an instance of `I`*, found by ordinary
   instance search. The library gives instances for the types it knows how
   to write (`Nat`, `Int`, `Text`, `Bool`, `List a` and `Option a` where
   `a` has one, `Map Text v`); a marked type has one; a function has none,
   whatever its abilities, because the library gives none.
2. *A proof field has no key.* It is fine if its proposition can be
   decided (it has a `Decidable` instance), because reading a value must
   check it again: a `Weight` of 5,000,000 g is refused when decoded. This
   is what the JS boundary does today [read]. One that can't be decided is
   refused.
3. *A field that is a type, and a type with an index* (a family such as
   `Vec n`), are refused: nothing of them exists at run time to write, and
   a reader couldn't choose them.
4. *A type with a parameter* gets an instance that asks for its
   parameter's: `Page a` can go into JSON when `a` can. Nothing is checked
   about `a` at the mark; `Json.encode (page: Page (Nat → Nat))` fails
   where it is written, with today's "no instance" error. A proved sample
   of this shape is `Page.shaped` in `codes.sw` [run].
5. *A recursive type* counts itself as marked while its fields are
   checked, so `Tree` with `children: List Tree` is fine. For types
   defined together, each must carry the mark, and the error names the one
   that doesn't.
6. *The names must differ* (§5.4).

**Who checks.** The library decides what is safe, by which instances
exist; the compiler asks for them, one per field, and words the error.
That is the least machinery I found: no new kind of check, and the same
arrangement as Rust's serde, Swift's `Codable`, Kotlin's `@Serializable`
and Lean's `deriving ToJson` (§4.4). Today's compiler already behaves this
way when the instance the mark would generate is written by hand
([marked.sw](deriving-from-shape/marked.sw) checks and its test passes;
[marked-refused.sw](deriving-from-shape/marked-refused.sw) is refused)
[run]:

```
[E-INSTANCE-NONE] Error: no `Marked.Json.Codec` instance for `Nat → Nat`
 41 │   { encode = r => JObject [("path", Json.encode r.path), ("handler", Json.encode r.handler)] }
    │                                                                      ── this needs `Json.Codec (Nat → Nat)`
1 error: in `Marked.Route.jsonCodec`
```

That message points into generated code a user never wrote. The mark's
own error points at the type and the field instead. The three shapes it
takes (wording designed here, not built):

```
[E-MARK-FIELD] Error: `Route` can't be marked `@[json]`: its field `handler` has no JSON form
    ╭─[ routes.sw:12:1 ]
 12 │ @[json]
    │ ───┬───
    │    ╰── marked here
 13 │ type Route = { path: Text, handler: Request → {Log} Response }
    │                            ───────────────┬────────────────
    │                                           ╰── a function: there is no `Json.Codec (Request → {Log} Response)`
────╯
  Note: mark a type that holds only the data (here `path`), and convert to it

[E-MARK-FIELD] Error: `Booked` can't be marked `@[json]`: its field `at` has no JSON form
 21 │ type Booked = { id: ParcelId, at: Timestamp }
    │                               ──────┬──────
    │                                     ╰── `Timestamp` (Std.Time) is not marked `@[json]`
  Note: if `Timestamp` is yours, mark it. If not, say how it converts, once:
        instance Timestamp.json: Json.Codec Timestamp := Json.Codec.via Timestamp.toText Timestamp.parse Timestamp.parseOwn
        or keep it out of `Booked` and convert to a type that holds text

[E-MARK-FIELD] Error: `Sorted` can't be marked `@[json]`: its field `inOrder` can't be checked when a value is read
 30 │ type Sorted = { items: List Nat, inOrder: ∀ (i j: Nat) => … }
    │                                  ─────────────┬────────────
    │                                               ╰── a proof with no `Decidable` instance
  Note: give the proposition a `Decidable` instance, or state it with a function that returns `Bool`
```

The first and third notes are the compiler's, the same for every format.
A note that only a library can write ("JSON has no NaN") waits for a
later, small addition: a line of help a library attaches to a type it
deliberately gives no instance [guess: 1 to 2 agent hours]. Until then
such a field gets the second message's first line and the library's docs.

**The cases one by one.**

- *`Map` with keys that aren't text.* JSON objects have text keys. The
  library gives `Json.Codec (Map k v)` only where `k` is `Text` or a new
  type over `Text` (the JS boundary's rule today [read]); for anything
  else the field is refused and the fix is `List (k, v)`, which is an
  array of pairs. Decided here; writing a `Nat` key as its digits can be
  added later without breaking anything.
- *`Float`.* JSON has no NaN and no infinities (§4.4), so a `Float` field
  can hold values that have no JSON form, and `Json.encode` would have to
  be able to fail for every type. The first version gives `Float` no
  instance, so the field is refused. A later version can add a type of
  finite floats, or a way to say "as null". Decided here because adding an
  instance later breaks nothing, and removing one would.
- *Big `Nat` and `Int`.* Our numbers have no largest value; many readers
  of JSON keep numbers as 64-bit floats and silently lose digits above
  2^53 (§4.4). It is question 2 in §6, worked through in
  [json-numbers.md](json-numbers.md).
- *A type whose fields are meant to be private.* I found no private
  fields in docs/syntax.md, so today this is by convention. A mark is
  written by the type's author, in its file, so nobody else can open a
  type up. But decoding builds a value from its fields without calling the
  author's checking constructor. An invariant written as a proof field is
  checked (rule 2); one kept only by convention is not. For those, don't
  mark the type: give it a conversion by hand.
- *A type from a library that its author didn't mark.* Refused as a
  field, with the second message. The user's ways out, in order of
  preference: a type of their own for what goes outside, with a
  conversion (`ParcelView`); or a hand-written instance for the library's
  type, where the rules for instances allow one.
- *A hand-written conversion standing in for the mark.* An instance of the
  format's interface written by hand satisfies rule 1 exactly as a mark
  does. It is given as a conversion to and from a type that already has
  one, with the proof that reading undoes writing: `Json.Codec.via
  Timestamp.toText Timestamp.parse Timestamp.parseOwn` ("a timestamp is
  its text in JSON"). Because the instance belongs to the format, the same
  type can be text in JSON and a number in a row. Free-form hand-written
  JSON for one type (an encoder that builds any `Json` it likes) is not
  offered in the first version: the once-proved round trip (§5.6) would
  not cover it.

### 5.3 The interface, and what the mark generates

```
--| Any value of a described type: which constructor, and its fields in declared order.
type Data = | DNat (number: Nat) | DInt (number: Int) | DText (text: Text) | DBool (bool: Bool)
  | DList (items: List Data) | DCase (index: Nat) (fields: List Data)

type Shape = | SNat | SInt | SText | SBool | SList (item: Shape) | SOption (item: Shape)
  | SUnion (name: Text) (alts: List Alt) | SRef (name: Text)      -- a type of the same group
type Alt = { tag: Text, fields: List Field }
type Field = { name: Text, shape: Shape, doc: Text, default: Option Data }

--| A type's description: what its data looks like, the way there, and the way back.
type Described (a: Type) = {
  shape: Shape,
  toData: a → Data,
  fromData: Data → Result a Text,                -- checks proof fields again, or refuses
  thereAndBack: ∀ (x: a) => fromData (toData x) = Ok x,
  fits: ∀ (x: a) => (toData x).Fits shape,
  sound: shape.Sound                             -- names differ; closed by computing
}

--| The promise that values of `a` can be written as JSON and read back.
interface Json.Codec (a: Type) = { described: Described a }

def Json.encode [auto codec: Json.Codec a] (x: a): Json :=
  Json.ofData codec.described.shape (codec.described.toData x)

def Json.decode [auto codec: Json.Codec a] (json: Json): Result a Json.Error :=
  (Json.toData codec.described.shape json).andThen (data => codec.described.fromData data |> .mapErr Json.Error.refused)
```

`Described` is an ordinary record type, not an interface: there is no
instance of it to find, so the only way to a type's description is
through a format's instance. For `@[json] type Booking` the compiler
checks the fields (§5.2), then generates source, which the kernel checks
as it checks derived `Show` today [read]: `Booking`'s description, built
from the descriptions inside its fields' `Json.Codec` instances and using
the `json.name` of each field, and `instance Booking.json: Json.Codec
Booking`. A second mark generates a second description with that format's
names. A `new` type has its contents' description. Nested and recursive
types get a helper for each container, as the built-in derivations do.
(`data.sw` is the hand-written model of the generated code for a
recursive type [run]. It uses a simpler `SSelf`; the real `Shape` names
its references.)

What the compiler asks of a library's interface is small: it has a field
holding a `Described a`. Details of that convention are implementation,
decided in stage 2.

`Config.read`, `Sql.Row.decode`, `Args.record` and `Gen.any` have the same
form as `Json.encode`, each with its own interface and mark, and need no
compiler work each.

### 5.4 The name in the JSON

```
@[json]
type Parcel = { @[json.name "tracking_id"] trackingId: Text, grams: Nat }
-- {"tracking_id":"PX-7","grams":1200}

@[json, json.tag "type"]
type Shape = | @[json.name "DOT"] Dot | Circle (@[json.name "center_x"] centerX: Nat)
-- {"type":"DOT"}   {"type":"Circle","center_x":3}
```

- *The spelling* is `@[json.name "…"]` on the field (D4171, with Matt's
  own suggestion for the name). It follows `@[js.name]`, which the JS
  boundary has in the same three places [read], and it follows §5.1: each
  format's names begin with its mark's name, so a row's is `@[row.name]`.
- *A union* is an object with a key saying which constructor it is:
  `"tag"` unless `@[json.tag]` gives another, with the constructor's name
  as its value unless `@[json.name]` on the constructor gives another.
- *Two fields with the same name in the JSON*, two constructors with the
  same tag value, or a field whose name is the tag's key: an error at the
  mark, naming both (`E-MARK-NAME-CLASH: fields `id` and `ident` of
  `Parcel` are both "id" in the JSON`), as the JS boundary's
  `E-JS-NAME-CLASH` is today [read]. This is not only tidiness: the
  round-trip proof in `codes.sw` fails exactly when two names clash [run].
  The check is the `sound` field of the description, which the compiler
  closes by computing; the message is the compiler's.
- *A misspelt attribute* (`@[json.nmae "x"]`) is `E-ATTRIBUTE-UNKNOWN`
  with a suggestion; `@[json.name]` with no `@[json]` on the type, or on
  a proof field (which has no key), is `E-ATTRIBUTE`, as for `js.name`
  today [read].
- *A whole convention* (every field in snake case) is not an attribute in
  the first version; write the names that differ. An attribute on the
  type (`@[json.names snakeCase]`) fits the same scheme later.

### 5.5 `layered.sw` with it

Gone: `Parcel.toJson`, `Booking.fromJson`, `Json.field`, `Json.asNat`,
`Json.asText`, `parcelTo` and every `JObject [...]` literal outside the
library; roughly 25 of the file's lines for 6 marks.

```
@[json]
type ParcelId = new Nat

@[json]
type Booking = { postcode: Text, grams: Nat }

@[json]
type Booked = { id: ParcelId, pence: Nat }

@[json]
type ParcelView = { postcode: Text, grams: Nat, pence: Nat }

@[json]
type ParcelError =
  | WeightRefused (grams: Nat)
  | CourierRefused (why: Text)
  | NoSuchParcel (id: ParcelId)

@[json]
type ApiError = { status: Nat, code: Text, message: Text, details: Json }

-- not marked: it holds its owner, and is what the service stores, not what it says
type Parcel = { owner: UserId, postcode: Text, weight: Weight, pence: Nat }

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

The marks now say which types are the service's outside: a reader sees
that `Parcel` and `UserId` are not among them, and `Json.encode parcel`
does not compile. `Json` itself has an instance from the library, which
is how `ApiError` holds free-form details. What stays by hand is the part
that is a decision, not plumbing: `Parcel.view` and the status and code
for each error. A bad body now answers `400 $.grams: expected a number`
instead of `expected a number`. (`let Ok x := … else why => …` is written
as I'd want it; today's `let … else` does not bind the other case.)

### 5.6 The round trip

```
--| Decoding undoes encoding, for every type with a JSON form.
theorem Json.decodeEncode ∀ [auto codec: Json.Codec a] (x: a): Json.decode (Json.encode x) = Ok x
```

No conditions for the caller: `sound` and `fits` are fields of the
description that the generated code proves. The library proves once that
`Json.toData shape (Json.ofData shape data) = Ok data` for sound shapes
and fitting data; `codes.sw` is that proof in the typed setting [run].
Two honest limits: it is the law for the JSON *value*, and a printer and
parser of JSON text need their own (that is `Std.Json`'s work, not this
paper's); and the other direction (`encode (decode json) = json`) is
false by design, since unknown fields are skipped and field order is
free.

**As built (SW-7721, 23 Dec 2026).** The library half is proved, in
`Json/RoundTrip.sw`; the generated half is not written, so the theorem
above still has two conditions for the caller:

```
theorem Json.toDataOfData ∀ (scope: Described.Scope) (shape: Described.Shape) (data: Described.Data)
    (fits: Json.fits scope shape data):
    Json.toData scope shape (Json.ofData scope shape data) = Ok data

theorem Json.decodeEncode ∀ [a: Type] [auto codec: Json.Codec a] (x: a)
    (fits: Json.fits Described.Scope.empty (Json.shapeOf a) (Json.dataOf x))
    (back: Json.valueOf (Json.dataOf x) = Ok x):
    Json.decode (Json.encode x) = Ok x
```

`Json.fits` is one test of shape and data together (there is no separate
`sound`). It asks, and nothing else:

| What `Json.fits` asks | Who guarantees it today |
|---|---|
| A record's or constructor's fields have different names | `@[json]` refuses a clash (`E-MARK-NAME-CLASH`) |
| A constructor is the first with its tag | `@[json]` refuses a clash |
| No field of a constructor is named as the union's tag key | `@[json]` refuses a clash |
| A `Bounded` number is within ±(2^53 − 1) | the types `SafeNat` and `SafeInt` |
| The data is laid out as the shape says (as many values as fields, a constructor the union has, a map's entries as key and value) | generated `toData`, by construction; not proved |
| Free-form JSON's data is what `Json.toAny` makes | proved, `Json.faithfulJson` |
| An option's value is not written as `null`: a reference under an option names a record or union | true of what `@[json]` writes (it refers only to the type itself, or to a record or union that holds it); not proved |
| `back`: `fromData (toData x) = Ok x` | nobody: a property of the generated functions |

Not asked: a map's keys need not differ (entries are read back in the
order written; `Map`'s own `fromData` is what merges them), and nothing
is asked of depth (the value codec has no fuel).

`Json.Faithful a codec` (`Json/Faithful.sw`) packs `fits` (in any scope)
and `back` for all of a type's values, so that a type's proof is made of
its fields': it is proved for `Text`, `Bool`, `SafeNat`, `SafeInt`, the
`Nat` and `Int` forms of any size, `Json`, and `List` and `Option` of a
faithful codec, and `Map` of one whose keys are read back from their text
(`Json.FaithfulKey`, SW-7817). `Json/Tests/RoundTrip.sw` proves
it by hand for a recursive union (`Tree`), 30 lines that a mark could
generate. Stage 4's remaining work is that generation.

**The text law, as built (SW-7807, 24 Dec 2026).** It is proved, in
`Json/ParseToText.sw` (strings in `Json/ReadString.sw`, numbers in
`Json/ReadNumber.sw`), with the two conditions it was stated with and no
other:

```
theorem Json.parseToText ∀ (json: Json) (apart: Json.keysApart json) (shallow: Json.depth json ≤ Json.maxDepth):
    Json.parse json.toText = Ok json
```

`Json.keysApart` says every object's keys are different, at any depth, and
`Json.depth` is how deeply arrays and objects nest. Both conditions are
needed: `{"a":null,"a":null}` is refused by the reader (a key a second
time), and 129 arrays inside one another are refused as too deep. Nothing
is asked of strings or numbers, which may have any count of digits since
SW-7828. `Json.parseWithinToText` is the same for a limit of the caller's
own.

For a type (`Json/Faithful.sw`):

```
theorem Json.Faithful.decodeEncodeText ∀ [a: Type] [auto codec: Json.Codec a]
    (faithful: Json.Faithful a codec) (x: a)
    (apart: Json.keysApart (Json.encode x)) (shallow: Json.depth (Json.encode x) ≤ Json.maxDepth):
    Json.decodeText (Json.encodeText x) = Ok x
```

**With no condition on the value (SW-7884, 24 Dec 2026).** Both conditions
are proved from the type's shape (`Json/FromShape.sw`), so for most types
the law asks nothing of the value:

```
theorem Json.Faithful.textReadBack ∀ [a: Type] [auto codec: Json.Codec a]
    (faithful: Json.Faithful a codec) (x: a) (mapless: Json.mapless [] (Json.shapeOf a))
    (keys: Json.shapeKeysApart (Json.shapeOf a)) (nests: Json.nestsWithin Json.maxDepth (Json.shapeOf a)):
    Json.decodeText (Json.encodeText x) = Ok x
```

The three checks are `byComputing` in a user's proof:

- `Json.mapless []`: no map is in the shape. A type may refer to itself.
- `Json.shapeKeysApart`: fields have different names, none is the union's
  tag key (both of which the mark refuses), and there is no free-form
  `Json`. A type may refer to itself.
- `Json.nestsWithin depth`: a list, a map, a record and a union each add one
  to the deepest thing in them, and an option adds nothing, but for an
  option of an option, which is written in an array and adds one. No depth
  is enough for a type that refers to itself or holds free-form `Json`.

A map's keys are data, not shape, and matter only for text: a JSON value
with a key twice is decoded, and its text is refused. So a type with a map
has a second notion, `Json.FaithfulAsText` (`Json/FaithfulAsText.sw`): a
`Json.Faithful`, and `keys`, that every map in a value's data has its keys
written as different texts. `Json.Faithful` stays as it was, and a codec
that writes one key twice still is faithful, only not as text
(`Json.Tests.twiceNotAsText`). The library's codecs each have both. A map's
second follows from `Json.FaithfulKey`, which the text and number keys
have, and which a program's own key type proves for itself (one field, that
a key is read back from its text) until that is a law of `Json.Key`
(SW-7832). A type with no map has the second from the first
(`Json.Faithful.asText`).

| The type | What proves it | What is left on the value |
|---|---|---|
| No map in it | `Json.Faithful.textReadBack`; `Json.textReadBack` from `decodeEncode` alone | nothing |
| Holds a map | `Json.FaithfulAsText.textReadBack` | nothing |
| Holds itself | `Json.FaithfulAsText.textReadBackShallow` | its JSON is within `Json.maxDepth` |
| Holds free-form `Json` | `Json.Faithful.decodeEncodeText` | both conditions |

`Json.IsFaithful a` states faithfulness for a marked type, whose codec has
no name to write. The lending desk proves it for its file
(`Desk.fileReadBack` in `docs/guide/examples/desk.sw`), with a dozen lines
for `Json.IsFaithful` that the mark could generate.

### 5.7 Keeping the promise

What the mark protects: the type can always be converted. Add a field
that holds a function, or a type nobody marked, and the file stops
compiling at the mark, with the field named. That is the "must be kept
serialisable" Matt asked for.

What it does not protect: *what the JSON looks like*. Renaming `grams` to
`weight` compiles, and every caller that sends `"grams"` now gets `missing
field 'weight'`. Removing a field, changing a field's type and renaming a
constructor break callers the same way. The compiler cannot know which
of these is a mistake.

A cheap guard is worth having, and it falls out of the description being
a value: a function that prints a marked type's JSON form as text, and a
one-line test that pins it.

```
test "Booking's JSON" := Json.outline [a := Booking] == "{postcode: Text, grams: Nat}"
```

Now a rename fails a test whose text says what the callers were promised,
and the change to the test shows up in review beside the rename. It is
about an hour of library work on top of stage 1 [guess], and optional for
the user. Recording the outlines in a file that a tool keeps up to date,
and deciding which changes are safe for old callers (a new field with a
default is; a removed one isn't), is a versioning system, and is not
designed here.

### 5.8 Built-ins, limits

- **Should `Show`, `DecEq`, `Ord`, `Finite` move onto descriptions? No.**
  `DecEq` and `Ord` carry laws stated about the type's own constructors
  that `==`, `auto` and the cost proofs compute with, and their speed
  matters; through `Data` both would get worse. They also stay derived
  for every type with no mark: comparing two values promises nothing to
  the outside. What should move is the next would-be built-in: `Args`'
  record form, and in time the JS boundary's conversion, which is this
  design with the walk in Rust.
- **What it can't do.** Make declarations (lenses, builders, typed query
  builders): that needs macros. Functions, indexed families and fields
  whose types depend on earlier data: no description. Generated test
  values for refined types: `Gen.any` would have to guess a `Weight`, so
  those want a hand-written generator. Speed within a factor of two of
  hand-written code, until the optimiser learns to specialise an
  interpreter for a constant description; where that matters before then,
  a `stitchwort` code action that writes the conversion out (option e) is
  the escape.

### 5.9 Stages

Sizes are guesses in agent hours. Over this repository's closed tasks the
median took a third of its estimate, so read them as upper ends.

| Stage | What | Agent hours [guess] | Shows |
|---|---|---|---|
| 1 | `Std.Described` (`Data`, `Shape`, the record) and `Std.Json`'s `Json.Codec`, `encode`, `decode` and `outline` over it; instances for std's types; instances for `layered.sw`'s types written by hand as the mark would generate them. No compiler change. | 4 to 6 | the end state's user code, with a hand-written instance where each mark will be |
| 2 | `attribute … derives …` declarations and the mark: the field checks and `E-MARK-FIELD`'s three messages; the generated description and instance for records, unions, parameters, new types, proof fields, recursion, nesting and defaults. Both formatters print the new declaration. `layered.sw` rewritten as §5.5. Guide and `docs/syntax.md`. | 8 to 12 | §5.1, §5.2, §5.5 |
| 3 | Field and constructor attributes declared by a library; `json.name`, `json.tag`; `E-MARK-NAME-CLASH`. | 2 to 3 | §5.4 |
| 4 | `Json.decodeEncode`, proved once (`Fits`, `Sound`, the generated `fits`). | 4 to 6 | the law |
| 5 | A second format with its own mark, outside `Std.Json`: a settings or environment reader, or `Args.record` (the A2 that D3614 dropped). One record carrying both marks. | 3 to 5 | that a format needs no compiler work, and that the description is not JSON-shaped |
| 6 | A library's own help line for a type it gives no instance (`Float`, a `Map` key). | 1 to 2 | the last of §5.2's messages |
| 7 | Speed, only if a service benchmark asks: paths built on the way out; specialising a recursive function for a constant data argument in `opt.rs`. | 4 to 8 | the factor against hand-written |

**What would tell us to stop.** After stage 1: if the hand-written
instances read worse than hand-written conversions, the interface is
wrong. After stage 2: if nested containers beyond `List` and `Option` (a
`Map Text Tree`) need a helper the compiler can't generate, or if building
a type's description from its fields' instances (instead of one fixed
description for each type) makes the generated proofs hard. After stage
4: if the law needs a condition a user must discharge. After stage 5: if
the second format needs things `Shape` can only carry as untyped strings.
Any of these is evidence for macros, and nothing built is wasted by it.

## 6. Questions that are Matt's

Already answered, and built into the above: descriptions, not macros
(D4169); only marked types convert, and the compiler enforces it (D4170);
a differing name is an attribute on the field (D4171); a mark for each
format (his leaning, 23 Dec 2026).

1. **How is the mark spelt?** *Recommend: `@[json]` above the type*, with
   `@[json.name "…"]` on a field, and libraries declaring their own marks
   (`attribute row derives Sql.Row`). Background: §5.1 shows three
   spellings side by side. `@[json]` is the shortest and matches
   `@[json.name]`; its cost is the small new `attribute` declaration, so
   that a library outside std can add a format and a misspelling is still
   caught. `@[derive Json.Codec]` needs no declaration but leaves the
   field's attribute without a good name. `deriving Json.Codec` after the
   type is new syntax in both formatters. This decides what stage 2
   builds.
2. **How are whole numbers too big for other systems written?** A `Nat`
   here can be any size. JSON allows any number of digits, but JavaScript
   and many other readers keep numbers as 64-bit floats and silently
   round above 2^53 (about 9 × 10^15), so an id of 9007199254740993
   arrives as …992. This question has its own paper,
   [json-numbers.md](json-numbers.md) (SW-7636), with a survey of what
   other languages do, and it replaces the draft answer that stood here
   ("always write the digits; `@[json.text]` on a field to quote it"),
   whose weakness was that nothing told the author which fields needed
   it. *Its recommendation: the type decides.* A bare `Nat` or `Int` in
   a marked type is refused; the field is a `SafeNat` (at most 2^53 − 1,
   always a JSON number), or says `@[json.text]` or `@[json.digits]`.
   This decides `Std.Json`'s number handling in stage 1.

## 7. Gaps worth tickets whatever is decided

- `List.lookup` has no lemmas in std (found, skipped past a prefix, absent);
  `codes.sw` proves three for its own `find` (`Json.findHere`,
  `Json.findSkip`).
- `let Ok x := e else …` cannot name the other case (§5.5).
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
  (`Weight`); known. A marked type's description could give one
  (`toData x == toData y`), with a proof from `thereAndBack`.

## 8. What I couldn't verify

- The mark is designed, not built. What ran is the check it rests on:
  with the instance written by hand as the mark would generate it,
  today's compiler accepts `Booking` and `Page a` and refuses a function
  field (`marked.sw`, `marked-refused.sw`). The `E-MARK-FIELD` and
  `E-MARK-NAME-CLASH` messages, the `attribute` declaration and its
  syntax are written here and nowhere else.
- Building a marked type's description from the descriptions inside its
  fields' instances (§5.3), so that each format can have its own names
  and its own hand-written conversions, was not tried in a sample;
  `codes.sw`'s `Page.shaped` does it for one parameter. If it proves
  awkward, the fallback is one description for each type, with formats
  differing only in names.
- Whether today's rules let a program write an instance for a library's
  type (§5.2, "a type from a library") was not looked up.
- I found no private fields in docs/syntax.md and did not search further.
- Web (§4.4): Swift's and Kotlin's handling of two fields with one name,
  and of big whole numbers, and Go's of both, were not checked. Whether
  Kotlin's duplicate-name diagnostic is an error or a warning was not
  confirmed. Kotlin's message is quoted from the current compiler source;
  older versions word it differently. The Rust and Lean rows marked "ran"
  are from probes compiled today (rustc with serde 1.0.230; Lean 4 from
  nixpkgs), not from documentation.

- The universal-value design's round-trip theorem is not proved; §5.6
  rests on the typed proof carrying over.
- `data.sw` handles one recursive type with `SSelf`; mutual groups,
  parameters inside recursive types and containers other than `List` are
  designed (§5.3), not run.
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

## 9. As built, stage 1 (SW-7668, 23 December 2026)

`Std.Described` (`crates/elab/src/std/Described/Described.sw`) and
`Std.Json` (`std/Json/`: `Json.sw` the value and its text, `Read.sw` the
reader, `Codec.sw` the conversions, `Tests/Codec.sw`), with no compiler
change. `examples/accept/json-quote-service.sw` has `layered.sw`'s types
and a quote service with instances written by hand where each mark will
be, and the same conversion written by hand for comparison.

**Differences from §5.3, and why.**

- `Shape` has a record of its own (`SRecord name fields`) beside `SUnion
  name tag alts`, so a record is an object with no tag; the union carries
  its tag key (§5.4's `json.tag`). It also has `SMap` (a map with text
  keys), `SAny` (a free-form value in the format's own terms, which is how
  `Json` itself has an instance), and `SNat`/`SInt` say how the number is
  written (`Bounded`, `Digits`, `Quoted`): D4176's three forms. `Field` has
  no `doc` yet.
- `SRef name` means the nearest enclosing record or union of that name.
  A generic type that holds itself at another parameter (`Tree Nat` inside
  `Tree Text`) needs names that include the arguments; stage 2 decides.
- `Described` has `shape`, `toData` and `fromData` only. The three proof
  fields (`thereAndBack`, `fits`, `sound`) are stage 4's, with the law;
  adding them changes every hand-written instance.
- `fromData`'s refusals (a proof field that doesn't hold) carry no path:
  the message is the problem alone. A `SafeNat`'s bound is checked by the
  JSON layer, with the path.
- `Json.Codec (Map k v)` asks for a `Json.Key k` instance (text has one):
  an instance can't be for `Map Text v`, only for `Map k v`.
- An option is `null` or the value, and a `None` field is left out. So
  that reading undoes writing for an option of an option (or of free-form
  JSON), `Some x` is there the one-item list `[x]` outside a record, and
  inside a record the field's own `None` is the missing key. Reading takes
  `null` for a missing optional field.
  A field with a default is the exception (review of SW-7692, finding 1):
  its missing key means the default, so its `None` is written `null`, and
  where its value could itself be `null` the field is written as an option
  outside a record, `null` or `[x]`.
- A default is in the shape as data, since a shape has no types to hold a
  value of the field's own (§3). A hand-written codec may write two values
  alike, and then the data is read back as the other one, so a missing key
  gave a value nobody wrote (SW-8449). So the mark computes whether each
  default is read back from its data as itself. If it can't see that it is,
  the shape holds `Described.leftOut` of the data, which no value has, and
  the generated `fromData` gives the declared default itself for it. A
  default that is read back is in the shape as before.
- `Json.outline Booking` takes the type as an ordinary argument.
- Paths have no `$`: `parcel.weight: expected a whole number, found "ten"`,
  and the problem alone for the outermost value.
- Numbers are as json-numbers.md §3 and §5; `Json.digits`, `Json.text`,
  `Json.intDigits` and `Json.intText` are named codecs, not instances.
- No instance for pairs yet (`List (k, v)` as an array of pairs).

**What the reader refuses beyond RFC 8259's grammar**, each for a reason
in the RFC: a key twice in one object (§4: behaviour "unpredictable";
RFC 7493 §2.3 forbids it), an escaped surrogate without its partner (§8.2;
RFC 7493 §2.1), a byte order mark (§8.1 lets a parser ignore one), and
nesting over 128 deep (§9 lets a parser limit it; `Json.parseWithin`
takes another limit). Sizes of texts, strings and numbers are not limited.

**The stop rule of §5.9.** A two-field record's instance is 15 lines
against 8 for the two hand-written functions, and it is in terms of
`DCase 0 […]` where the functions speak of `JObject` and field names. It
is written once per type by a generator, not read; what it buys is in the
library and not in the hand-written pair: paths in errors, skipped and
missing keys, options, the bound on numbers, and the outline. Whether that
passes the rule is a judgement for the stage 2 decision.

**Found on the way.** `let p <- e` in a library file is an internal error
(the loader's reference analysis misses `Monad`), so std's own code uses
`flatMap`; a user's instance may use it. `Described.Data`'s constructors
and the shapes need two import lines in every file with an instance, which
generated code would not.

## 10. As built, stage 2 (SW-7692, 23 December 2026)

`@[json]` on a type gives it its `Json.Codec`; `@[json.name "…"]`,
`@[json.tag "…"]`, `@[json.text]` and `@[json.digits]` go with it
(`docs/syntax.md`, "Attributes"; `examples/accept/json-marks.sw`). The
kernel is untouched.

**How.** The instance is written as source, by the elaborator, at its own
turn in the module's order (SW-7759; until then the parser added the
whole of it beside the type, from syntax alone). The parser knows nothing
of marks: it keeps each type that has attributes, with its source
(`Module::attributed`), and a parsed file is the file as written, for the
formatter and the fixes as for a check. When a module is checked, before
its declarations are collected, `marks::read`
(`crates/elab/src/marks.rs`) looks those attributes up in the table
`MARKS`, and for each marked type makes one placeholder, the instance's
signature without equations, which the module check keeps and places
after the type. A mark that can't be used (`E-MARK`: on an interface, on
a type with indices, a mark's attribute on a type without the mark) is
refused there, as an error of the check and not of the parse, so it never
stops `fmt`. The module orders the placeholder as the instance it stands for
(`instance_edges` in `crates/elab/src/module.rs`: after its type, after
the instances of the same interface for the types its type names, and
after every instance of another interface that can't need this one: one
that can, by naming the interface or by using a function that asks for it
at the type, waits for the mark's), and at its turn
`crates/elab/src/derive_mark.rs` reads the checked type: a field is a
proof by its sort, a data field whose type depends on another field is
refused, and each other data field is asked for its instance directly,
under the type's parameters, before anything is generated (the type that
has none is named by asking again for the types the field's type is
applied to). Then `marks::generate` writes the definitions and they are
checked as any definitions, with navigation told nothing. Where one of
these steps fails, the instance is still declared, as one with an error,
so that what converts the type waits for it and the error is given once. For
`@[json] type T (a: Type)` they are `T.%json%shape`, `T.%json%to`, `T.%json%from`, one description
per data field (`T.%json%field%NAME`, so that a type without a codec is
found there, at the field's own type), a pair of functions for each list
or option that holds `T` again, and `instance T.%instJson: [a: _] → [auto
…: Json.Codec a] → Json.Codec (T a)`. `%` keeps the names out of reach of
source.

*Types that hold each other* (SW-7759 stage 2) are generated for
together. Their placeholders name each other's types, so `join_marks` in
`module.rs` makes them one component of the module's order, unless the
way round goes by an instance written by hand. At its turn
`marked_instances` finds the groups that really hold each other in the
checked types (a proof or a default may name a type without holding it),
and `marks::generate` writes one group's functions to data as one group
of definitions, those back as another, and an instance each. How a field
holds a type of its group is read from the checked type (`marks::Held`),
so a file's own `List` isn't taken for the library's. Each definition is
checked in the file of the type it is for. A shape stands alone:
`T.%json%shape` has the shapes of the group's types it holds written out in
it, down to a type it is inside, which is a name (`SRef`). Each distinct
one is a definition (`T.%json%shape%U`: `T` inside `U`), so types that all
hold each other cost at most n · 2^(n−1) of them, not one for each way
round. A `new` type has no name in a shape, being its value, so a cycle
of `new` types only is refused.

Which attributes are marks is decided by the elaborator, from the table,
when a module's check starts and before its imports are resolved (stage
1's review, [SW-7759-stage-1.md](../reviews/SW-7759-stage-1.md), said what
had to move). A row is plain data: the mark's name, its interface, its
rename and tag attributes and its named codecs.

**What it leaves from the paper's stage 2 and 3.**

- *Libraries declare their own marks* (`attribute m derives I`, §5.1,
  D4171, D4175): not built. `marks.rs` has one table, `MARKS`, whose only
  row is JSON's (the mark's name, its interface, its rename and tag
  attributes, and which named codec `json.text` and `json.digits` mean for
  which type); nothing else in the compiler names JSON, except the five
  entries of the attribute registry and the wording of `E-MARK-FIELD`'s
  number note. A declaration form would fill a row of that table from
  source. It needs syntax, both formatters, and a rule for when a library
  file's marks are known: the table is read when a module's check starts,
  before its import lines are resolved, and an attribute would have to be
  looked up among the marks of what the file imports. That is why it is a
  stage of its own.
- *A proof field* is recognised by syntax: a field whose type mentions an
  earlier field. A proposition that mentions none (`ok: 1 = 1`) is taken
  for data and refused as having no codec.
- *Recursion*: a type may hold itself, with its own parameters, directly
  and through `List` and `Option`, nested as deep as written, and marked
  types may hold each other so. Through anything else (a pair, another
  marked type's parameter, a `Map`) it is refused (`E-MARK-FIELD`). §5.9's stop signal named exactly this; the helper for another
  container can't be generated from syntax, and wants the description of
  a container to be a function of its item's functions.
- *Names for recursive generic types* (stage 1's `SRef` finding): the
  bare type name, `SRef "Tree"`, resolved to the nearest enclosing shape
  of that name. That is right because a type may only hold itself with
  its own parameters: inside `Tree a`'s shape every `Tree` is `Tree a`,
  and a parameter's own shape is closed (its references resolve inside
  it). `Nest (List a)` inside `Nest a` is refused.
- *The path of a refusal*: `fromData` gives a `Described.Refusal`, a path
  and a problem, and what the mark generates says where it is as it
  reads (`Described.inField`, `Described.consItem`). A proof field's
  refusal is at the record it is a fact about:
  `parcels[1].weight: ``Weight`` needs 0 < grams.value ∧ grams.value ≤ 30000`.
- *`json.text` and `json.digits`* apply to a field whose type is written
  `Nat` or `Int` itself, not to `List Nat` or `Option Int`.
- *A default* that is worked out from another field (`end: SafeNat :=
  start`) is refused in words: a default is part of the shape, which no
  value is at hand for (SW-7747).
- *Order.* What a mark generates waits for the module's own instances of
  other interfaces, so a proof field may be decided by an instance
  declared below the type, and for instances of the format only where it
  names their type (`instance_edges`, SW-7747). Generating at the mark's
  own turn in the module's order, from the checked type, is the move
  [declaring-marks.md](declaring-marks.md) §3 describes; not built.
- *The law* (stage 4) and a second format (stage 5) are as planned.

## 11. Pilot: could the mark also prove that a value is read back? (SW-7806, 24 December 2026)

**The question.** `Json.Faithful.textReadBack` says that decoding the text
of a value gives the value, for a type with a proof of `Json.IsFaithful`.
The guide's lending desk writes that proof by hand for its two types, 16
lines (`Tool.faithful` and `Desk.faithful` in
`docs/guide/examples/desk.sw`). Could `@[json]` write it?

**The answer.** Yes, in one fixed form, for every kind of type a mark
takes. But not under every mark: the proofs cost about as much to check as
the rest of a marked type, and few programs ask for them. Nothing is built.

**The form.** For a type `T`, with a proof `p` for each field that is data:

- `whole` is `byComputing`.
- `fits` is a match on the constructors, each `rewrite p.fits scope field`
  for its fields.
- `back` is the same match with `rewrite p.back field`. At a proof field
  the rest goes inside `Decidable.elimEq _ _ _ _ (_ => …) (over => (over
  ok).impossible)`, since reading decides the fact again.
- A field whose law holds by computing (`Text`, `Bool`, a number in digits
  or in quotes) is left out: `rewrite` refuses a rule with nothing to do.
  A constructor with no field left is `byComputing`.
- `p` follows the field's type: the library's proof, `Json.faithfulList`,
  `Json.faithfulOption` or `Json.faithfulMap` of one, another marked
  type's, or an argument for a type parameter.
- A type that holds itself has, for each of its generated functions, a
  theorem that recurses as that function does, and those are its `fits`
  and `back`.

Written by hand in
[deriving-from-shape/readback.sw](deriving-from-shape/readback.sw) and
[readback-recursive.sw](deriving-from-shape/readback-recursive.sw), both of
which check. The times are the lowest of ten copies of each type on a busy
machine (load about 100), or of one run where it says so; "the type" is
its declaration and its `Json.Codec`, not the functions the mark
generates.

| Kind of type | Example | The form works | Its proof, ms | The type, ms |
|---|---|---|---|---|
| Record with a proof field | `Weight` | yes | 1.9 | 1.5 |
| Record: a renamed field, a default, an option, a held type | `Parcel` | yes | 6.3 | 2.7 |
| Record of a list | `Batch` | yes | 2.3 | 1.1 |
| Union, with its own tag and names | `Event` | yes | 7.9 | 1.2 |
| Enum | `Colour` | yes, all `byComputing` | 0.6 | 8.2 |
| New type | `ParcelId` | yes | 1.0 | 2.6 |
| Numbers in digits and in quotes | `Ledger` | yes, all `byComputing` | 1.6 | 7.2 |
| Defaults on options, an option of an option, free-form `Json` | `Defaults` | yes | 14.6 | 12.7 |
| Type parameter | `Page`, `Box` | yes, given the parameter's proof; a bare field of the parameter also needs `Json.resolveWhole` | 5.0, 4.7 | 9.8, 8.6 |
| A parameter that isn't a type, with a fact about it | `Bounded` | yes | 2.0 | 6.2 |
| Proof fields between others | `Middle` | yes, nested in field order | 15 (one run) | |
| Holds itself, in a list and an option | `Folder` | yes, for a copy of the generated functions | 85 (one run) | |
| Three that hold each other | `Block`, `Step`, `Steps` in `examples/accept/json-mark-group-by-hand.sw` | yes, for a copy of the generated functions, each type's | not timed | |
| Holds a type whose codec is by hand and has no proof | `Holder` | no: there is nothing to rewrite with | | |

Not tried: a list of lists of the type itself (`Shelf`), a map field, and
the form as the mark would generate it. A type that holds itself has
`textReadBackShallow`, which keeps one condition on the value, its depth.

**What it costs a program that never asks.** User CPU time of `check` with
the library from the cache, the lowest of five:

| Program | Without the proofs | With them | More |
|---|---|---|---|
| One type of two fields | 0.21 s | 0.25 s | 19% |
| The 11 types timed above | 0.26 s | 0.37 s | 42% |
| Ten copies of them, 110 types | 0.94 s | 1.56 s | 66% |
| One type, the library checked afresh (one run) | 6.96 s | 9.79 s | 41% |

The first and last rows are mostly the library: a program that converts to
JSON doesn't need `Json/Faithful.sw`, `Json/FaithfulAsText.sw` or what
they stand on, and with the proofs it would. That is far over the few per
cent that would have let this go under the existing mark.

**Where a held type has no proof.** The mark must go on working, so the
proof would have to be left out without a word, and so would that of every
type that holds this one. Who then asks for it sees what they see today:

```
[E-UNKNOWN-NAME] Error: no function `faithful` in `Plain`
```

It doesn't say which field is the cause, perhaps two types down. Under
every mark this can't be better than a note on that error. Where the proof
is asked for, it can be an error at the field.

**Recommendation: made only when asked for.** An attribute beside the
mark, say `@[json, json.faithful]`, declares `T.faithful: Json.IsFaithful
T` (for a type with parameters, given theirs).

- A program without it pays nothing.
- A field's type without a proof is an error at that field: "`odd` holds
  an `Odd`, which has no `Odd.faithful`: mark it `@[json.faithful]`, or
  prove it by hand".
- A proof by hand of that name and statement serves as a field's, so a
  codec by hand joins in.
- The desk's 16 lines become two attributes.

Its cost to build: a generator beside `marks::generate`, a new part after
`Part::From` in its order, and for a type that holds itself theorems for
each helper function. A second format would need its own form of the law,
so the attribute belongs to JSON's row of the table of marks.

**The alternative: under every mark.** Nothing to learn, and `T.faithful`
is always there when it can be. Against it are the times above, a proof
that is missing in silence, and a name, `faithful`, taken in every marked
type. It would be worth another look if the library's part were cheap to
load and the proof were checked only when something uses it.

**Question for Matt.** Is the attribute worth building, or do the 16 lines
stay as they are until a second program wants them? The orchestrator's to
number and put.
