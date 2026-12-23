# Numbers in JSON

**Status:** a research paper for Matt's decision (SW-7636, Fable, 23
December 2026). It answers question 2 of
[deriving-from-shape.md](deriving-from-shape.md) §6. Nothing in the
compiler or std changed. The samples are in
[json-numbers/](json-numbers/) and check with today's compiler.

Labels: **[ran]** I ran it today; **[read]** I read the raw source or
spec text myself; **[src]** a helper agent read the library's source or
official docs, through a page summariser, and I did not re-read the
quotes; **[memory]** not confirmed from a source.

## 0. The half page

**The problem.** A `Nat` has no largest value, and JSON allows a number
of any length. But JavaScript, and most readers built on it, keep every
JSON number as a 64-bit float, which holds whole numbers exactly only up
to 2^53 − 1, which is 9007199254740991 (about 9 × 10^15). Above that
some digits are lost, with no error. A service that writes

```
{"id":9007199254740993,"grams":1200}
```

is writing valid JSON, and Node's `JSON.parse` reads the id as
9007199254740992: another parcel's id [ran]. Database row ids,
snowflake ids and nanosecond timestamps are all in that range. Matt's
rule for the mark is "Stitchwort should enforce that types marked as
serialisable to JSON are safe to do so". By that rule a plain `Nat` is
not safe: the type says "any size" and the format's readers don't.

**What others do.** Libraries for languages with big numbers (aeson,
Lean's `Nat`, Unison, Erlang, Clojure, circe) write all the digits and leave
the reader to cope. Systems built to be read by browsers write 64-bit
numbers as text: protobuf's JSON form, Google's APIs, Twitter's
`id_str`, Lean's own `UInt64`, Thoth.Json. Two libraries (upickle,
jsont) switch from a number to text at 2^53. The standard for
interoperable JSON (I-JSON, RFC 7493) says not to send whole numbers
beyond ±(2^53 − 1) and recommends text for them. Nobody found makes the
compiler ask; we can, because we already have a type for "fits".

**The recommendation: the type decides.** `Nat` and `Int` get no JSON
conversion of their own, so a marked type with a bare `grams: Nat` is
refused, and the error offers three fixes:

- `grams: SafeNat`: at most 2^53 − 1, always a JSON number, exact for
  every reader that keeps floats. This is what ids, grams and pence use.
- `@[json.text] trackingCode: Nat`: any size, in quotes.
- `@[json.digits] atoms: Nat`: any size, as a number; exact between our
  services and for readers that keep every digit, and the author has
  said so in the type.

A marked type with no `@[json.digits]` field then writes only numbers
every reader agrees on, and that is a theorem we can state (§4).

**Its cost.** `grams: Nat` in a marked record is an error on day one.
Reading is free: the decoder checks the bound and the program gets a
`SafeNat`. Writing costs one conversion for each number the program
computed, because arithmetic on `SafeNat` goes through `.value` and
comes back through a test (`SafeNat.ofNat`, an `Option`). §2 shows the
sample both ways; two small std additions (§5) take most of the sting
out.

## 1. What others do

"Big" below means a whole number above 2^53. "Who chooses" is where the
choice between a number and text is made.

### Functional languages

| Library | A big whole number is written as | Reading into a whole-number type | Who chooses |
|---|---|---|---|
| Haskell aeson [read](https://github.com/haskell/aeson/blob/master/src/Data/Aeson/Types/FromJSON.hs) (the exponent limit; the rest [src]) | digits, always (`Integer`, `Int64`, `Natural`) | `1.0` and `1e3` accepted, `1.5` refused; `Int` out of range refused, not wrapped; `Integer` refuses an exponent above 1024 ("to prevent maliciously large inputs to fill up the memory") | the type's instance |
| Haskell autodocodec [src](https://github.com/NorfairKing/autodocodec/blob/master/autodocodec/src/Autodocodec/Codec.hs) | digits, always | `Integer` limited to ±10^1024 unless `unsafeUnboundedIntegerCodec`; bounded types carry their bounds into the schema | the codec, so per field |
| Lean 4 `Lean.Json` [ran, 4.35.0] | `Nat` 2^70: digits. `UInt64`, `USize`: always text, even `"5"` ("because JavaScript cannot represent 64-bit numbers" [src](https://github.com/leanprover/lean4/blob/master/src/Lean/Data/Json/FromToJson/Basic.lean)) | `Nat`: `1e3` accepted, `1.0` and `1.5` refused, `-0` is 0, a string refused; `1e3000000` is expanded to a three-million-digit number (no guard). `UInt64`: only a string | the type's instance |
| OCaml Yojson [src](https://github.com/ocaml-community/yojson/blob/master/lib/read.mll) | `` `Intlit`` keeps the digits | too big for `int`: `` `Intlit`` or "Int overflow", by module | the module |
| ppx_deriving_yojson [src](https://github.com/ocaml-ppx/ppx_deriving_yojson/blob/master/README.md) | `int64`: digits; text with ``[@encoding `string]`` | `int64` from digits; with the attribute, only a string | an attribute on the field's type |
| OCaml jsont [read](https://github.com/dbuenzli/jsont/blob/main/src/jsont.mli) | `int64`: a number within ±(2^53 − 1), text outside (before 0.2.0 the range included ±2^53, which its docs call wrong) | a number or a string; the string may be hex, octal or binary | the codec (`int64`, `int64_as_string`) |
| Scala circe [src](https://github.com/circe/circe/blob/series/0.14.x/modules/core/shared/src/main/scala/io/circe/Decoder.scala); the digit limit [read](https://github.com/circe/circe/blob/series/0.14.x/modules/numbers/shared/src/main/scala/io/circe/numbers/BiggerDecimal.scala) | digits (`Long`, `BigInt`) | `10.0` accepted, `10.01` refused; a quoted number accepted; over 2^18 digits refused, counting the exponent without expanding it | the type's instance |
| Scala upickle [read](https://github.com/com-lihaoyi/upickle/blob/main/ujson/src/ujson/JsVisitor.scala) (writing; reading [src]) | `Long`: a number up to and including 2^53, text above; `BigInt`: always text | both forms; a fraction is cut off | the type; a global bundle can change it |
| F# Thoth.Json [src](https://github.com/thoth-org/Thoth.Json/blob/main/packages/Thoth.Json.Core/Encode.fs) | `int64`, `uint64`, `bigint`, `decimal`: always text | a number or a string | the encoder called |
| .NET System.Text.Json [src](https://learn.microsoft.com/en-us/dotnet/api/system.text.json.serialization.jsonnumberhandling) | a number; `WriteAsString` quotes | strict by default; `AllowReadingFromString` | global, or an attribute on a type or property |
| Elm [src](https://github.com/elm/json/blob/master/src/Elm/Kernel/Json.js) | the float's digits | any finite whole float: a big number arrives already rounded, no error | nobody |
| PureScript argonaut [src](https://github.com/purescript-contrib/purescript-argonaut-codecs/blob/main/src/Data/Argonaut/Decode/Decoders.purs) | `Int` is 32-bit; no big-number codec found | above 32 bits refused | the type |
| Gleam [src](https://github.com/gleam-lang/stdlib/blob/main/src/gleam/dynamic/decode.gleam) | on JavaScript, the float's digits | Erlang: `1.0` refused; JavaScript: any whole float, already rounded | nobody |
| Elixir Jason [src](https://github.com/michalmuskala/jason/blob/master/lib/decoder.ex) | digits [memory] | over 1024 digits refused; `1e3` is a float; float overflow is an error | a global setting |
| Erlang `json` [src](https://github.com/erlang/otp/blob/master/lib/stdlib/src/json.erl) | digits | any length; `1e3` is a float | per call |
| Clojure cheshire, data.json [src](https://github.com/clojure/data.json/blob/master/src/main/clojure/clojure/data/json.clj) | digits | promoted to a big integer | per call |
| Roc roc-json [src](https://github.com/lukewilliamboswell/roc-json/blob/main/package/Json.roc) | digits, `U128` included | a number token is at most 21 bytes | the type |
| Unison `@unison/json` 1.4.2 [read](https://share.unison-lang.org/@unison/json), through Share's API | a JSON number is kept as its text (`Number Text`); `Nat` and `Int` (64-bit there) are written as digits, `Number (Nat.toText n)` | `Decoder.nat` is `Text.toNat` on the text as written, so 9007199254740993 is exact. `1.0`, `1e3` and a number past 64 bits depend on `Text.toNat`, which I did not run; I expect "expected: Nat" for each | the decoder called |
| Idris 2 `Language.JSON` [read](https://github.com/idris-lang/Idris2/blob/main/libs/contrib/Language/JSON/Data.idr) | `JNumber Double`: every number is a float, written with `show` | through a float, so rounded above 2^53 | nobody |
| Rocq coq-json [src](https://github.com/liyishuai/coq-json/blob/master/theories/JSON.v) | a JSON number is a `Z` | not checked | |

Not read: Agda (nothing found), and the separate `idris2-json` package.

### For reference

| | What it does |
|---|---|
| RFC 8259 §6 [src](https://www.rfc-editor.org/rfc/rfc8259.txt) | any digits are valid; whole numbers within ±(2^53 − 1) "are interoperable in the sense that implementations will agree exactly on their numeric values" |
| I-JSON, RFC 7493 §2.2 [read](https://www.rfc-editor.org/rfc/rfc7493.txt) | "cannot expect a receiver to treat an integer whose absolute value is greater than 9007199254740991 ... as an exact value"; for exact larger numbers "it is RECOMMENDED to encode them in JSON string values" |
| protobuf's JSON form [read](https://protobuf.dev/programming-guides/json/) | 64-bit: "a decimal string. Either numbers or strings are accepted"; 32-bit: a number; `1.0` and `1e2` accepted for whole-number fields, `1.5` not |
| Google APIs [src](https://developers.google.com/discovery/v1/type-format) | "a 64-bit integer must be represented as a string" |
| Twitter/X [src](https://docs.x.com/fundamentals/x-ids) | v1.1 sent `id` and `id_str`, "always use `id_str`"; v2 ids are strings |
| Stripe [src](https://docs.stripe.com/api/charges/object) | money is a whole number of the smallest unit, at most 12 digits; ids are text |
| JavaScript [ran, Node 22] | reads 9007199254740993 as …992 and 2^70 as 1.1805916207174113e+21, silently; `1e400` is `Infinity`; `JSON.stringify` of a `bigint` throws. The reviver's new third argument gives the digits as written (`context.source`), so a careful reader can now recover them |
| Python [ran, 3.14], jq 1.8 [ran] | keep every digit; Python refuses a number over 4300 digits |
| Rust serde_json (ran in the earlier paper: `u128` as digits) [src](https://github.com/serde-rs/json/blob/master/src/de.rs) | `1.0` into `u64` is an error; into an untyped value, a number above 2^64 silently becomes a float unless `arbitrary_precision` |
| Go [src](https://pkg.go.dev/encoding/json) | a tag on the field, `json:",string"`, "sometimes used when communicating with JavaScript programs"; `1e3` or `1.0` into an `int` is an error |
| Kotlin [src](https://kotlinlang.org/api/kotlinx.serialization/kotlinx-serialization-core/kotlinx.serialization.builtins/-long-as-string-serializer/) | `LongAsStringSerializer`, chosen per field, for "JavaScript ones, where numbers can't be parsed correctly if they exceed `abs(2^53-1)`" |
| GraphQL [src](https://spec.graphql.org/October2021/) | `Int` is 32-bit; larger "should either use String or a custom-defined Scalar"; `ID` is a string |
| OpenAPI 3.1, JSON Schema [src](https://spec.openapis.org/oas/v3.1.0.html) | `format: int64` is still a JSON number, with no warning; JSON Schema counts `1.0` as an integer, OpenAPI's wording doesn't |

### What this says

- **Three camps.** Digits always (the big-number languages), text for
  anything 64-bit or bigger (everything designed with browsers in
  mind), and a switch at 2^53 (upickle, jsont).
- **Where there is a choice, it is per field** (Go's tag, Kotlin's
  serializer, .NET's attribute, ppx_deriving_yojson's attribute,
  jsont's and autodocodec's codecs). A global switch is the exception.
- **Nobody warns.** In every library found, an unbounded or 64-bit
  field goes out as digits unless its author already knew to ask.
  That is the draft recommendation's weakness, and it is everyone's.
  Lean comes nearest, by splitting on the type: `Nat` is digits,
  `UInt64` is text.
- **Reading whole numbers is unsettled**: `1.0` is accepted by aeson,
  circe, protobuf, Thoth and JSON Schema, and refused by Lean, serde,
  Go and Gleam on Erlang.
- **Huge exponents are a known attack.** aeson, autodocodec, circe and
  Jason each added a limit after the fact. Lean has none: a
  twelve-character `1e3000000` became a three-million-digit `Nat` in
  my probe [ran], and `1e1000000000` would ask for about 400 MB (not
  run).

## 2. The options

The example is a parcel with an id, a weight in grams, a price in
pence, a tracking code from a 64-bit source (9007199254740993), and
one honestly huge number, `atoms` (2^70, 1180591620717411303424).

| | What is written | Verdict |
|---|---|---|
| (a) digits always; `@[json.text]` to quote | `"trackingCode":9007199254740993` unless the author thought of it | no: silent, and the mark promises more than it checks |
| (b) quote above 2^53 automatically | `"id":41` today, `"id":"9007199254740993"` next year | no: a field's JSON type depends on its value, so no schema or typed client can describe it |
| (c) always text for `Nat` and `Int` | `"grams":"1200"` | no: exact, but every ordinary number is a string, against every API a caller has seen |
| (d) refuse at run time | digits, or an error above 2^53 | no: `Json.encode` can fail for every type, and it fails in production, on the first big value |
| (e) the type decides | `SafeNat` a number; `Nat` needs `text` or `digits` | **yes** |
| (f) (a) with a lint | as (a), plus a hint on unbounded fields | second choice: the same information as (e), but a hint can be left on, and the theorem in §4 needs "no warnings" as a condition |
| (g) a field passes if its record proves a bound | `Weight`'s `grams ≤ 30000` is enough | later, on top of (e): see §5 |
| (h) a limit at the edge: `@[json.max 30000] grams: Nat` | a number; refused on reading above the limit; an error on writing above it | the fallback if (e) costs too much: see "The day-one cost" below |

(a) and (e) on the sample, both checked:
[parcel-plain.sw](json-numbers/parcel-plain.sw) and
[parcel-safe.sw](json-numbers/parcel-safe.sw) [ran]. Under (a):

```
-- @[json]
type Parcel = { id: Nat, grams: Nat, pence: Nat, @[json.text] trackingCode: Nat, atoms: Nat }
```

writes `{"id":9007199254740993,…,"atoms":1180591620717411303424}` for
an id from a database, and Node reads the id as …992 and `atoms` as
`1.1805916207174113e+21` [ran]. Nothing told the author that `id`
needed what `trackingCode` got. Under (e):

```
-- @[json]
type Parcel = {
  id: SafeNat, grams: SafeNat, pence: SafeNat,
  @[json.text] trackingCode: Nat,
  @[json.digits] atoms: Nat
}
```

writes `{"id":41,"grams":1200,"pence":1250,"trackingCode":"9007199254740993","atoms":1180591620717411303424}`,
and an id of 9007199254740993 cannot be built at all.

### The day-one cost, side by side

A service function that adds up the grams of some parcels and answers
with the total. With `Nat`, as under (a), (f) or (h)
([total-nat.sw](json-numbers/total-nat.sw) [ran]):

```
type Parcel = { id: Nat, grams: Nat }
type Total = { parcels: Nat, grams: Nat }

def total (parcels: List Parcel): Total := { parcels = parcels.length, grams = parcels.sumBy .grams }
```

With `SafeNat`, as (e) asks
([total-safe.sw](json-numbers/total-safe.sw) [ran]):

```
type Parcel = { id: SafeNat, grams: SafeNat }
type Total = { parcels: SafeNat, grams: SafeNat }

def sendable (what: Text) (n: Nat): {Fail} SafeNat := (SafeNat.ofNat n).orFail "${what} is too large to send"

def total (parcels: List Parcel): {Fail} Total := {
  parcels = sendable "the number of parcels" parcels.length,
  grams = sendable "the total weight" (parcels.sumBy .grams.value)
}
```

That is the whole cost: `.value` where a number is used, a test where a
computed number goes out, and `{Fail}` on the function, which the
controller turns into an error response like any other failure. The
`Option` from `SafeNat.ofNat` is dealt with once, in a four-word helper
the author writes (or std gives). No bound on a list's total can be
proved, so here the test is honest: a total past 2^53 − 1 is refused,
not sent rounded (tested). It is still three more things to learn than
the `Nat` version, on the first day.

**Could the program keep `Nat` and state the bound only at the edge?**
That is option (h): `@[json.max 30000] grams: Nat`. Reading refuses a
larger number; the program computes on a plain `Nat`; writing checks
the limit. `total` stays exactly the `Nat` version. What it costs:

- On writing there is no proof, so a value over the limit is an error
  at run time, inside `Json.encode`, away from the line that computed
  it. That is option (d) again, but only for types whose author chose
  it, and with the limit visible in the type. `Json.encode` for those
  types can fail, so either every encode can fail, or there are two
  kinds of conversion (ones that can't fail and ones that can).
- After reading, the program holds a `Nat` and has forgotten the bound
  the decoder just checked. A proof field keeps it:
  `{ grams: Nat, ok: grams ≤ 30000 }` is already "a `Nat` with a limit
  at the edge", checked on reading, in today's language, and `SafeNat`
  is that record with the limit at 2^53 − 1.
- Law 1 gets a condition ("where encoding succeeds"); law 3 still
  holds, since nothing over the limit is ever written.

Verdict: not in the first version, because it makes encoding fallible
and says less than a proof field does. But it is better than (f): the
author is still made to choose, and an unsafe number is never sent. If
the side-by-side above looks too heavy, (h) as a fourth fix in the
error message is what I would add, before falling back to a hint.

### How (e) feels, honestly

From parcel-safe.sw, all checked [ran]:

- **Literals are fine.** `{ id = 41, grams = 1200 }` needs no proof and
  no conversion; a literal that is too big is a compile error.
- **Comparisons are fine.** `parcel.grams > 20000` works; `SafeNat` has
  `==` and an order.
- **Reading is fine.** A request type with `grams: SafeNat` decodes
  with the bound checked, and `Weight.parse request.grams.value` goes
  on as before.
- **Arithmetic is the cost.** `SafeNat` has none, on purpose: a sum of
  two can pass the bound. So a total is
  `parcels.sumBy .pence.value`, a `Nat`, and putting a computed number
  back is a test that can fail:
  `(SafeNat.ofNat (parcel.pence.value + 250)).orFail "the price is too large to send"`.
  That is option (d)'s failure, but in one named place the author can
  see, with their own message, instead of inside every `Json.encode`.
- **Proofs are about `.value`**, and the bound is a field to use:
  `parcel.grams.fits`.
- **A type that already proves a bound converts for free**, but by
  hand today: `Weight` (`grams ≤ 30000`) to `SafeNat` is one line with
  `Nat.leTrans` and `byComputing`.

The pattern this pushes towards is the one
[layered.sw](microservices/layered.sw) already has: domain types keep
`Nat` and their own invariants (`Weight`), and the marked types at the
edge (`BookRequest`, `ParcelView`) use `SafeNat`. The cost lands on
building a `ParcelView` from a domain value whose number is an
unbounded `Nat`, such as `pence`. The honest fixes are to bound it in
the domain ("a price is at most £10 million"), which is usually true
and worth saying, or to fail at the edge.

The risk is that `@[json.digits]` becomes what people type to make the
error go away. The error text (§5) puts `SafeNat` first and says what
`digits` gives up, and a reviewer can search for it.

## 3. Reading

Decided here; none of these needs Matt. Each can be loosened later
without breaking anything, and not tightened.

| Input | `SafeNat`, `SafeInt` | `@[json.digits]` | `@[json.text]` |
|---|---|---|---|
| `1200` | yes | yes | no: "expected a whole number in quotes" |
| `"1200"` | no: "expected a number" | no | yes |
| `1200.0`, `1.2e3` | yes: it is the whole number 1200 | no | no |
| `1200.5` | no: "expected a whole number" | no | no |
| `-0` | 0, as at the JS boundary | 0 | `"-0"` no |
| `9007199254740993` | no: "expected a whole number from 0 to 9007199254740991" | yes | yes, in quotes |
| `1e1000000000` | no, decided from the text | no | no |
| `01`, `+1`, `0x10`, `" 1"` | not JSON | not JSON | no: only what we write |

- **`1.0` for a bounded number: accepted.** A writer that keeps floats
  can't tell 1 from 1.0 (Python writes a float 1 as `1.0` [ran]), and the value is the
  whole number. The survey is split; protobuf and JSON Schema are on
  this side.
- **No exponent or fraction for an unbounded number.** JavaScript
  writes 10^21 as `1e+21` [ran], so an exponent on a number that big is
  evidence a float has already rounded it. Refusing it is also what
  makes `1e1000000000` harmless: a `digits` field never expands
  anything.
- **The parser never builds a number from an exponent.** `Json`'s
  number is kept as written: a whole number and a decimal exponent, as
  in Lean's `JsonNumber`, aeson's `Scientific` and circe. `1e1000000000`
  is the pair (1, 1000000000), a few bytes. The `SafeNat` reader
  compares the count of digits plus the exponent with 16 before
  computing anything.
- **One form per field.** A `text` field doesn't accept a bare number
  and a number field doesn't accept quotes, in the first version.
  Protobuf, circe and Thoth accept both; allowing it later breaks
  nothing.
- **No limit on digits in the codec.** Plain digits cost memory in
  proportion to the request, which the HTTP layer limits. A limit here
  would put a condition on the round-trip law. It does need `Text.toNat`
  not to be quadratic: reading 20,000 digits took 2 s and 80,000 took
  7 s in a rough probe that also built the text [ran], which is too
  slow to leave unmeasured (§7).

## 4. The laws

Three different theorems, and it matters which one a sentence claims.

1. **Read back by us.** `Json.decode (Json.encode x) = Ok x` for every
   value of every marked type, proved once from the description
   (deriving-from-shape.md §5.6). It holds under (a), (c), (e) and (f)
   with no condition. Under (b) it needs the reader to accept both
   forms; under (d) `encode` is partial, so it is stated only where
   encoding succeeds. Text fields and digit fields of any size are
   covered: we keep every digit.
2. **Read by a reader that keeps floats.** For every `n: SafeNat`,
   `Float.toInt (Float.ofNat n.value) = Some n.value`: the float
   nearest to n is n, so a reader that turns the digits into the
   nearest 64-bit float holds exactly n. This can be stated today:
   `Float.ofNat` and `Float.toInt` are in std, over its model of IEEE
   floats, and [doubles.sw](json-numbers/doubles.sw) checks it at
   2^53 − 1 and shows it failing at 2^53 + 1 [ran]. It is false for
   `Nat`, which is the whole point. It is not proved; it is a lemma
   about the float model for a later lane.
3. **The whole message.** Say a JSON value is *plain* when every
   number in it is whole and within ±(2^53 − 1). Then: *if no field of
   a marked type, or of the marked types inside it, says
   `@[json.digits]`, every value it encodes to is plain.* It follows
   from the description alone (each number is a `SafeNat`, a `SafeInt`
   or text), so it is proved once, like law 1. This is Matt's sentence
   as a theorem, and I-JSON's rule for numbers.

What none of them says: that the other system reads correctly. Law 2
assumes a reader that rounds decimal text to the nearest float, as
IEEE 754 and JavaScript specify. A reader with 32-bit integers
(GraphQL's `Int`, PureScript's `Int`) can still refuse or mangle a
`SafeNat` of 3 billion. The honest claim in the docs is: "a `SafeNat`
is exact for any reader that keeps at least a 64-bit float; nothing in
JSON can promise more".

## 5. The recommendation

**(e), the type decides**, with §3's reading rules.

Day one, the author of an ordinary service writes

```
@[json]
type BookRequest = { postcode: Text, grams: Nat }
```

and sees (the code and wording are mine, to be tuned):

```
[E-JSON-NUMBER] Error: a `Nat` can't go in a `@[json]` type as it is
   │
 2 │ type BookRequest = { postcode: Text, grams: Nat }
   │                                      ─────┬────
   │                                           ╰── a `Nat` has no largest value
   │
   │ Note: JSON allows a number of any size, but JavaScript and many other
   │ readers round whole numbers above 9007199254740991 (2^53 − 1) without
   │ an error. Say which you mean:
   │   `grams: SafeNat`             at most 2^53 − 1; a number every reader agrees on
   │   `@[json.text] grams: Nat`    any size, in quotes: "1200"
   │   `@[json.digits] grams: Nat`  any size, as a number; readers that keep
   │                                floats will round a big one
```

They change `Nat` to `SafeNat`, and the request decodes with the bound
checked. Today's compiler already refuses the field, with the general
message "no `Json.Codec` instance for `Nat`"
([parcel-refused.sw](json-numbers/parcel-refused.sw) [ran]); the work
is the message.

Details decided here:

- The two attributes apply to every `Nat` and `Int` inside the field's
  type (`List Nat`, `Option Int`). Neither is allowed on a `SafeNat`
  field, where it would do nothing.
- Outside a marked type, the two conversions are ordinary named values
  (`Json.digits`, `Json.text` in the samples) to pass explicitly;
  there is no instance for `Json.encode (n: Nat)` to find.
- `type ParcelId = new SafeNat` converts as a `SafeNat`.
- A `Map` key that is a `Nat` stays refused (deriving-from-shape.md
  §5.2); if it is added, a key is already text, so it is safe.
- Std additions that make (e) pleasant, as tickets: `SafeNat.ofBounded
  n (h: n ≤ k)` for a number with a known smaller bound (`Weight`), and
  checked arithmetic (`SafeNat.add`, giving an `Option`). Option (g),
  accepting a `Nat` field because the record's own proof bounds it, is
  the nicer end state for `Weight`; it needs the mark to find a proof,
  so it waits for real use.

**`Rat` and money.** Money stays a whole number of pence in a
`SafeNat`, as Stripe does; 2^53 − 1 pence is £90 trillion. `Rat` gets
no conversion in the first version: 1/3 has no finite decimal, and the
record `{ num, den }` is a form nobody else reads. Because the parser
keeps numbers as written (§3), a later `Decimal` type can read `12.50`
exactly, never through a float. Whether it is written as a number or
as text is the same question as here, and I-JSON gives the same
answer: text when a float can't hold it.

**`Float`.** "No `Float` in the first version" is still right, for the
reason given there (NaN and the infinities have no JSON form), and for
one more: law 1 for floats needs "the shortest digits that read back
the same", which is a real proof about `Float.toText`, opaque to the
checker today. The next step is the `SafeNat` move again: a record of
a `Float` and a proof that it is finite, written with the shortest
digits, `-0.0` kept. Lean's answer (the strings `"NaN"` and
`"Infinity"` [ran]) and serde's (`null`) both change the field's JSON
type by value, which is option (b)'s fault.

**What would change my mind.**

- If the first real services put `@[json.digits]` on most fields, the
  error is noise and (f), a hint, is the honest form.
- If `SafeNat` arithmetic proves painful even with the helpers, the
  fix is in `SafeNat` (or option (g)), not in dropping the check.
- If most of our JSON turns out to go between our own services, where
  every digit is kept, `digits` is the common case and a per-type
  default (`@[json digits]` on the type) would earn its keep.

## 6. Questions for Matt

1. **Should a bare `Nat` or `Int` in a `@[json]` type be an error?**
   *Recommend: yes*, option (e): the field is `SafeNat`, or says
   `@[json.text]` or `@[json.digits]`. It is the only option where the
   mark checks what it promises, and it gives the theorem in §4. The
   cost is that `grams: Nat` no longer just works and computed numbers
   need a conversion on the way out (§2, "The day-one cost"). The
   alternatives: also offer (h), a limit at the edge with a run-time
   error on writing, which keeps `Nat` in the program; or (f), accept
   the field, write the digits, and show a hint.
2. **Should finite floats be in the first version?** *Recommend: no,
   second.* Coordinates and ratings are common in real services, so
   this will be felt. But it needs a new std type and a proof about
   shortest digits, and adding it later breaks nothing. Say yes if the
   first target service needs a fraction.

## 7. Not verified, and findings

- Every [src] row was read by a helper agent through a page
  summariser. The quotes are short, but I did not re-read them. The
  six claims the recommendation leans on are now [read] from the raw
  files, and none was wrong: aeson's 1024 exponent limit on `Integer`,
  jsont's range, circe's 2^18 digits, upickle's `Long`, RFC 7493's
  sentence and protobuf's 64-bit strings. Marked [memory]: Jason
  writing big numbers as digits.
- Unison's `Text.toNat` on `1.0`, `1e3` and a number past 64 bits was
  not run. Agda was not read. Yojson's split between its
  `Safe` and `Basic` modules, circe's printer, System.Text.Json's
  reading of `1.0`, and Erlang's error for `1e400` were not confirmed.
- Lean's `1e1000000000` and aeson's exponent limit were not run (the
  first for memory, the second for the size of the Haskell toolchain).
- Law 2 is tested at two values, not proved. Law 3 is an argument, not
  a proof.
- Finding: `Text.toNat` on tens of thousands of digits takes seconds
  (20,000 digits about 2 s, 80,000 about 7 s, including building the
  text by appending). Worth measuring on its own before `Std.Json`
  reads untrusted numbers.
- Finding: `SafeNat` has no arithmetic helpers and no way in from a
  smaller proved bound (§5).
