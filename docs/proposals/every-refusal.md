# Every refusal at once

**Status:** 23 December 2026. A paper lane for SW-7793. Nothing in the
compiler or std changed.

How claims are marked: **[run]** run tonight with the compiler built from
`main` at `ff54c07f8d`, on the files in [every-refusal/](every-refusal/)
(`stitchwort run today.sw`, and so on; `stitchwort check law.sw`);
**[not run]** a sketch; **[read]** read in this repository; **[web]** read
tonight on the page cited, through a tool that summarises pages;
**[guess]** mine. **Proposal** is mine; **decided** is Matt's.

## 0. The page that stands alone

**The problem.** A client posts a quote request with three bad fields and
is told about the first. It mends that and is told about the second. A
service's settings at the start and a form behave the same way, because
reading a value stops at the first thing it can't accept.

**The change.** Nothing changes in what a handler's author writes. The
400 a body gets lists every problem found, each with its place, up to a
limit. In std that is one new function beside the JSON reader, which
walks the body a second time only when the first reading has refused it,
and one optional field on a type's description, which the `@[json]` mark
fills in so that a type's rules are each asked on their own. The reader
that is proved about is not touched.

**What it should do.** A body whose layout is wrong gets all its layout
problems in one answer; a body laid out rightly whose values break rules
gets all its broken rules in one answer. So two answers at most, where
today it is one for each mistake. Measured on the samples: two bad fields
give two problems, a nested body with four gives four **[run]**.

## 1. Today

`request.json T` and a route's `.body T` call `Json.decodeText`, and turn
its one `Json.Error` into `Http.refuse 400 "bad_body" error.message`
**[read: Http/Http.sw]**. `Json.decode` is two steps: `Json.toData` checks
the JSON against the type's shape and stops at the first mismatch, then
the description's `fromData` asks the type's rules and stops at the first
refusal **[read: Json/Codec.sw, Described/Described.sw]**.

`today.sw` **[run]**:

```
POST /quotes  {"postcode": 7, "grams": "heavy"}
{"code":"bad_body","message":"postcode: expected text, found 7"}

Span  {"start": 1500, "finish": 1450}        (both of its rules broken)
`Span` needs start.value < finish.value
```

A number over a `SafeNat`'s bound is found by the first step, with the
layout; proof fields and `Json.Codec.via` checks are the second step's
**[run]**.

## 2. What others do

- **Pydantic** gathers. Its `ValidationError` "will contain information
  about all the errors and how they happened"; each has `type` (a code),
  `loc` (the place, a list), `msg`, `input` **[web:
  pydantic.dev/docs/validation/latest/errors/errors/]**. A rule across
  fields is a model validator, which runs "after the whole model has been
  validated" **[web: …/concepts/validators/]**; the page doesn't say what
  happens to it when a field failed.
- **Zod** gathers: "Zod will execute all checks in sequence, even if one
  of them causes a validation error". A rule across fields is a
  refinement on the object, and "refinements don't run if any
  non-continuable issues have already been encountered": a field of the
  wrong type stops them, unless the author gives `when`. `path` puts the
  rule's error at a field **[web: zod.dev/api?id=refinements]**.
  `z.flattenError` gives a form `fieldErrors`, a map from field to
  messages **[web: zod.dev/error-formatting]**.
- **Haskell's `validation`** is the same idea as a type: "a data-type
  like Either but with an accumulating Applicative", errors joined by a
  `Semigroup`, and no `Monad`, since a later check that needs an earlier
  value can't also run when that value is missing **[web:
  hackage.haskell.org/package/validation, Data.Validation.Validation]**.

All three agree on the two things that matter here: independent checks
are all run, and a check that needs two values is asked only when both
were read.

## 3. The design

### 3.1 What the author writes, and what the client gets

The guide's service (`docs/guide/examples/quotes.sw`), before and after:

```
@[json]
type Ask = { postcode: Text, grams: SafeNat }

Route.on Post (Path.from "quotes" |> .body Ask) (ask => Http.ok (quote ask))
```

The program is the same. For `{"postcode": 7, "grams": "heavy"}`:

```
before  {"code":"bad_body","message":"postcode: expected text, found 7"}

after   {"code":"bad_body",
         "message":"postcode: expected text, found 7 (and 1 more)",
         "details":{"problems":[
           {"at":"postcode","problem":"expected text, found 7"},
           {"at":"grams","problem":"expected a whole number, found \"heavy\""}]}}
```

The problems' texts are `after.sw`'s **[run]**; the envelope around them
is a sketch **[not run]**. `message` stays one sentence a person can
read, the first problem; `details.problems` is for a program, a form
above all: `at` is the key to show the words beside. A rule's problem
also carries `rule`, the proof field's name, as service-words.md §2
proposes. When the limit cut the list short, `details.more` is `true`.

### 3.2 The smallest thing in std

**Layout: a second walk, beside the reader.** `Json.problems scope shape
json: List Json.Error` goes through a record's fields each on its own
and a list's items each on its own, and asks `Json.toData` about
everything else. `after.sw` has it in 25 lines and it gives, for a nested
body **[run]**:

```
ask.postcode: expected text, found 7
when.finish: expected a whole number, found "late"
stops[1]: missing field "postcode"
stops[1].grams: expected a whole number from 0 to 9007199254740991, found -1
```

So the generated codec does not need to gather, and its reader does not
need to go on after a bad field. The reader stays as it is and stays the
thing the laws are about.

**Rules: one optional field on a description.** `Described a` gains
`rules: Described.Data → List Described.Refusal`, with a default of none,
so a description written by hand is unchanged (`default.sw`: a record
with a defaulted function field, an old instance that leaves it out, and
the fallback below **[run]**). The mark writes it: for each proof field,
`if` the proposition holds then nothing, else the refusal with the
field's name; and for each data field of a marked type, that type's
`rules` under the field's name. Each rule is asked whether or not the
others held, so `Span` with both rules broken reports both (the two
texts, from a function written by hand as the mark would, are in
`after.sw` **[run]**; the mark's change is not built).

**A rule across two fields** needs no device of its own. `rules` takes
data that has already been laid out rightly, so every field a rule
mentions has been read. That is also why there are two answers and not
one: a `Span` whose `finish` is text has no number to compare with
`start`, so the layout problems are reported and the rules wait, as in
Zod. One answer for both would need data with holes in it, or a reader
written per format per type; I don't propose either.

**The function a server calls.**

```
def Json.decodeAll [auto codec: Json.Codec a] (json: Json) (most: Nat := 20): Result a (List Json.Error) :=
  match Json.decode json with
    | Ok value => Ok value
    | Err first => Err (the layout problems; if none, the rules' refusals; if none, [first])
```

`request.json` and `.body` call it and build the answer of §3.1.

**What is proved stays proved.** `Json.decode`, `Json.toData` and
`fromData` are not edited, so `Json.decodeEncode` and its lemmas stand as
they are. `decodeAll` agrees with `decode` whenever `decode` gives `Ok`,
by its first line, so the same law holds of it in one step, and a refusal
is never an empty list (`law.sw`, both theorems, with a stand-in for the
gatherer **[run]**). The gatherer is on the failure path only, so a
mistake in it can make a refusal say too little or too much; it cannot
make a bad body accepted or a good one refused. Two laws would close
that and are not needed first: the walk finds nothing exactly when
`toData` gives `Ok`, and `rules` finds nothing exactly when `fromData`
does **[guess: a day, like SW-7721's]**.

### 3.3 A handler's own refusals

The guide's `quote` refuses a weight, then a zone, each by
`Http.refuse`: the second is never asked when the first refuses. That is
the handler's choice of order, and often right (no zone lookup for a
parcel that can't be sent). Where the author wants both, one function in
`Std.Throw` is enough, `Throw.both first second: {Throw (List err)} (a,
b)`, which runs the second even when the first refused. `handler.sw`
**[run]**:

```
let (weight, rate) := together (() => both (() => one (() => weightOf ask)) (() => one (() => rateOf ask)))

{"code":"refused","message":"2 things are wrong","details":{"problems":[
  {"code":"weight_refused","message":"a parcel weighs between 1 g and 30 kg"},
  {"code":"no_delivery","message":"we don't deliver there"}]}}
```

It reads badly: three wrappers for two checks. *Proposal:* add
`Throw.both` and nothing else now; how several `ApiError`s become one is
part of what the framework does (D4181, not decided), and the better
answer for this handler is that `Weight` and a postcode's zone become
marked types with rules, so that §3.2 reports them with the body.

**Settings and forms.** `Config.read` in request-pipeline.md §4 already
answers `Result Config (List Text)`, gathered by hand. A settings reader
over a description would use the same `rules`, and a form reads
`details.problems` by `at`. Neither needs more than §3.2.

## 4. What it costs

- **A good body costs nothing more.** The second walk runs only after a
  refusal.
- **A bad body costs about one more reading**, and it is a stranger's, so
  the walk must stop at the limit, not gather everything and cut the list
  afterwards. `after.sw` cuts afterwards; the real one threads the count
  left. With that, the work is bounded by the body (1 MiB by default,
  `Http.Limits.body` **[read]**) and the answer by `most` problems, 20 by
  default **[guess at the number]**. Each problem quotes at most 40
  characters of the value (`Json.brief` **[read]**), though `brief`
  writes the whole value out before cutting it, which a list of 20
  problems makes 20 times worse than today: worth mending with it.
- **Depth** is bounded already: the parser refuses nesting past
  `Json.maxDepth` **[read]**.
- **Check time and hashes:** one more generated function per marked type
  **[guess: small; not measured]**.

## 5. Stages

1. `Json.problems`, `Json.decodeAll`, the 400's new body in
   `request.json` and `.body`, guide chapters 8 and 12, `docs/syntax.md`.
   Std only. **[guess: 40 minutes for a lane]**
2. `Described.rules`, written by the mark (`crates/syntax/src/marks.rs`),
   with `rule` in the refusal. Goes with service-words.md's `@[says]` if
   that is decided, since both add to `Described.Refusal`. **[guess: an
   hour]**
3. `Throw.both`. **[guess: 15 minutes]**
4. The two laws of §3.2, if wanted.

## 6. Questions that are Matt's

1. **Two answers at most, layout first and then rules: is that the end
   state?** [rec: yes] One answer for everything needs partly read data
   as a new kind of value, or a reader generated per format. Zod draws
   the line in the same place.
2. **The 400's body** is what clients will program against: `message` as
   the first problem with "(and N more)", `details.problems` as a list of
   `{at, problem, rule}`, `details.more` when cut short. [rec: as
   written]

Not asked: the limit's number, the functions' names and the stage order
are small enough to settle in review.

## 7. What I couldn't verify

- The mark's side of `rules` is described, not built: that a proof
  field's proposition can be asked on its own in generated source, with
  the earlier fields bound, is how the reader already works **[read:
  deriving-from-shape.md §10]**, but I didn't generate it.
- `after.sw`'s walk handles records, lists and plain values. Options,
  maps and unions go to `Json.toData` whole, so a union's fields report
  one problem; the real one follows `toData` case by case.
- That adding a defaulted field to `Described` leaves `Json/RoundTrip.sw`
  checking was not tried; no proof there names the new field **[guess]**.
- Pydantic's behaviour for a model validator after a failed field is not
  on the pages I read.
