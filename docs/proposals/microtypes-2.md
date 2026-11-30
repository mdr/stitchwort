# Proposal: microtypes, round 2 (ids and units that are easy to write)

**Status:** draft 1, 30 November 2026, for SW-5307 (D3825). Stage 1 (`new`) is built: see [As built (stage 1)](#as-built-stage-1-new) at the end.
It revisits [microtypes.md](microtypes.md) (October; D1064 to D1070, as built), SW-578 and
SW-3795. Written against commit `3fb8873e5`.

Claims about Stitchwort are **[run]** (tried with `target/release/stitchwort` on the probe
project in `microtypes-2/today`, outputs in `microtypes-2/errors-*.txt`) or **[checked]** (read in the
source or docs at that commit). Claims about other languages are **[verified]** (fetched
from the linked source while writing this), **[inferred]** (follows from a verified rule,
no sentence found saying it) or **[unverified]**. Code samples for other languages are
from their docs where marked "docs", and otherwise written to match them, not compiled.

## Contents

0. [Summary](#0-summary)
1. [What Matt asked for](#1-what-matt-asked-for)
2. [The friction today](#2-the-friction-today)
3. [How other languages do it](#3-how-other-languages-do-it)
4. [Options for Stitchwort](#4-options-for-stitchwort)
5. [Recommended end state](#5-recommended-end-state)
6. [Stages](#6-stages)
7. [Decisions for Matt](#7-decisions-for-matt)
8. [Sources](#8-sources)

## 0. Summary

Add a one-line way to declare a distinct type around one value, `type GuardId = new Nat`,
that is built and matched by its name (`GuardId 10`), prints as its value, costs nothing at
run time, and can't be mixed with a `Nat` or with another id. Add a clause for units,
`type Seconds = new Nat with arithmetic` (D3832), which gives the same thing plus the arithmetic that makes
sense for a unit: adding and subtracting seconds, scaling by a plain number, and dividing
seconds by seconds to get a plain number, with seconds times seconds an error. Both are a
one-field record underneath, so the kernel, hashes, the run-time unboxing and the JS
boundary work that October built all carry over unchanged. Today the same things cost a
record literal at every value (`{ value = 10 }`), a hand-written `Show`, and for arithmetic
about 15 lines of instance and law proofs per unit, with `-`, scaling and division not
available at all. Full dimensional analysis (`m/s`) is left out of the language: it already
works as a library for concrete units [run], and can be added later if a program wants it.

## 1. What Matt asked for

Two kinds of small type (30 Nov 2026):

- **Ids:** "a completely isolated type ... you're probably not doing arithmetic on. You're
  just passing it around, keys in maps, equality tests", over a number or over text ("a
  user ID or a customer ID. That often really is a UID or a string thing").
- **Units:** "you do want to do maths on them a little bit ... number of seconds ... not
  mix it up with minutes and seconds or feet and inches".

The October note answered a different question: how an id crosses to TypeScript and what it
costs at run time. It left the spelling as a one-field record and put off a declaration
form "until a real program finds the record spelling clumsy" (D1070). SW-578 (the app port:
`{ value = "x" }` at every id), SW-3795 (the same port: `Degrees` and `Km` have no
arithmetic) and AoC 2018 day 4 (`type GuardId = Nat`, a synonym, because the record was
too much trouble) are that program finding it clumsy, three times.

## 2. The friction today

### 2.1 What the repo does

Counts are from `grep` over `aoc/src` (76 day folders), `games/rogue/src` and `tools/`,
outside `Proofs/`, `Spec/` and `Tests/`; the patterns match names, so read them as rough.

| What | Count | Where |
|---|---|---|
| A synonym standing for an id (`type X = Nat`), no safety | 1 | 2018 day 4, `GuardId` |
| One-field records in all | 54 | 48 wrap a collection (`Report = { levels: List Nat }`), which is the domain-types rule (D2363) working |
| One-field records around a single number or text | 6 | `Computer`, `Cave`, `Ingredient`, `Allergen` (`name: Text`), `BoxId` (`letters: Text`), `Dice` (`seed: Nat`) |
| Record literals written for those six | 51 | `{ name = … }`, `{ letters = … }`, `{ seed = … }` |
| Bare `Nat`/`Int`/`Text` fields and parameters named like an id or a quantity (`id`, `seconds`, `time`, `distance`, `joltage`, `address`, `damage`, `weight`, `cost`) | in 19 files | `id: Nat` 8 times (2018 day 3 `Claim`, 2020 day 13 `Bus` and `Slot`, 2020 day 20 `Tile`, 2024 day 9 `File` and `Block`, `Common/Range`); `seconds: Nat` in 2024 day 14; `time: Nat` beside `id: Nat` in 2020 day 13 |
| Other bare measures, by field name | `width` 25, `count` 13, `depth` 10, `height` 9, `steps` 8, `level` 8 | mostly sizes and counters, where a distinct type would add little |

So the code wraps collections freely and single values rarely: 6 wrapped against at least
8 `id: Nat` left bare. The spelling is the likely reason, since the same authors wrote both.

One thing the AoC code shows that the brief's split doesn't: **a puzzle's "id" is often
used as a number at the end**. Day 4's answer is `guard * minute`, 2020 day 13's bus id is
also its period (`Nat.divides bus.id (time + bus.offset)`), 2024 day 9's checksum multiplies
file ids by positions. An isolated id therefore needs a cheap, visible way out
(`guard.value * minute`), not arithmetic of its own.

### 2.2 Before and after, in today's spelling

2018 day 4 as it is, and what making `GuardId` distinct would cost today:

```
type GuardId = Nat                                         -- today: a synonym
() => BeginsShift (Parse.text "Guard #"; Parse.nat()) |> …
Parse.fail "guard #${guard} slept from …"
guard * minute

type GuardId = { value: Nat }                              -- distinct, today's spelling
instance GuardId.instShow: Show GuardId := Show.fromText (g => "${g.value}")
() => BeginsShift { value = (Parse.text "Guard #"; Parse.nat()) } |> …
Parse.fail "guard #${guard} slept from …"                  -- needs the instance above
guard.value * minute
```

2020 day 13, where an id and two quantities are all `Nat`:

```
type Bus = { id: Nat, offset: Nat }
def Bus.departsAfter (bus: Bus) (time: Nat): Bool := Nat.divides bus.id (time + bus.offset)
```

Nothing stops `bus.offset` being passed as a `time`, or `time + bus.id`. With today's
records, `time + bus.offset` on a `Minutes` type needs the `Add` instance of §2.3.

2024 day 14: `def Space.positionAfter (space: Space) (seconds: Nat) (robot: Robot)`, called
with a literal `100`. A `Seconds` type today turns the call into
`positionAfter space { value = 100 } robot`.

### 2.3 What a `GuardId` and a `Seconds` cost today [run]

`microtypes-2/today/src/Probe/Works.sw` checks and its 9 tests pass. The id:

```
type GuardId = { value: Nat }
instance GuardId.instShow: Show GuardId := Show.fromText (g => "#${g.value}")
def ten: GuardId := { value = 10 }
def naps: Map GuardId Nat := Map.fromList [({ value = 10 }, 50), ({ value = 99 }, 30)]
test "map key" := naps.get { value = 99 } == Some 30
```

The unit needs an `Add` instance, and `Add` is a commutative monoid with its laws
[checked: `crates/elab/src/std/core/AddMul.sw:10`], so three theorems come first:

```
type Seconds = { value: Nat }
def Seconds.plus (a b: Seconds): Seconds := { value = a.value + b.value }
theorem Seconds.zeroPlus ∀ (x: Seconds): Seconds.plus { value = 0 } x = x := Seconds.ext _ _ byComputing
theorem Seconds.plusAssoc ∀ (x y z: Seconds): Seconds.plus (Seconds.plus x y) z = Seconds.plus x (Seconds.plus y z) :=
  Seconds.ext _ _ (Nat.addAssoc x.value y.value z.value)
theorem Seconds.plusComm ∀ (x y: Seconds): Seconds.plus x y = Seconds.plus y x :=
  Seconds.ext _ _ (Nat.addComm x.value y.value)
instance Seconds.instAdd: Add Seconds :=
  { zero = { value = 0 }, add = Seconds.plus, zeroAdd = Seconds.zeroPlus, assoc = Seconds.plusAssoc, comm = Seconds.plusComm }
```

After that `five + five`, `five < five + five`, `[five, five].sum` and `.sumBy` work.

What doesn't (`microtypes-2/today/src/Probe/Errors.sw`, `More.sw`; real messages, shortened):

| Wanted | Result today |
|---|---|
| `def e1: GuardId := 10`, `(10: GuardId)`, `lookup 10`, `[1, 2, 3]: List GuardId` | `E-TYPE-MISMATCH`: "expected `GuardId`, but this has type `Nat`. Note: a numeral can only be the prelude's `Nat` or `Int`" |
| `GuardId 10` | `E-NOT-A-FUNCTION`: "it's applied to an argument, but its type is `Type`" |
| `GuardId.mk 10` | `E-UNKNOWN-NAME`: "`GuardId` has no `mk`" |
| `let g := { value = 10 }` | `E-CANNOT-INFER`: "more than one record type has exactly these fields: `GuardId`, `BadgeId`, `Seconds`, `Minutes`" (every microtype uses `value`, so they all collide) |
| `five + 1` | `E-TYPE-MISMATCH`, with "for another type's zero or one, write `Add.zero` or `Mul.one`" |
| `five - five`, `five / 2` | "`-` gives a `Nat` or an `Int` ... but `Seconds` is expected here": there is no interface behind `-`, `/` or `%`, so no instance can add them [checked: `docs/syntax.md`, "Numbers"] |
| `five * 3` | "`*` gives a `Nat` or an `Int` ... there's no `Mul` instance for `Seconds`"; and `Mul` is `a → a → a` with a `one`, so an instance would be seconds times seconds, the wrong thing |
| `5.seconds` through `def Nat.seconds` | `E-STD-NAMESPACE`: a program can't add to `Nat` |
| `theorem ∀ (a b: Seconds): a + b = b + a := arithmetic` | `E-ARITHMETIC`: "this goal isn't linear arithmetic on `Nat` or `Int`" (it is `Seconds.ext _ _ (Nat.addComm …)`, or `Add.comm a b`) |
| `theorem ∀ (a b: Seconds) (h: a < b): a.value < b.value := h` | `E-TYPE-MISMATCH`: `h` has type `` Seconds.%compare a b = Less ``; `arithmetic` can't use it either |

The mix-ups the types exist for are caught, with good messages:

```
def e3: Bool := ten == badge
                ─┬─    ──┬──
                 ╰──────────── this comparison is on `GuardId` because of this
                         ╰──── expected `GuardId`, but this has type `BadgeId`

def e6: Seconds := five + twoMinutes
                          ╰── expected `Seconds`, but this has type `Minutes`
```

Proofs through the record are fine where the goal is about `.value`: `(a + b).value =
a.value + b.value` is `byComputing`, `a.value ≤ (a + b).value` is `arithmetic`, and
`{ value = g.value } = g` is `byComputing` (record eta) [run].

### 2.4 Two things that work today and the October note didn't use

**A data type with one constructor** gives the constructor spelling now [run]:

```
type RoomId = | Room (number: Nat)
def lobby: RoomId := Room 1
test "list" := [1, 2, 3].map Room == [Room 1, Room 2, Room 3]
test "key" := rooms.get (Room 2) == Some "vault"
test "show" := "${lobby}" == "Room 1"
```

with a generated `.number`, patterns (`| Room n => n`), and the same mix-up error. But it
is boxed at run time (unboxing is for records only [checked:
`crates/core/src/globals.rs:681`, `unboxed_field`: `if !self.record … return None`]),
`@[js.unboxed]` refuses it, it has no eta (`docs/syntax.md:19`), and the constructor can't
share the type's name: `type Feet = | Feet (n: Nat)` declares, but `Feet 6` is
`E-AMBIGUOUS` ("`Feet` is both a type and its constructor").

**An opaque definition as a type** is Scala's opaque type, nearly [run:
`microtypes-2/today/src/Probe/Opaque.sw`]: `opaque def Token: Type := Nat` is distinct from `Nat`
to the checker and the kernel, and `opaque def Token.of (n: Nat): Token unfolding Token :=
n` builds one. But it can have no instances (`E-INSTANCE-HEAD`: "an instance must be for a
type name"), so no `==`, no `Map` key, no `${…}`, and every proof about it needs
`unfolding` clauses.

## 3. How other languages do it

### 3.1 The table

| Language | An id over a number | Over text | A unit with arithmetic | Literal | In and out | Cost |
|---|---|---|---|---|---|---|
| Haskell | `newtype GuardId = GuardId Int deriving newtype (Eq, Ord)` | `newtype UserId = UserId Text`; with `IsString` and OverloadedStrings a `"u1"` is one | `newtype Seconds = Seconds Int deriving newtype (Eq, Ord, Num)` | `GuardId 10`; with `Num` derived, a bare `5` is a `Seconds` | constructor, pattern, `coerce` | none [verified] |
| Rust | `#[derive(PartialEq, Eq, PartialOrd, Ord, Hash, Clone, Copy, Debug)] struct GuardId(u64);` | `struct UserId(String);` | `impl Add for Seconds` by hand, or derive_more's `#[derive(Add, Sub, Mul)]` | `GuardId(10)` only | `GuardId(n)`, `.0` | none [verified] |
| F# | `type GuardId = GuardId of int` (`[<Struct>]` to unbox) | the same, or FSharp.UMX's `string<customerId>` | `[<Measure>] type s`, then `5<s>`, `3.1<m/s>` | `5<s>` | multiply or divide by `1<s>`; `float x` drops the unit | units: none, erased [verified] |
| Scala 3 | `opaque type GuardId = Int` with an `apply` in its companion | the same over `String` | extension methods by hand | none: `val l: Logarithm = 1.0` is an error [verified] | the companion's functions | none [verified] |
| Kotlin | `@JvmInline value class GuardId(val n: Int)` | the same over `String` | `operator fun plus` by hand; the library's `Duration` is the model | `GuardId(10)`; `5.seconds` by an extension property | constructor, `.n` | none, but boxed when used as a generic, an interface or nullable [verified] |
| TypeScript | `number & { __brand: "GuardId" }` | `string & { __brand: "UserId" }` | none: arithmetic on a brand gives `number` [inferred] | `10 as GuardId` | a cast | none |
| OCaml | a module with `type t = private int`, `of_int`, `to_int` | the same over `string` | functions in the module | `N.of_int 10` | `of_int`; `(x :> int)` out | none; `[@@unboxed]` for one-constructor types [verified] |
| Lean 4 | `structure GuardId where val : Nat deriving DecidableEq, Ord, Hashable, Repr` | the same over `String` | `instance : Add Seconds` by hand (no `Add` in the derivable list) | `⟨10⟩`, `GuardId.mk 10`; an `OfNat` instance makes `(5 : Seconds)` work | `.val` | none for a "trivial wrapper", under conditions [verified] |
| Idris 2 | `data GuardId = MkGuardId Nat` | the same | `Num` instance by hand | `fromInteger` and `FromString` allow literals | pattern | one constructor with one unerased argument is flagged a newtype [verified, compiler source only] |
| Go | `type GuardId int` | `type UserId string` | `type Seconds int`: all of `int`'s operators come with it | `var s Seconds = 5`: untyped constants convert | `Seconds(n)`, `int(s)` | none [inferred: same underlying type] |

Mix-up messages, where a source shows one: Scala's docs give `val d: Double = l // error:
found: Logarithm, required: Double` and ``l / l2 // error: `/` is not a member of
Logarithm``; Go's type checker formats `invalid operation: %s (mismatched types %s and
%s)`. For the others no documented wording was found.

### 3.2 What each teaches

**Haskell.** The newtype is a distinct type with no run-time cost: "These coercions may be
implemented without execution time overhead" (Haskell 2010 §4.2.3). `deriving newtype`
reuses the inner type's instance: "the implementation uses the same Num dictionary for
Dollars as for Int" (GHC guide; its example is `newtype Dollars = Dollars { getDollars ::
Int } deriving (Eq,Show,Num)`). Two consequences of deriving `Num`: a literal `5` becomes a
`Seconds` ("An integer literal represents the application of the function fromInteger",
§6.4.1), and `(*) :: a -> a -> a` makes seconds times seconds seconds [inferred from `Num`'s
method types]. DerivingVia derives "a class instance for a type by specifying another type
that is already an instance". Free conversion of containers (`coerce`) needs roles; the
guide's example of why is `Set`, whose parameter is nominal because two types may order
differently [verified for roles; `Data.Coerce`'s own page not fetched].

**Rust.** "There is no runtime performance penalty for using this pattern" (the Book).
The standard derives stop at `Debug`, `PartialEq`, `Eq`, `PartialOrd`, `Ord`, `Clone`,
`Copy`, `Hash`, `Default`; arithmetic is forwarded by hand or with the `derive_more` crate.
**derive_more made the choice this note has to make**: its `Add` is `Self + Self`, but its
`Mul` multiplies by a scalar, "It is not used to multiply two structs together", because
"one meter times one meter would be one square meter"; `#[mul(forward)]` opts in to `Self *
Self`. Real dimensional analysis is a library, `uom` ("automatic type-safe zero-cost
dimensional analysis"). The standing complaint is forwarding ("every operation that
involves the newtype needs to forward to the inner type", *Effective Rust*) [community,
from a search summary].

**F#.** The one language with units in the type checker. `[<Measure>] type cm`, then
`12.0<cm>`; derived units are inferred and can be named (`[<Measure>] type N = kg m /
s^2`, `55.0<miles/hour>`); functions can be generic in the unit (`float<'u>`); conversions
are constants with a ratio unit (`1000.0<g/kg>`); and "the units of measure are eliminated,
so the units are lost at run time". Measures go on numeric types only (floats, decimal,
signed and, since F# 6, unsigned integers); text ids need the FSharp.UMX library or a
single-case union ("Discriminated Unions are often used in domain-modeling for wrapping a
single type"). Complaints [community: F# for Fun and Profit]: "units of measure are not
part of the .NET type system", and generic code hits limits ("Non-zero constants cannot
have generic units").

**Scala 3.** An opaque alias is its underlying type inside one scope and a distinct type
outside: "within the scope, it is treated as a type alias, but this is opaque to the
outside world", "without any overhead". Operations are extension methods written by hand,
there are no literals, and `==` is "mapped after type checking to the (in-)equality
operator defined on the underlying type". Reported gotchas [community, not opened]: a
pattern match can't tell two opaque types over the same type apart, and can leak the
underlying type.

**Kotlin.** "At runtime, instances of the inline class will be represented using this
single property", but "inline classes are boxed whenever they are used as another type"
(a generic, an interface, a nullable). The library's `Duration` is itself a value class and
is the best worked example of unit arithmetic in the survey: `plus(other: Duration):
Duration`, `times(scale: Int): Duration`, `div(other: Duration): Double`, no
duration-times-duration, and `5.seconds` to write one [verified, kotlinlang.org API].

**TypeScript.** A brand is a phantom property and a cast: "we're just _telling_ TypeScript
that it's true" (official playground). Nothing is derived, and arithmetic falls back to
`number` [inferred from the archived 1.8 spec: "The result is always of the Number
primitive type"]. October's note covers brands against flavours.

**OCaml.** `type t = private int` in a signature: "The type N.t is incompatible with int",
but "the coercion (x :> int) is legal and returns the underlying integer". Getting out is
free and visible, getting in goes through the module's function. Good for ids; arithmetic
is whatever functions the module offers.

**Lean 4.** The closest relative, and it has no newtype feature: a one-field `structure`,
`deriving` for `DecidableEq`, `Ord`, `Hashable`, `Repr` and a few more (no `Add`), and
anonymous-constructor brackets `⟨10⟩` to build one. Literals are open: "The class OfNat α n
powers the numeric literal parser", so one instance makes `(5 : Seconds)` work. A type
synonym by `def` (not `abbrev`) keeps instances apart: "instances for a definition are not
automatically treated as instances for its unfolding unless it is reducible" [verified];
whether `deriving` can borrow the underlying type's instances through such a synonym was
not verified.

**Go.** The lightest spelling: `type Seconds int`. "A type definition creates a new,
distinct type with the same underlying type and operations as the given type", and mixing
is refused ("the operand types must be identical unless the operation involves shifts or
untyped constants"). Literals work because untyped constants convert. The price is that
every operator comes along, `Seconds * Seconds` included, and the library's own
`time.Duration` (`type Duration int64`) shows the damage: `time.Duration(n) * time.Second`
is the documented idiom, `5 * time.Second` passed to a function that multiplies by
`time.Second` again "waits for 1388888h 53m 20s", and a linter (`durationcheck`) exists to
catch it [verified].

**Idris 2, Agda.** Idris 2 optimises "one constructor with only one non-erased argument"
as a newtype [verified in `src/TTImp/ProcessData.idr`, not in the docs], and takes literals
through `fromInteger`/`FromString`. Agda was not checked. Neither has units; both can index
a quantity by its dimension, which §4 (c) tries in Stitchwort.

### 3.3 The spectrum for units

1. **Every operator of the base type** (Go; Haskell deriving `Num`). Cheapest to explain,
   and wrong for `*`: the product of two durations is a duration. Go's linter and
   derive_more's default are both reactions to it.
2. **A distinct type per unit, same-unit `+` and `-`, scaling by a plain number, a ratio
   of two gives a plain number, conversions are named functions** (derive_more's default,
   Kotlin's `Duration`). Catches seconds against minutes and feet against inches. Can't
   express `m/s`: speed is its own type with hand-written functions to and from.
3. **Dimensional analysis** (F# in the language; `uom` in Rust and uom-plugin in Haskell as
   libraries). `distance / time` is a speed with no declaration. Needs the checker to
   treat unit expressions as an abelian group (`m s` is `s m`, `m/m` is 1), and in F# stops
   at numeric types and at the run-time boundary.

Matt's examples (seconds against minutes, feet against inches) are all level 2.

## 4. Options for Stitchwort

Common ground for (a) to (c): everything below is a one-field record once elaborated, so
**the kernel doesn't change**, a value is stored as its field (D866), `.value`, `T.ext`,
record eta and `@[js.unboxed]` work as built, and hashes are those of a record declaration.

### (a) A declaration that is a one-field record underneath

```
type GuardId = new Nat
type UserId = new Text
```

means `type GuardId = { value: Nat }`, plus:

- **The type's name builds and matches one**: `GuardId 10`, `ids.map GuardId`,
  `| GuardId n => …`, `let GuardId n := g`. `{ value = 10 }` and `g.value` still work,
  since it is a record. In a type position the name is the type; applied to a value, or
  where a function is expected, it is the constructor. The checker already tells these
  positions apart: the `E-AMBIGUOUS` for `type Feet = | Feet (n: Nat)` says "where a type is
  written it means the type, and here a value is wanted" [run].
- **`${g}` prints the value** (`10`), and inside a container the source form
  (`[GuardId 10, GuardId 99]`). `Show` already has both: `toText` and `toSource`
  [checked: `docs/syntax.md`, "Interfaces"].
- **`==`, `<`, `Map` keys**: derived as for any record, but stated through the field, so
  `a < b` *is* `a.value < b.value` and `a == b` decides `a.value = b.value` (today a
  derived order is `` T.%compare a b = Less ``, which no tactic sees through, §2.3).
- **At the JS boundary** it crosses as its field, as `@[js.unboxed]` does today, where the
  field's type crosses; `export type GuardId = bigint`.

*Changes:* syntax (one form after `type … =`; both formatters, see §6), the elaborator (the
declaration, the name as a constructor in expressions and patterns, the `Show`, the
through-the-field `DecEq` and `Ord`), docs. No std change, no kernel change.
*Proofs:* a theorem about a `GuardId` is a theorem about its `.value`: `GuardId.ext` goes
one way, `.value` computes on `GuardId n`, eta holds. `Map` and `List` lemmas are already
generic in the key and element. With the order stated through the field, `h: a < b` is a
fact `arithmetic` can use.
*Hashes:* a record's. Whether `type T = new Nat` and `type T = { value: Nat }` hash the
same is a lane detail (the same if `new` adds only definitions beside the record).
*Variants of the spelling:* `newtype GuardId = Nat` (Haskell's word, a new top-level
keyword); or no declaration form at all, only "a one-field record's name is its
constructor", which fixes construction but leaves `Show`, the colliding `value` field in
`E-CANNOT-INFER`, and the reader having to recognise the idiom.

### (b) Arithmetic for a newtype

Three ways to say it:

- **(b1) A `deriving` list**: `type Seconds = new Nat deriving (Add, Sub, Scale)`. Familiar
  from Haskell, Rust and Lean. But Stitchwort has no `deriving` clause on purpose (the
  guide: "There's no `deriving` clause to write"), `Sub` and `Scale` don't exist as
  interfaces, and the user must know which set makes a sensible unit.
- **(b2) A clause for the bundle**: `type Seconds = new Nat with arithmetic` (D3832; drafted
  as a second word, `quantity Nat`). One line, nothing to
  choose, and it names Matt's second category.
- **(b3) A library helper per instance**: `instance Seconds.instAdd: Add Seconds := Add.via
  …`. No syntax, but one line per operation, and it can't reach `-`, `/` or scaling, which
  aren't interfaces.

What the bundle should contain, for `type Q = new B with arithmetic` with `B` one of `Nat`, `Int`,
`Float` (the app port's `Degrees` and `Km` are why `Float` is in):

| Written | Type | Meaning |
|---|---|---|
| `a + b`, `a - b` | `Q` | `Q (a.value + b.value)`; `-` is the base's (on `Nat` it stops at zero) |
| `k * a`, `a * k`, `a / k` | `Q` | scaling by a plain `B` |
| `a / b` | `B` | how many `b`s in `a`: a plain number |
| `a % b` | `Q` | what's left over |
| `-a` | `Q` | where `B` is `Int` or `Float` |
| `a * b` | error | "`Seconds` times `Seconds` isn't `Seconds`: multiply the numbers, `a.value * b.value`" |
| `a + 1`, `a + m` (`m: Minutes`) | error | as today, with "write `Seconds 1`" |
| `xs.sum`, `xs.sumBy f`, `Add.zero` | `Q` | an `Add Q` instance, its laws proved from `B`'s by `ext`, where `B` has `Add` (`Nat`, `Int`) |
| `==`, `<`, `Map` key, `${…}`, `Q 5`, `.value` | | as for `new` |

This is level 2 of §3.3, and the same table as Kotlin's `Duration` and derive_more's
defaults. **`Mul`** as the library has it (`a → a → a` with a `one`) is never derived for
a quantity: there is no "one second" that is neutral, and it is the Go mistake. A program
that truly wants `Q * Q : Q` (a ratio type, say) writes its own `Mul` instance on a `new`
type, as now.

*Changes:* syntax (the word), and the elaborator's arithmetic typing
(`crates/elab/src/numbers.rs`): today "an arithmetic expression … has one number type for
all its operands"; with a quantity, `*` and `/` take one operand at the base type. Each
operator elaborates to the base's operation on `.value`, wrapped, so terms are ordinary and
`byComputing` sees through them. The `Add` instance is generated with its three law proofs
(the 15 lines of §2.3).
*Proofs:* `(a + b).value = a.value + b.value` computes [run today]. For `arithmetic` (and
`omega`-style goals) the end state is that it treats a quantity over `Nat` or `Int` as its
number: `a.value` is the atom for `a`, an equation `a = b` between quantities is `a.value =
b.value` (by `ext`, both directions), `<` and `≤` are the base's (by (a)'s order), and `+`,
`-`, scaling are the linear operations they compute to. Then `∀ (a b: Seconds): a + b = b
+ a` and `a < b → a + c < b + c` are `arithmetic`, and every `Nat` lemma applies to
`.value`s directly. That is a preprocessing step in the tactic, producing ordinary proof
terms.
*JS:* nothing beyond (a).

### (c) Units of measure

- **Light** is (b): a type per unit, conversions as named functions
  (`def Minutes.toSeconds (m: Minutes): Seconds := Seconds (m.value * 60)`).
- **Full** is F#'s: `m/s` inferred. In the language it needs unit expressions and
  abelian-group unification in the unifier, a core change for which nothing in the repo
  has asked.
- **Full, as a library**, works today for concrete units [run:
  `microtypes-2/today/src/Probe/Dims.sw`]: index the quantity by its dimension and let the
  checker compute it.

  ```
  type Dim = { length: Int, time: Int }
  type Quantity (d: Dim) = { value: Int }
  def Quantity.per [d e: Dim] (a: Quantity d) (b: Quantity e): Quantity (d.minus e) := …
  def speed: Speed := distance.per duration
  def back: Metres := speed.times duration        -- (m/s) * s computes to m
  def e22: Metres := distance.plus duration       -- expected `Quantity metre`, but this has type `Seconds`
  ```

  Its limit is code generic in the dimension: `b.times a` where `Quantity (d.plus e)` is
  expected fails ("expected `Quantity (d.plus e)`, but this has type `Quantity (e.plus
  d)`"), because `d + e = e + d` is a theorem, not a computation. Operators would need (b)'s
  typing extended to an indexed type. A `Std.Units` built this way is a later, separate
  piece, worth doing when a program (a physics puzzle, the app port's distances) asks.

### (d) Opaque or abstract types as the isolation mechanism

`opaque type GuardId = Nat`: the type is `Nat` inside its namespace and a distinct type
outside. Stitchwort has the kernel half of this already (§2.4: an `opaque def` of a type is
distinct everywhere, enforced by the kernel, so October's worry about two notions of
equality doesn't arise that way). What's missing is everything a user touches: no
instances can attach to it, so no `==`, order, `Map` key or printing; construction and
every proof need `unfolding`; and "which of `Nat`'s operations does it keep" has no
answer between none (then (a) is simpler) and all (then it is Go's defined type, with
`Seconds * Seconds`). Scala and OCaml users write the operations out by hand for the same
reason. It would also be a second, unrelated mechanism beside records for the same job.
Not recommended; (a) gives the isolation with the pieces already built.

### What a newcomer would find natural

Seven of the ten languages surveyed (Haskell, Rust, F#'s unions, Scala, Kotlin, Idris, Go)
build a wrapped value as a name applied to the value (`GuardId 10`, `GuardId(10)`,
`Seconds(n)`); none makes a record literal the usual way. Reading
`type GuardId = new Nat` beside `type Grid = List (List Nat)` shows the one difference
that matters (a new type, not another name) in one word. For units, people coming from
Go, Kotlin or Python expect `a + b` and `a * 3` to work and are not surprised that
`seconds * seconds` doesn't; F#'s `5<s>` is admired but is a notation to learn.

## 5. Recommended end state

```
type GuardId = new Nat
type UserId = new Text
type Seconds = new Nat with arithmetic
type Minutes = new Nat with arithmetic

def Minutes.toSeconds (m: Minutes): Seconds := Seconds (m.value * 60)

type Nap = { guard: GuardId, asleep: Minutes, awake: Minutes }

def Nap.length (nap: Nap): Minutes := nap.awake - nap.asleep
def answer (guard: GuardId) (minute: Minutes): Nat := guard.value * minute.value

test "ids" := GuardId 10 == GuardId 10 ∧ "guard #${GuardId 10}" == "guard #10"
test "units" := Seconds 5 + Seconds 5 == Seconds 10 ∧ Seconds 90 / Seconds 60 == 1 ∧ 2 * Seconds 5 == Seconds 10
-- GuardId 10 == UserId "u1"     E-TYPE-MISMATCH
-- Seconds 5 + Minutes 1         E-TYPE-MISMATCH
-- Seconds 5 * Seconds 5         error, pointing at .value
-- lookup 10                     E-TYPE-MISMATCH: write `GuardId 10`
```

1. **`type T = new B`** as in (a): a one-field record with the name as its constructor and
   pattern, `Show` that prints the value, equality and order stated through the field,
   stored and exported as the field. Type parameters are allowed (`type Id (tag: Type) = new
   Nat` gives one generic id type; in its record form today, `Id Guard` against `Id Badge` is
   already an `E-TYPE-MISMATCH` [run]).
2. **`type Q = new B with arithmetic`** as in (b2), for `Nat`, `Int` and `Float`: everything `new`
   gives, plus the operator table of (b).
3. **No bare literals**: `GuardId 10`, `Seconds 5`, `UserId "u1"`. A numeral where an id is
   expected stays an error, with a note naming the constructor. For ids this is the point
   (`lookup 10` shouldn't compile); for units `a + 1` is ambiguous to a reader. Haskell and
   Go allow it and both have the bugs to show for it (§3.2).
4. **`arithmetic` reads quantities and ids over numbers as their numbers**, so proofs
   about them reuse `Nat`'s and `Int`'s facts without `ext` by hand.
5. **Invariants stay with records**: `type Email = { value: Text, valid: … }` as today. A
   `new` type with a condition can come later if wanted.
6. **No `coerce`** (D1069 stands), **no dimensional analysis in the language** ((c)).

SW-578's first half (a record literal at every id) is answered by 1 and 3; its second half
(brackets around a record literal as a constructor's argument) is a separate parser
question, less pressing once ids aren't record literals. SW-3795 is answered by 2.

## 6. Stages

| Stage | What | Model | Notes |
|---|---|---|---|
| 1. `new` | The declaration; the name as constructor and pattern; `Show`; through-the-field `DecEq` and `Ord`; the boundary default; the numeral note ("write `GuardId 10`"); guide, `docs/syntax.md`, a tour page; examples and rejects | Opus (syntax and core elaboration, D2506) | Then the six scalar records and 2018 day 4 can adopt it (the AoC 2018 session owns its days) |
| 2. Proofs | `arithmetic` treats `new` types, with or without `with arithmetic`, over `Nat`/`Int` as their numbers (atoms, equations by `ext`, the order) | Opus | Can start once stage 1's order is in; no syntax |
| 3. `with arithmetic` | The clause; operator typing in `numbers.rs`; the generated `Add` instance and laws; the `Q * Q` message; docs | Opus | SW-3795 closes here |
| 4. Later, on demand | `Std.Units`: dimension-indexed quantities as a library ((c)) | Sonnet, after a short design | Only if a program asks |

Stages 1 and 3 add grammar, so the formatters rule applies (Matt, 20 Nov): the Rust
formatter prints the new forms, and `tools/fmt` either reads and prints them identically
with its proofs extended, or refuses them. Which of those is slice scope, Matt's (D3688),
and is the last question below. Derived-instance terms for one-field types change in stage
1, so hash snapshots are re-recorded; migration cost doesn't count (D2303).

## 7. Decisions for Matt

In the order a first build lane needs them.

1. **Build a declaration for distinct one-value types, spelled `type GuardId = new Nat`?**
   Options: (i) `type T = new B`; (ii) `newtype T = B`; (iii) no declaration, only make a
   one-field record's name its constructor. **[Recommend (i)]**: one word of difference from
   a synonym, no new top-level keyword, and it bundles the three things the record spelling
   lacks (constructor, printing, a proof-friendly order).
2. **Values are written `GuardId 10`, and a bare `10` or `"u1"` is never an id or a unit?**
   Options: (i) constructor only; (ii) literals convert where the type is expected (Haskell,
   Go); (iii) constructor only for ids, literals for units. **[Recommend (i)]**: `lookup 10`
   and `a + 1` compiling is the mix-up these types exist to stop.
3. **`${id}` prints the bare value (`10`), with `GuardId 10` only inside containers and
   test output?** Options: (i) that; (ii) always `GuardId 10`. **[Recommend (i)]**: messages
   such as `"guard #${guard}"` are the common use, and `Show` already has the two forms.
4. **Units get one bundle of arithmetic, spelled `type Seconds = new Nat with arithmetic` (D3832; drafted as `quantity Nat`): same-unit
   `+` and `-`, scaling by a plain number, a ratio giving a plain number, and `Seconds *
   Seconds` an error?** Options: (i) the bundle, word `quantity` (or `unit`, `measure`:
   the word is yours); (ii) a `deriving (Add, …)` list; (iii) every operator of the base
   type (Go). **[Recommend (i)]**: it is Kotlin's `Duration` and derive_more's default, it
   needs nothing chosen per type, and it keeps the guide's "no `deriving` clause".
5. **Leave dimensional analysis (`m/s`) out of the language, as a possible library later?**
   **[Recommend yes]**: your examples are all same-unit, and it works as a library for
   concrete units today.
6. **`tools/fmt`: refuse the new declarations for now, or bring them into a slice?**
   **[Recommend refuse]**, as SW-5291 did for `let p <- e`; bringing them in is a proof lane
   of its own.

Not asked, taken as the orchestrator's calls unless Matt objects: the field stays named
`value`; `new` types cross to JS as their field by default (D1065/D1066's rules unchanged);
`new` allows type parameters; `with arithmetic` covers `Nat`, `Int` and `Float`.

## 8. Sources

Fetched on 30 November 2026 by a research subagent; quotes above are from these pages. The
agent notes that several quotes came through a summarising fetch, so wording should be
re-read before being quoted anywhere more public than this note.

- Haskell 2010 Report §4.2.3 and §6.4.1: https://www.haskell.org/onlinereport/haskell2010/haskellch4.html , https://www.haskell.org/onlinereport/haskell2010/haskellch6.html
- GHC User's Guide: newtype deriving https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/newtype_deriving.html ; deriving via https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/deriving_via.html ; roles https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/roles.html ; overloaded strings https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/overloaded_strings.html
- Rust Book, advanced traits (newtype) https://doc.rust-lang.org/book/ch20-02-advanced-traits.html ; derivable traits https://doc.rust-lang.org/book/appendix-03-derivable-traits.html ; Rustonomicon, `repr(transparent)` https://doc.rust-lang.org/nomicon/other-reprs.html
- derive_more: `Add` https://docs.rs/derive_more/latest/derive_more/derive.Add.html ; `Mul` https://docs.rs/derive_more/latest/derive_more/derive.Mul.html and https://github.com/JelteF/derive_more/blob/master/impl/doc/mul.md ; `uom` https://docs.rs/uom/latest/uom/
- F#: units of measure https://learn.microsoft.com/en-us/dotnet/fsharp/language-reference/units-of-measure ; discriminated unions https://learn.microsoft.com/en-us/dotnet/fsharp/language-reference/discriminated-unions ; FSharp.UMX https://github.com/fsprojects/FSharp.UMX ; community: https://fsharpforfunandprofit.com/posts/units-of-measure/
- Scala 3 reference, opaque type aliases https://docs.scala-lang.org/scala3/reference/other-new-features/opaques.html and details https://docs.scala-lang.org/scala3/reference/other-new-features/opaques-details.html ; community (not opened): https://github.com/scala/scala3/discussions/16449 , https://github.com/lampepfl/dotty/issues/7314
- Kotlin: inline value classes https://kotlinlang.org/docs/inline-classes.html ; `Duration` https://kotlinlang.org/api/core/kotlin-stdlib/kotlin.time/-duration/ ; https://kotlinlang.org/docs/time-measurement.html
- TypeScript: nominal typing playground example https://www.typescriptlang.org/play/typescript/language-extensions/nominal-typing.ts.html ; archived 1.8 spec §4.19.1 https://github.com/microsoft/TypeScript/blob/v1.8.10/doc/spec.md
- OCaml manual 5.3: private types https://ocaml.org/manual/5.3/privatetypes.html ; attributes (`unboxed`) https://ocaml.org/manual/5.3/attributes.html
- Lean 4 reference: deriving https://lean-lang.org/doc/reference/latest/Type-Classes/Deriving-Instances/ ; numeric literals https://lean-lang.org/doc/reference/latest/Terms/Numeric-Literals/ ; definitions https://lean-lang.org/doc/reference/latest/Definitions/Definitions/ ; instance synthesis https://lean-lang.org/doc/reference/latest/Type-Classes/Instance-Synthesis/ ; inductive types (trivial wrappers) https://lean-lang.org/doc/reference/latest/The-Type-System/Inductive-Types/
- Idris 2: https://github.com/idris-lang/Idris2/blob/main/src/TTImp/ProcessData.idr ; overloaded literals https://idris2.readthedocs.io/en/latest/reference/overloadedlit.html
- Go: spec https://go.dev/ref/spec ; type checker message https://github.com/golang/go/blob/master/src/go/types/expr.go ; `time` https://pkg.go.dev/time ; durationcheck https://github.com/charithe/durationcheck

Not verified, and so not relied on: Haskell's `Data.Coerce` page; mix-up error wording for
Haskell, Rust, F#, Kotlin, TypeScript, OCaml and Lean; Lean deriving through a `def`
synonym; Agda; the community-opinion items marked "not opened".

Probes: `microtypes-2/today` (a project: `Works.sw` checks and passes 9 tests; `Errors.sw`,
`More.sw`, `Ideas.sw`, `Opaque.sw` and `Dims.sw` hold the failing spellings on purpose),
with each file's output in `microtypes-2/errors-today.txt`, `errors-more.txt`,
`errors-ideas.txt`, `errors-opaque.txt` and `errors-dims.txt`.

## As built (stage 1: `new`)

Built in SW-5322 (Opus, 30 November 2026), after D3828 (`type GuardId = new Nat`), D3829 (c)
(literals per type), D3830 (a) (print the bare value) and D3831 (`tools/fmt` refuses).
`with arithmetic` (stage 3) and `arithmetic` reading new types (stage 2) were built later
(below).

**Syntax.** `type T params = new B`, optionally followed by `with literals`. `new` is a word
only right after `type T =` and before something that starts a type (a name or `(`), so
`new` stays an ordinary name everywhere else (std uses it as a lambda parameter). The base is
one application (`self.app()`), in a `Body` node of the new `NodeKind::NewType`; after
`with`, anything but `literals` is `E-PARSE`. Indices are refused; parameters are allowed. The
Rust formatter prints the declaration on one line (`type_decl`). `tools/fmt` refuses it with
its existing refusal (exit 3, "outside slice 6a: `type`"), since every `type` declaration is
outside its slices; nothing there changed (D3831).

**Lowering.** `Decl::Data { record: true, ctors: [T (value: B)], new_type: Some(NewType {
literals, span }) }`: the record `{ value: B }` whose one constructor is named `T` instead of
`%mk`. That is the whole difference in the kernel, so `Data::new_type()` (core) is `record &&
ctors[0].name != "%mk"`, read off the hashed declaration, with nothing stored beside it or
added to the cache format. Hashes are a record's, except for the constructor's name.

**The name as type and constructor.** The constructor is in scope as `T.T`, so a short `T`
resolves to two candidates, which for `type Feet = | Feet (n: Nat)` is still `E-AMBIGUOUS`.
For a `new` type, `Elaborator::named` picks the type where the name is written as a type (the
existing `type_names` marks, now also set while an expression is checked against a sort, so
`Option (Tagged Nat)` works) and the constructor everywhere else; `resolve_exact` (patterns,
`ctor_named`) gives the constructor. The printer and `ctor_qualified` write the constructor
as `T`, and a value as `GuardId 10`, not `{ value = 10 }`.

**Literals (D3829).** In `numbers::check_literal`'s fall-through and a new arm of
`check_value_against` for text literals (`new_types.rs`): where a `new` type is expected,
with the opt-in the literal is `T` applied to the literal checked at the base (so `-3` works
for a base of `Int`, and the base's own errors apply); without it, `E-TYPE-MISMATCH` with
"a literal isn't a `GuardId` on its own: write `GuardId 10`". The opt-in is a definition
`T.%literals : Nat := 0` declared beside the type, found by key, so an importing module sees
it as it sees the type (Lean's `OfNat` is an instance for the same reason). The spelling is
`with literals`: it reads as English after the base, needs no new keyword (`with` is one), and
leaves room for later words (`with literals, …`) where an attribute (`@[literals]`) would put
a meaning change in a list of mostly boundary attributes, which aren't hashed.

**Mix-up notes.** `check` adds to a type mismatch at an expression: a `Nat` where a `GuardId`
is expected, "a `Nat` isn't a `GuardId`: wrap it, `GuardId n`" (`(…)` for an expression that
isn't a name), and a variable holding a `GuardId` where a `Nat` is expected, "take its value,
`g.value`". Arithmetic on an id (`g + 1` where a `Nat` is wanted) keeps the arithmetic note
only.

**Show (D3830).** The derived `Show` of a `new` type shows its source as the constructor
applied (`GuardId 10`, `UserId "u1"`, `Score (-3)`), and its `toText` is `Show.toText` of the
value, so `${g}` and `IO.print` give `10`, and lists, options, records and test failures give
`GuardId 10`.

**Equality and order, through the field.** The derived `DecEq` is the existing one, which for
one constructor with one field already computes to the field's test: `(a == b) = (a.value ==
b.value)` is `byComputing`. The derived `Ord` is new (`derive_ord.rs`,
`derive_new_type_ord`): `T.%instOrd := Ord.byKey T.value T.ext` (`T.ext` is generated first
for a `new` type), so `lessThan` and `lessEq` are the base's relations on the values, and

```
theorem GuardId.lessValue ∀ (a b: GuardId) (h: a < b): a.value < b.value := h
theorem GuardId.lessTrans ∀ (a b c: GuardId) (h1: a < b) (h2: b < c): a < c := arithmetic [h1, h2]
```

check: the first by conversion, the second because `arithmetic` sees `a.value < b.value`
through the unfolding. `Ord.byKey` moved from `Ord/Ord.sw` into the core
(`core/OrdDerived.sw`), since a derived instance in any program now names it. Records declared
with braces keep the lexicographic order (SW-5311 is not fixed for them: the same instance would
do for any one-data-field record, but for two fields it needs a pair key and its order, a
change to every record's derived order and hashes, so it is left to that ticket).

**JS.** A `new` type without parameters, whose field isn't an `Option`, gets the `js.unboxed`
representation without the attribute (`attributes.rs`, `new_type_unboxed`), so it crosses as
its field: `export type GuardId = bigint;`, `export type UserId = string;`, and a `Map UserId
V` crosses as a plain object (its derived order is `T.%instOrd`, which D1068 checks for).
Inside generated code it was already its field (D866): `const $Main$dten = 10n;`,
`const $Main$dname = (v0) => v0;`. One difference from a `js.unboxed` record: the `Ord`
instance is `Ord.byKey(Nat.instDecEq, Nat.instOrd, GuardId.value)`, a dictionary of its own,
not shared with `Nat.instOrd` as SW-603 made the derived record order; so `Map`, sort and
`distinct` code pass a different dictionary for an id than for its base (the cost SW-603
measured at 13 to 16% before its fix). Not measured here.

**Tests.** `examples/accept/new-type.sw`; `examples/reject/new-type-numeral.sw`,
`-text-literal.sw`, `-base-variable.sw`, `-value.sw`, `-mixed-ids.sw`, `-with-what.sw`; parser
and lowering unit tests (`parser::tests::new_types`,
`lower::tests::declarations::a_new_type_is_a_record_named_by_its_constructor`); the guide
(`03-data.md`, "Types of their own: `new`") and the tour (`web/guide/50-new-types.sw`).

## As built (stage 2: `arithmetic` reads `new` types)

Built in SW-5337 (Opus, 30 November 2026). No syntax, no kernel change, no new trusted step:
the tactic (`crates/elab/src/omega.rs`) rewrites what it reads into what it already handled,
with ordinary proof terms that the kernel checks.

- **Which types.** `new_type_base`: a type whose declaration is a `new` type
  (`Data::new_type()`) and whose field, with the type's parameters filled in, is `Nat` or
  `Int`. So `Tagged Nat` counts and `UserId` (over `Text`) doesn't. Records declared with
  braces don't count, even with one field: their derived order is still the lexicographic one
  (SW-5311), and widening the reading to them is that ticket's question.
- **Atoms and constructors.** Nothing new: `a.value` was already an atom (a stuck
  projection), and `(Seconds n).value` computes to `n`.
- **The order.** Nothing new either. Stage 1's `Ord.byKey T.value T.ext` already unfolds,
  through the instance `native_relation` sees, to the base's relation on the values, so
  `a < b` was a fact and a goal before this stage. The listed facts in stage 1's
  `GuardId.lessTrans` (`arithmetic [h1, h2]`) were never needed.
- **Equations as goals.** `l = r` at such a type is proved as `l.value = r.value` (any of
  the existing goal forms, including by contradiction), then carried back with `Eq.cong (n =>
  T n)`: its type `T l.value = T r.value` is `l = r` by record eta.
- **Equations as facts.** `h: a = b` becomes `Eq.cong (x => x.value) h: a.value = b.value`,
  read again; `h: Not (a = b)` becomes `e => h (Eq.cong (n => T n) e): Not (a.value =
  b.value)`, the existing `≠` fact. A goal `a ≠ b` is already `Not`, proved by assuming `a =
  b`, which is then read as above.
- **Elsewhere.** `rewrite`'s premises and `auto` call `arithmetic` on an equation at such a
  type too (the gate in `prove_premise_within`).
- **Messages.** A failure names the goal as read, "can't prove `a.value = b.value`", and
  the counterexample note still shows the values as written (`a = Seconds 0`).
- **Hashes.** Proofs that went through before are unchanged: the new readings only apply to
  equations at `new` types, which before stage 2 `arithmetic` proved only by contradiction.
  Such a proof (a goal `a = b` from facts that contradict each other) now goes through
  `Eq.cong` and has a different term.
- **Tests.** `examples/accept/omega-new-types.sw` (the brief's theorems, the same on `Int`,
  mixed linear terms, `≠` both ways, a contradiction), `examples/reject/
  omega-new-types-not-linear.sw`, and the guide (`03-data.md`, `data.sw#new-arithmetic`).
  Timed with `--no-project-cache` on AoC 2018 day 3's, 2024 day 6's and 2025 day 2's proofs
  (the heaviest users of `arithmetic`), no change past noise (user time within 0.1 s).

## As built (stage 3: `with arithmetic`)

Built in SW-5339 (Opus, 30 November 2026), after D3832 (`type Seconds = new Nat with
arithmetic`, matching D3829's `with literals`, in place of a second word `quantity`).
SW-3795 (arithmetic for unboxed unit records such as `Degrees` and `Km`) closes here: a
`new` type over `Float` `with arithmetic` is that, and crosses to JS as a `number`.

**Syntax.** After `with`, `literals` and `arithmetic`, each at most once, separated by a
comma, in either order; anything else is `E-PARSE`. `arithmetic` is already a token (the
tactic), so the parser reads it as `KwArithmetic` there. `NewType` gains `arithmetic: bool`.
The Rust formatter prints the clause as written, one space after each comma (a golden, in
`new-types`); `tools/fmt` still refuses the file at its first token, `type`, which is outside
its alphabet, before reading what follows (D3831), so nothing there changed.

**Declaration** (`new_types.rs`, `after_new_type`, after the record's helpers). The base must
be `Nat`, `Int` or `Float` itself (after unfolding definitions), and the type must have no
parameters; otherwise `E-TYPE-MISMATCH`, "`with arithmetic` needs a number underneath:
`Nat`, `Int` or `Float`". The opt-in is a definition `T.%arithmetic : Nat := 0`, as
`T.%literals` is, so an importer sees it. Over `Nat` and `Int` it also declares

```
instance T.%instAdd: Std.Add T := {
  zero = T Std.Add.zero,
  add = a b => T (Std.Add.add a.value b.value),
  zeroAdd = x => T.ext _ _ (Std.Add.zeroAdd x.value),
  assoc = x y z => T.ext _ _ (Std.Add.assoc x.value y.value z.value),
  comm = x y => T.ext _ _ (Std.Add.comm x.value y.value)
}
```

as source, elaborated and checked like any instance, so `xs.sum`, `xs.sumBy f` and
`Add.zero` work. `Float` has no `Add` (its addition breaks the laws), so none there. No `Mul`.

**Typing** (`numbers/quantity.rs`). A number group (§ "Numeric expressions" of
integers.md) with an arithmetic operator or a prefix `-` switches to a path of its own as
soon as it meets a value of such a type `T`: the expected type is one; a leaf inferred in
the first pass is one; or, when a plain number type was decided first (`k * a`, `let n: Nat
:= a / b`), a leaf fails to check at it and, inferred again with the attempt undone, is one.
On that path every leaf that isn't a bare literal is inferred, and each part of the tree is
a `T`, a plain `B` or not yet said (a literal), bottom up, by the §4 (b) table; then the
parts are resolved top down from the expected type (or, for a comparison, from its sides),
which says what each literal is: a `B` where it scales (`2 * a`, `a / 2`), a `T` beside one
(`a + 5`, which then needs `with literals`, through stage 1's literal path and its note).
`a * b` and `k / a` are errors on their own, before any leaf is checked:

```
[E-TYPE-MISMATCH] Error: `Seconds` times `Seconds` isn't `Seconds`: multiply the numbers, `a.value * b.value`
 8 │ def area (a b: Seconds): Seconds := a * b
   │                                     ──┬──
   │                                       ╰──── both sides of this `*` are `Seconds`
   │ Note: a `Seconds` can be scaled by a plain `Nat`, as `2 * a`

[E-TYPE-MISMATCH] Error: a plain `Nat` divided by a `Seconds` isn't a `Seconds` or a `Nat`: divide the numbers, `k / a.value`
```

A leaf that is the wrong one is checked again at what its place needs, so its message is the
usual mismatch with stage 1's notes (`a + 1`: "a literal isn't a `Seconds` on its own: write
`Seconds 1`"; `a + k`: "wrap it, `Seconds k`"; `a + m` with `m: Minutes`: "expected
`Seconds`, but this has type `Minutes`"), and a plain-number side says what made it one
("this `*` scales by a plain `Nat`, so this side is one"). `-a` over `Nat` is "a `Nat` can't
be negative". The group-level "wrap it" note of stage 1 is no longer added to an arithmetic
expression as a whole (it repeated the leaf's).

**Terms.** Each operator is the base's operator (`operator`, as on plain numbers) on the
operands' `.value` (`Term::Proj`), wrapped in `T` where the part is a `T`: `a + b` is
`T (a.value + b.value)`, `2 * a` is `T (2 * a.value)`, `a / b` is `a.value / b.value`.
Comparisons and equations of two `T`s go through the type's derived `Ord` and `DecEq`, as
before this stage. Since `(T n).value` computes to `n`, stage 2's `arithmetic` needed no
change: `(a + b).value = a.value + b.value` is `byComputing`, and `a + b = b + a`, `a < b →
a + c < b + c` and `2 * a = a + a` are `arithmetic`, over `Nat` and `Int`.

**Literals.** Stage 1 made numerals and text literals `T` with `with literals`; decimal
literals now do the same over `Float` (`check_decimal`), so `def far: Km := 2.5` works.

**JS.** The types are unboxed (stage 1), so the code is the base's arithmetic, with no
wrapping left: `a + b` on `Seconds` compiles to `$Std$dNat$dadd`, `k * a - a / 2` to
`$Std$dNat$dsub($Std$dNat$dmul(v0, v1), $Std$dNat$ddiv(v1, 2n))`, a `Km` expression to
`$Std$dFloat$d…` calls, and `xs.sum` passes `$Main$dSeconds$d$ginstAdd`; the declarations are
`export type Seconds = bigint;` and `export type Km = number;`.

**Tests.** `examples/accept/new-type-arithmetic.sw` (every row of the table over `Nat`, `Int`
and `Float`, mixed chains, comparisons, `sum`, `sumBy`, `Add.zero`, the proofs, both orders of
the clause); `examples/reject/new-type-arithmetic-product.sw`, `-mixed.sw`, `-literal.sw`,
`-text.sw`; parser and lowering unit tests; the fmt golden; the guide (`03-data.md`,
"Units: `with arithmetic`", `data.sw#new-units`) and the tour (`web/guide/50-new-types.sw`).

**Not done.** Types with parameters are refused (`type Tagged (a: Type) = new a with
arithmetic` would need the instance quantified over the parameters and the base known only
at use). A group whose type is known only later (`let minus := (x y => x - y)` then `minus a
b`) waits for it as before, and takes this path when it resumes at a `T`; one with only `+`,
built at once at an unknown type, goes through the `Add` dictionary, which computes to the
same term.

## As built (ranges over `new` types)

Built in SW-5338 (Sonnet, 30 November 2026), after D3833: `a ..< b` and `a ..= b` over a `new`
type over `Nat` give a `List` of that type, with no opt-in. No syntax, no kernel change.

- **Where.** `check.rs::range` first asks `new_types::range`, which decides up front: it infers
  the ends (a numeral's type comes from its other end, so it is skipped) in a snapshot it then
  restores, as `membership::container_kind` does, and if one is a `new` type with no
  parameters whose field is `Nat`, builds the lowering. Otherwise the ordinary `List.range a
  b` path runs unchanged, so ordinary ranges keep their messages byte for byte. An end that
  doesn't infer decides nothing: its own error comes out of whichever path is taken. The cost
  is that an end is elaborated once more for the probe, as in `container_kind`.
- **Lowering.** `Std.List.map (Std.List.range (a: T).value (b: T).value) T`, that is
  `(a.value ..< b.value).map T`; for `..=` the end is `(b: T).value + 1`. Each end is
  elaborated against `T`, so a literal end is `T`'s: the note "write `Minute 5`", or, with `with
  literals`, `T` applied to it. A mix (`Minute` with a `Nat` variable or a `Second`) is the usual
  `E-TYPE-MISMATCH` at the other end, with the "wrap it" note where it applies. Parameterised
  new types, and ones over `Int`, are not covered (`Int` has no range yet).
- **Comprehensions and `in`.** A comprehension source is an ordinary expression, so `[for m in a
  ..< b => …]` needs nothing of its own. `m in a ..< b` as a `Bool` is `List.inRange`, which is
  `Nat`'s; `container_kind` already learns the container's type, and for a list of a `new` type
  (`Container::NewList`) the test is the list one (`List.Mem`'s decision), by walking it.
- **Proofs.** `List.memMap`, `List.memMapElim` and `List.memRangeBounds`/`memRangeOf` do it
  through `.value`; `examples/accept/new-type-range.sw` proves `m ∈ a ..< b → a ≤ m` and the
  converse that way. `arithmetic` and `auto` don't read `m ∈ a ..< b` for these (the list is a
  `map`, not a `List.range`).
- **JS.** `a ..< b` over `Minute` extracts to `Std.List.map(Std.List.range(v0, v1), (v2) => v2)`:
  the constructor and `.value` are the identity (D866), so the cost is one extra list pass.
  The export is `span(a: Minute, b: Minute): Minute[]` with `Minute = bigint`.
- **Tests.** `examples/accept/new-type-range.sw`, `examples/reject/new-type-range-mixed.sw`,
  `new-type-range-two-types.sw`, `new-type-range-inner-error.sw` (a mistake inside an end is its own error), and the guide (`data.sw#new-ranges`).
