# Exact decimal numbers for services

**Status:** a design note for Matt's decision (SW-8555, Fable, 26 December
2026), from finding 5 of the eighth trial
([eighth-database-trial.md](../reviews/eighth-database-trial.md)); it also
answers SW-7871 (a sum over a `bigint` column is a `numeric`). Nothing in
the compiler or the library changed. The samples are in
[exact-decimals/](exact-decimals/).

Labels: **[ran]** I ran it today, with the compiler of batch 70;
**[read]** I read our source; **[web]** a helper agent read the official
page or source named in [§8](#8-sources), and I did not re-read the
quotes; **[judged]** my estimate, not measured.

## 1. What a user writes

The invoice line of the eighth trial, as it would look. Today it is 25
lines by hand over thousandths, and `1.25` is written `1250e-3`.

```
@[json, sql]
type Line = {
  description: Text,
  quantity: Numeric 12 3,    -- column numeric(12,3); JSON 1.250
  price: Numeric 12 2        -- column numeric(12,2); JSON 99.99
}

def vatRate: Decimal 2 := 0.20

def Line.net (line: Line): Decimal 2 := line.quantity.value.times line.price.value (to := 2) HalfAway
def Line.vat (line: Line): Decimal 2 := line.net.times vatRate (to := 2) HalfAway
def total (lines: List Line): Decimal 2 := Decimal.sum (lines.map (line => line.net + line.vat))
```

- **Two types.** `Decimal 3` is any whole number of thousandths, to
  compute with: `+`, `-`, comparison and `sum` are exact and total, as on
  `Int`. `Numeric 12 3` is a `Decimal 3` of at most 12 digits, for the
  edges: it is exactly what a `numeric(12,3)` column holds, and what a
  JSON number can carry. This is `Int` and `SafeInt` again.
- **Multiplication and division name their scale and their rounding.**
  There is no `*` between decimals. `x.times y (to := 2) HalfAway` is the
  product in hundredths, a half going away from zero.
- **JSON.** `{"description":"Design","quantity":1.25,"price":99.99}` is
  read exactly, never through a float. `"quantity":1.2504` is refused as
  `quantity: expected a number with at most 3 decimals, found 1.2504`,
  and thirteen digits as `quantity: expected a number of at most 12
  digits, 3 of them decimals, found …`. It is written `"quantity":1.250`.
- **A rule and its proof** [ran], on a sketch of `Decimal` alone (80
  lines with the invoice, [invoice.sw](exact-decimals/invoice.sw); the
  bare literal and `Numeric` are not in it):

```
--| A line's net is within half a cent of quantity times price.
theorem Line.netNear ∀ (line: Line):
    2 * (line.quantity.units * line.price.units) - 1000 ≤ 2000 * line.net.units
      ∧ 2000 * line.net.units ≤ 2 * (line.quantity.units * line.price.units) + 1000 :=
  Rounding.halfAwayNear (line.quantity.units * line.price.units)

--| A payment within what is left never takes the paid amount past the total.
theorem neverOverpaid ∀ (total paid payment: Decimal 2)
    (sofar: paid.units ≤ total.units) (within: payment.units ≤ total.units - paid.units):
    (paid + payment).units ≤ total.units :=
  arithmetic
```

  The library's lemma `halfAwayNear` is `cases then arithmetic`; "the
  total is the sum of what the lines print" is one call of
  `List.sumByCons`. Proofs are about `.units`, an `Int`, so `arithmetic`
  does them.

## 2. The type: four choices

Each was tried on the same three proofs (a line's net is near the exact
product; the total as a sum of rounded lines; paid never exceeds the
total).

| | A: scale in the type, `Decimal 3 = { units: Int }` | B: scale in the value, `{ digits, scale }` | C: `Rat` with a proof that it has at most 3 decimals | D: the user's own type over `Int` |
|---|---|---|---|---|
| Others who do it | Haskell's `Data.Fixed` | Java's `BigDecimal`, `rust_decimal`, Python's `decimal`, PostgreSQL's unconstrained `numeric` | none found | Stripe (whole minor units), the trial |
| Adding cents to thousandths | a type error | allowed; the result has scale 3 | allowed | allowed, and wrong by 10 |
| Equality | of the numbers | `1.0` and `1.00` differ as values [ran]; Java has `equals` against `compareTo` for this [web] | of the numbers | of the numbers |
| The three proofs | all three by `arithmetic` or one lemma [ran] | "paid never exceeds" fails: every comparison multiplies by an unknown power of ten, which isn't linear [ran: [scale-in-value.sw.txt](exact-decimals/scale-in-value.sw.txt)] | none of the three by `arithmetic`, which works on `Nat` and `Int` only; "a sum of cents is cents" needs facts about `gcd` [ran: [bounded-rat.sw.txt](exact-decimals/bounded-rat.sw.txt)] | as A, but the scales are in the reader's head |
| 200,000 lines, product, rounding and sum | under 0.1 s [ran] | not run; as A plus a power of ten for each sum [judged] | about 0.5 s, six or more times A [ran: [cost.sw.txt](exact-decimals/cost.sw.txt)] | as A |
| A column `numeric(12,3)` | `Numeric 12 3` is exactly its values | the column's scale isn't in the type: a read must check it | as B | 25 lines by hand |
| A literal | `12.50` checked against the scale when compiled | any decimal | any decimal, today | `{ thousandths = 12500 }` |

**Recommendation: A**, with `Numeric p s` over it for the edges. B's
flexible scale is what makes its equality and its proofs awkward, and a
service's columns have fixed scales anyway. C keeps `Rat` as what a
decimal *means* (`x.toRat`, for stating laws) and not as what is stored.
D remains right for plain money in one currency ([§5](#5-where-whole-cents-stay-right)).

**Rounding** is a value of a small type, given at each call:
`HalfAway` (PostgreSQL's `round` and its rounding on the way in, Java's
`HALF_UP` [web]), `HalfEven` (the default of Python's `decimal` and of
`rust_decimal`'s `round_dp` [web]), `TowardZero`, `Floor`, `Ceiling`.
There is no default: Haskell's `Data.Fixed` has `*`, which loses digits
silently ("Multiplication is not associative or distributive" [web]),
and Python's rounding comes from an ambient context. `x.dividedBy y (to
:= 2) HalfAway` is the same shape; by zero it is `None`.

**Literals.** `Decimal.of 12.50` works today, with no compiler change: an
`auto` proof that the number has at most two decimals, so `Decimal.of
12.505` is refused when compiled, as `E-AUTO-FALSE`: "`Decimal.holds
2 12.505` is false, so `Decimal.of` can't be called" [ran]. The bare
`12.50` where a `Decimal 2` or `Numeric 12 2` is expected needs a rule in
the compiler, of the kind `SafeNat` and `Fin n` already have
(rat-literals.md §1: numerals have fixed rules, no interface), with its
own message: "`12.505` has 3 decimals; a `Decimal 2` holds 2".

## 3. JSON

A `Numeric p s` with `p` of 15 or less is a JSON number. Fifteen is the
bound because a decimal of up to 15 digits survives a 64-bit float and
back [web]; JavaScript reads `12345678901234.567` (17 digits) as
`12345678901234.566`, and `9007199254740.993` as `…992` [ran, Node].

| Text | Read as a `Numeric 12 3` |
|---|---|
| `1.25`, `1.250`, `1.2500`, `125e-2`, `1` | yes: the number 1.250. The value decides, as `1.2e3` is a `SafeNat` |
| `1.2504` | no: more than 3 decimals. Never rounded |
| `1234567890.5` | no: more than 12 digits |
| `1e400`, `1e-400` | no, decided from the count of digits and the exponent before any power is worked out (as `Json.Number.whole` does [read]) |
| `"1.25"` | no: one form for each field, as json-numbers.md §3 has it |

- **Written** in plain digits with all its decimals: `1.250`, `99.99`,
  `0.050`, never an exponent. This is my call, easy to change: it is
  what PostgreSQL prints, a client with a decimal type keeps the scale,
  and JavaScript reads `1.250` and `1.25` alike [ran].
- **How it fits D4176.** A plain `Decimal 3` in a `@[json]` type is
  refused, as a plain `Int` is, and the error offers `Numeric p 3`,
  `@[json.text]` (`"1.250"`, any size, as `rust_decimal` and Google's
  `Decimal` write by default [web]) and `@[json.digits]` (a number of
  any size). A `Numeric 18 2` is refused the same way, offering the two
  marks. The reader's refusals name the field through the codec's path,
  as today's do [read: `Described.Refusal`].
- **OpenAPI.** `{"type":"number","minimum":-999999999.999,
  "maximum":999999999.999,"description":"at most 3 decimals"}`. Not
  `multipleOf: 0.001`: a validator that keeps floats computes
  `0.07 / 0.01` as `7.000000000000001` [ran, Node] and would refuse a
  good value; and not `format: decimal`, which the registry calls "not
  interoperable" [web]. In text form, `type: string` with a `pattern`.
- **The writer needs a fix whatever is decided**: `Json.Number.toText`
  writes every number with an exponent as `1250e-3` [read], though
  `Json.Number.plain` beside it already makes `1.25`.

## 4. PostgreSQL

- **The wire.** The library reads values as text (`Sql.Stored.read`
  takes the text [read]), and a `numeric(12,3)` column sends every value
  with exactly three decimals [web: a declared scale coerces values to
  it]. So `Numeric 12 3` is read by the same function as its JSON text
  form, and written the same way. The binary form (five 16-bit fields:
  count of digits, weight, sign, display scale, then digits in base
  10000 [web: `numeric_send`]) is not needed.
- **Rounding on the way in.** Given more decimals than the scale,
  PostgreSQL rounds without saying so, ties away from zero; given too
  many digits it fails with "numeric field overflow" [web]. A `Numeric
  12 3` always has three decimals and at most 12 digits, so neither can
  happen: the column and the type hold the same values, which the
  `bigint` kinds can't say. The model stores `units`.
- **NaN and Infinity.** Infinity can't be in a column with a precision
  [web]; whether NaN can, the docs don't say [not verified]. Either is a
  row error (`Unreadable`), never a value.
- **Comparison and order** ignore trailing zeros (`1.0 = 1.00` [web,
  from `cmp_var_common`]); with one scale to a column that is the order
  of `units`, which is the model's.
- **`sum`** of a `numeric` column is a `numeric` of the same scale and
  any size [web], so the model's answer is a `Decimal 3` and nothing is
  cast. The same reader removes today's `cast(sum(…) as bigint)` for
  whole numbers [read: `Sql.Expr.sum`], which is SW-7871: the sum comes
  back as all its digits, an `Int`.
- **`avg`** is left out: PostgreSQL picks the scale of a division itself
  (at least 16 significant digits; "isn't specified in any SQL standard"
  [web: `select_div_scale`]), so the model can't say exactly what comes
  back. A service takes `sum` and `count` and divides with a named
  rounding.
- **A product in a query**, later: PostgreSQL's has scale s1 + s2 and is
  exact [web], so `Decimal a` times `Decimal b` is a `Decimal (a + b)` in
  the model, with no rounding to agree on. (SQL Server's rules give the
  same scale, cut down past 38 digits [web].)
- **`Sql.Kind`** gets `NumericKind digits scale`, so `Sql.Kind.all` is no
  longer a list of every kind [read]; its two users in `Sql.Migrate` look
  a kind up by number and need another way.

## 5. Where whole cents stay right

Money in one currency, as whole minor units in a `SafeNat` and a
`bigint` column, stays the plain advice (json-numbers.md §5; Stripe does
it [web]). `Numeric` is for a number whose decimal point its readers
see:

- quantities and rates (1.25 hours, 20.5 %), and unit prices finer than
  a cent;
- amounts in several currencies, whose minor units have 0, 2, 3 or 4
  decimals (JPY, EUR, KWD, CLF [web]);
- a `numeric` column that exists already, and any sum the database
  makes.

PostgreSQL's `money` type is never the answer: its scale follows a
server setting [web].

## 6. What others do

- **Java `BigDecimal`** [web]: a whole number and a scale, in the value.
  Adding takes the larger scale, multiplying their sum. `divide` throws
  on 1/3 unless a rounding is given. `2.0` and `2.00` are equal by
  `compareTo` and not by `equals`.
- **`rust_decimal`** [web]: 96 bits and a scale; the operators panic on
  overflow, `checked_add` returns `None`; JSON is a string by default.
- **Haskell** [web]: `Data.Fixed` is choice A (`Centi`, `Milli`), with
  the silent `*` above. `Scientific` is aeson's JSON number, a
  coefficient and an exponent like ours, with a warning that a huge
  exponent "will fill up all space": our readers check the exponent
  first.
- **Python `decimal`** [web]: 28 digits and half-even from a context;
  `quantize` is "round to this scale". `json` refuses to write one.
- **Google's APIs** [web]: `Money` is whole units and nanos, `Decimal`
  a string.

## 7. Stages

1. **`Numeric p s` at the edges** (what the invoice service lacked;
   about 550 lines with tests, one Opus lane [judged]). The type with
   `.units`, `Numeric.ofUnits` (an `Option`), `toText` and `ofText` with
   their round-trip law; `Decimal.of` for literals; the JSON codec, its
   refusals and OpenAPI schema; `NumericKind` with `Sql.Stored`, order,
   migration and verification; one test on a real server (three
   decimals come back, a sum, an overflow refused before it is sent);
   the JSON writer's plain digits; a guide paragraph. The trial's
   `Quantity` becomes `Numeric 12 3` and its `rounded` stays.
2. **`Decimal s` to compute with** (about 400 lines [judged]):
   `Add`, `Sub`, `Neg`, `Ord` with their laws, `sum`, `times` and
   `dividedBy` with the five roundings and a nearness lemma for each,
   `rescale`, `toRat` and its laws, `Numeric.value` and `Numeric.of`.
   `sum` in a query over a `numeric` column, and over `bigint` without
   the cast (SW-7871).
3. **Later, each on evidence:** the bare literal (compiler);
   `@[json.text]` and `@[json.digits]` on a `Decimal`; a product and
   `round` inside a query; a column of unconstrained `numeric`, which
   would need choice B and should wait for a schema that has one.

Renamed on the way: the interface `Sql.Numeric` ("can be summed")
[read], which would otherwise sit beside the type `Numeric`.

## 8. Sources

PostgreSQL: `docs/current/datatype-numeric.html`,
`functions-aggregate.html`, `functions-math.html`,
`datatype-money.html`, `src/backend/utils/adt/numeric.c`, the wiki's
"Don't Do This". SQL Server: "Precision, scale, and length". Java SE 21:
`BigDecimal`, `RoundingMode`. docs.rs: `rust_decimal`,
`RoundingStrategy`. Hackage: `Data.Fixed` (base), `Data.Scientific`,
`Data.Aeson`. Python 3: `decimal`, `json`. RFC 8259 §6; JSON Schema
2020-12 validation; OpenAPI 3.1.1 and its format registry (`decimal`);
Stripe's currencies page; `google/type/money.proto` and `decimal.proto`;
Wikipedia on ISO 4217 and on double precision (the 15 digits).

Not verified: SQLSTATE 22003 for the overflow; whether NaN can be stored
in a `numeric(p,s)` column; the SQL standard's own text on scales
(PostgreSQL's source says it leaves division open); that every value of
a `numeric(p,s)` column is sent with exactly `s` decimals was read in the
docs, not run against a server.

A finding from the probes: `arithmetic` doesn't split an `if` whose
condition is about a product of unknowns; `cases then arithmetic` does
[ran].

## 9. Questions for Matt

- **Two types, `Decimal 3` to compute and `Numeric 12 3` at the edges,
  as `Int` and `SafeInt` are?** *Recommend: yes.* The other answers:
  one bounded type, with the arithmetic done on `.units` by hand, saves
  stage 2, but nothing stops cents being added to thousandths and every
  service writes its own rounding; one unbounded `Decimal 3` with the
  12 in a mark leaves the `@[json]` rule of D4176 nothing to check, so
  a long number could reach a browser rounded.
- **Is a `Numeric` of up to 15 digits written as a JSON number
  (`1.250`), with text only on a mark?** *Recommend: yes*: it is what
  the trial's client expected, and every reader gets it exactly. The
  other answer, always text (`"1.250"`), is what the careful libraries
  do and is safe at any size; it costs every client a parse, and the
  OpenAPI type becomes a string with a pattern.
- **Should a bare `12.50` be accepted where a decimal type is expected,
  by a rule in the compiler?** *Recommend: yes, as stage 3*;
  `Decimal.of 12.50` serves until then and is checked just as early.
  Saying no costs nothing to build and leaves `Decimal.of` in every
  test and constant.
