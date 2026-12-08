# Proposal: numerals and `/` for `Rat`

**Status:** draft 1, 7 December 2026. Ticket SW-6222 (Matt, 7 Dec 2026: "Have Fable do a
design note, comparing how other languages do this, numerics can be fiddly to get right").
Follows SW-6219 (`Rat` in std, stage 1 merged, stage 2 in another lane). Written against
`main` at `4a9d6eee7`. A paper note: nothing was built or run. Questions for Matt are
D3999 to D4003 ([§8](#8-questions-for-matt)).

Labels: **[read]** read in this repository at the place given; **[cited]** read today in the
source linked in [§11](#11-sources); **[inferred]** my reasoning from read or cited facts;
**[unverified]** from memory, not used to support a conclusion.

## 0. Summary

- **The problem.** `Rat` exists, but writing one is clumsy and a little dangerous. With
  `x: Rat`, `x + 1` is a type error; a half is `Rat.fraction 1 2`; three quarters can't be
  written `0.75`; and dividing is `x.div y`, which wants a proof that `y` isn't zero, the
  rule Matt removed from every other division a month ago (D2469).
- **The change.** Four things, none of them new syntax:
  1. a whole numeral where a `Rat` is expected is that `Rat` (`x + 1`, `(3: Rat)`, `-2`);
  2. a decimal numeral where a `Rat` is expected is that fraction exactly (`0.75` is 3/4),
     read from the literal's digits and never through a double; with nothing saying the
     type, a decimal is still a `Float`;
  3. `/` works on `Rat` and is exact (`(1 / 2: Rat)` is a half); `/` on `Nat` and `Int`
     stays as it is;
  4. `Rat`'s division is total like the others: `x / 0 = 0`, with `y ≠ 0` asked for by the
     lemmas that need it.
- **What it should do.** The solver's elimination step reads `row.map (x => x / pivot)` and
  `a - factor * b`, a test can say `(0.1 + 0.2: Rat) == 0.3` and pass, and goals show `3/4`.
  No token, operator or grammar rule is added, so neither formatter changes and the proved
  `tools/fmt` slices are untouched.
- **Not recommended:** a fraction token (`3/4` as one word, Clojure and Racket), a
  rational-making operator (`3 // 4`, Julia; `3 % 4`, Haskell), renaming `Nat`'s `/`, a
  lawless `OfNat`-style hook, decimals defaulting to `Rat`, and any automatic fall-back from
  `Rat` to `Float` (Raku does this; it is the "limit that chooses" D2543 forbids).
- **One wider question (D4002):** whether a whole numeral should work at *every* type with
  a `CommutativeRing` instance (`Mod n`, a user's polynomials), not only `Rat`. I recommend
  yes; `Rat` gets the same behaviour either way.

## 1. Where we are

**Numerals have fixed rules, no interface.** A whole numeral is checked by
`check_literal_with` (`crates/elab/src/numbers.rs:331-390`): `Nat`, `Int`, `Float` (exact or
refused), then `Fin n`, `SafeNat`/`SafeInt`, and a `new` type declared `with literals`;
anything else is `E-TYPE-MISMATCH`, "a numeral can only be the prelude's `Nat` or `Int`",
with a note to write `Add.zero` or `Mul.one` when the type has `Add` (`:369-388`) **[read]**.
There is no `OfNat`-like interface. `CommutativeRing` does have a field `ofNat: Nat → a`
pinned by two laws (`std/Ring/CommutativeRing.sw:21-23`), which `algebra` reads as "the
number k" (`docs/proposals/ring-algebra.md:138-139`), but numerals don't use it **[read]**.
So `(3: Mod 7)` is an error too; one writes `Mod.ofNat 3`.

**Decimals are `Float`.** `check_decimal` (`numbers.rs:273-306`) accepts `Float`, an unknown
type (which becomes `Float`), or a `new` type over one; otherwise "a decimal or exponent
literal is a `Float`". The value is Rust's `str::parse::<f64>` of the literal's text,
correctly rounded, refused if it overflows or rounds a non-zero to zero (`:181-216`). The
lexer keeps the literal's text (`Tok::Float(text)`, `crates/syntax/src/lexer.rs:769`), so
the exact digits are available to the elaborator **[read]**.

**Arithmetic is typed a group at a time** (`numbers.rs:1-13`; `docs/syntax.md` "Numbers"):
one operand type for a whole tree of `+ - * / %` or a comparison, chosen by the first of:
the expected type; a decimal literal (`Float`, step 2 at `:1192-1197`); an operand with no
literal in it; a prefix minus (`Int`); any other operand; else `Nat`. A group whose type
nothing says waits for the rest of the declaration before defaulting (D2013, D2084), so
`let m := 3 - 5` followed by `m + i` with `i: Int` makes `m` an `Int` **[read]**.

**`/` is three fixed operations, all total.** `operator` (`numbers.rs:2235-2331`) sends `/`
to `Nat.div` (floor), `Int.div` or `Float.div`; a group with `/` or `%` can't be on any
other type (`numeric_only`, `:813-818`). Two corrections to the brief: `Int`'s `/` is
**Euclidean**, not truncating (`-18 / 100` is `-1`; `std/core/Int.sw:153-158`; truncating
is `Int.tdiv`), and division by zero is already decided: `x / 0 = 0` and `x % 0 = x` on
`Nat` and every `Int` division (`docs/syntax.md:2534`; `docs/proposals/total-division.md`,
D2469 to D2473, built as SW-1640), and `Float`'s gives infinities and the NaN **[read]**.

**`Rat` today** (`std/Rat/Rat.sw`): `{ num: Int, den: Nat, denPos, reduced }`, lowest
terms, so `==` is equality of fields. `Rat.fraction n d [auto positive: 0 < d]` (`:129`),
`Rat.ofInt`, `Rat.ofNat`, `+ - *` and prefix `-` through `Add`, `Sub`, `Mul`, `Neg`
(`:473-484`), `Ord`, `Show` (`3/4`, `-1/2`, `5`; `:269`). `Rat.inv x [auto nonzero: x ≠
Rat.zero]` and `Rat.div` (`:299-304`) take a proof, which is the one division in std that
does **[read]**. With `x: Rat`, `x + 1` types the group as `Rat` (the operand without a
literal) and then fails on the `1` **[inferred]** from the ladder and `:369`.

**An operator can carry a proof.** The brief says an operator has nowhere to put a nonzero
proof. It has: `apply_def` inserts `auto` arguments after an operator's operands
(`numbers.rs:2333-2334`), and `Nat`'s `/` did exactly that (`[auto ok: d != 0]`,
`docs/proposals/integers.md:430-436`) until SW-1640 removed it **[read]**. So "proof or
total" is a real choice for `Rat`, and one the project has already tried both ways.

## 2. What other languages do

| Language | Whole numeral at a rational | Decimal literal | Fraction syntax | `/` on integers | Rational ÷ 0 |
|---|---|---|---|---|---|
| **Haskell** | `fromInteger`; any `Num` | `fromRational` of the exact value; any `Fractional`; an ambiguous type defaults through `(Integer, Double)` | `3 % 4` (a function in `Data.Ratio`) | no `/` on integers: `/` is `Fractional`'s, `div` (floor) and `quot` (truncate) are `Integral`'s | run-time error **[unverified]** |
| **Lean 4** | `OfNat` instance (`instance : OfNat Rat n`) | `OfScientific.ofScientific 123 true 2` for `1.23`: mantissa and exponent, exact; `Rat` has an instance; `Float`'s is the default | none: `(3 / 4 : Rat)` | same `/`: `Nat.div` floors | `div a 0 = 0`, `inv 0 = 0` |
| **Rocq** (`Q`) | number notation in `Q_scope` | number notation: decimals read exactly | `3 # 4` (a pair, not reduced; equality is a setoid) | `/` in `Z_scope` floors | `Qinv 0 = 0`; `Qmult_inv_r` asks `~ x == 0` |
| **Agda** stdlib | `+ 3 / 4` style, via `_/_` | none | `_/_ : ℤ → (d : ℕ) → .{{NonZero d}} → ℚ` | separate, also `NonZero` | proof: `_÷_ : (p q : ℚ) → .{{NonZero q}} → ℚ` |
| **Racket** (Scheme) | exact integers are rationals | **inexact** (`0.5` is a double); `#e0.5` reads as exact `1/2` | `1/2` is one token | `(/ 1 2)` is `1/2`, exact | error **[unverified]** |
| **Clojure** | integers | double; `1.5M` is a `BigDecimal` | `22/7` is one token | `(/ 2 3)` is the ratio `2/3` | error **[unverified]** |
| **Pyret** | exact | **exact**: `0.5` is the same number as `1/2`; `~0.5` is a rough (double) number | `1/3` is one number | exact | error |
| **Raku** | `Int` | **exact**: `0.1` is a `Rat`, so `.1 + .2 == .3` is `True` | `<3/2>` | `/` on two `Int`s is a `Rat` | a zero-denominator `Rat` that throws when used |
| **Python** | `Fraction(3)`; mixes with `int` | `float`; `Fraction('1.1')` and `Fraction(Decimal('1.1'))` are exact, `Fraction(1.1)` is `2476979795053773/2251799813685248` | none | `/` is true division (a float), `//` floors (PEP 238) | `ZeroDivisionError` |
| **Julia** | promotion: `3//5 + 1` is `8//5` | `Float64` | `3//4` (an operator) | `/` gives a float | `5//0` is allowed (an infinity, `1//0`); `0//0` is an error |
| **Swift** | `ExpressibleByIntegerLiteral` | `ExpressibleByFloatLiteral`, **through a binary float**: `let x: Decimal = 3.133` is 3.132999999999999488 | none | truncates | (no std rational) |
| **Rust** | no user literals; `Ratio::from_integer` | none | none; `Ratio::new(3, 4)` | truncates | `Ratio::new` panics on a zero denominator; `checked_div` gives `None` |

All rows **[cited]** except where marked; sources in §11.

### The pitfalls, and who fell in

1. **A decimal literal that silently becomes a binary float on its way to an exact type.**
   Swift's literal protocol hands the type a double, so an exact decimal type gets
   3.132999… from `3.133`; the issue has been open for years. Python's `Fraction(1.1)`
   is the same trap at run time, and its docs warn about it. Haskell and Lean avoid it by
   giving the type the literal's exact value (a `Rational`; a mantissa and exponent).
   *For us:* a decimal at `Rat` must be built from the literal's text. The text is there
   (`Tok::Float(text)`).
2. **The same text meaning different numbers at different types.** `0.1 + 0.2 == 0.3` is
   false at a double and true at a rational, in every language that has both. Raku and
   Pyret make the exact reading the default and mark the inexact one; Racket does the
   reverse (`#e`); Haskell and Lean let the type decide and default to a double. Nobody
   escapes: there are two number systems, and a literal has to pick.
3. **Defaulting surprises.** Haskell's `default (Integer, Double)` picks a type when the
   constraints leave it open, so adding a `/` somewhere can turn a whole computation into
   doubles without an error. Its rule also only fires for standard classes, so user
   classes get "ambiguous type" errors instead.
4. **One operator that floors on integers and is exact on fractions.** Python 2's `/` did
   this by *run-time* type; PEP 238's complaint was that a function tested with floats
   silently gave wrong answers for ints, and Python 3 split `/` from `//`. Haskell and
   Julia split by design. Lean, like C, Rust and Swift, keeps one `/` whose meaning follows
   the static type; `2 / 3 = 0` at `Nat` is a standing newcomer surprise there
   **[unverified]** but not a silent wrong answer in a typed program, since the operand
   types are fixed at compile time.
5. **Division by zero in a total language.** Three answers. Agda asks for a proof
   (`NonZero` instance arguments). Lean, Mathlib, Rocq and Isabelle define `x / 0 = 0`
   and put `y ≠ 0` on the theorems that need it; Buzzard's FAQ explains why this is
   consistent (it is a definition; the theorems of real division simply don't apply at 0)
   and why the proof-argument style was abandoned in practice ("I had to supply a proof
   ... every time the symbol appeared"). Julia admits `1//0` as an infinity, which gives
   up the field laws. `total-division.md` §2 surveys this for integers; the rationals of
   the same systems follow the same rule in each **[cited]**.
6. **Rationals that quietly stop being exact, or blow up.** Raku's `Rat` degrades to a
   double when a denominator passes 64 bits: a limit that chooses a different answer.
   Julia's `Rational{Int}` throws `OverflowError` instead (summing `1//i` for `i` to 50
   overflows), and `Rational{BigInt}` is exact and slow. Racket's guide warns that exact
   non-integers "can be much more expensive" than doubles. Exact rationals grow: the
   honest designs let them grow or fail, and never substitute an approximation.
7. **Literal typing against overloaded operators.** Haskell's `Num` ties literals to
   arithmetic (a type that wants numerals must define `*` and `abs`); Lean separated
   them (`OfNat`), at the price of a hook with no laws: `(5 : Fin 3)` is `2`, by `Nat.mod`
   **[cited]**. Stitchwort refuses the equivalent (`E-FIN-LITERAL`).
8. **Printing that doesn't read back.** Python prints `3/7`, which its *constructor*
   reads and its expression grammar reads as float division. Lean's `Repr` prints
   `(3 : Rat)/4` so that it reads back at the right type. Julia prints `3//4`, which
   does read back.

## 3. Whole numerals

**The problem.** `x + 1`, `2 * x`, `if x < 0`, `[1, 2, 3]` as a `List Rat`: each is an
error today. Elimination code is full of them.

**The change.** A whole numeral, or `-k`, where a `Rat` is expected is that number.
"Expected" means what it means for `Int` today: an annotation, a parameter's type, or
the other operands of the arithmetic group. Nothing else moves: with nothing saying the
type, a numeral is a `Nat`, as now. A `Rat` never mixes with a `Nat`, `Int` or `Float`
operand; `r + n` with `n: Int` is the usual mismatch, with a note naming `n.toRat` (as
`Float`'s names `Float.ofInt`).

**Two ways to build it.**

- **A. A rule for `Rat`,** beside `Fin`'s and `SafeInt`'s in `check_literal_with`. About
  thirty lines. Only `Rat` gains numerals.
- **B. A rule for rings:** where the expected type isn't one of the built-in number
  types and has a `CommutativeRing` instance, the numeral `k` is that instance's `ofNat
  k`, and `-k` is its negation. `Rat` gets numerals from its instance (SW-6219 stage 2);
  so do `Mod n` (`(3: Mod 7)`, `x * 2 + 1`) and any ring a program defines; and generic
  code can say `2 * x` for `[auto ring: CommutativeRing a]` where it now writes
  `CommutativeRing.ofNat 2 * x`.

**Recommendation: B** (D4002). The reasons:

1. *It is pinned by laws.* `ofNatZero` and `ofNatSucc` say `ofNat 3` is `1 + 1 + 1`
   (`CommutativeRing.sw:22-23`). Lean's `OfNat` and Swift's literal protocols are hooks
   with no laws; B can't make `3` mean anything but three. No new interface is needed.
2. *The type picks the numeral; the numeral never picks the type.* B is consulted only
   once the expected type is known, exactly where the mismatch error is raised today.
   No instance search chooses among types, so Haskell's defaulting surprises (pitfall 3)
   can't arise. The one default stays "`Nat` if nothing says".
3. *It answers the general question once.* Otherwise the next number type (`Complex`,
   polynomials, a user's matrices) needs its own lane in the elaborator. It also fits
   D3829's stance that literals are opt-in: a type opts in with `with literals`, or by
   proving it is a ring.
4. *`algebra` already reads `ofNat k` as the number k,* so goals with numerals at `Rat`
   and `Mod n` work with it from the start (`ring-algebra.md:138-139`, `:174`).

What B costs: about twice A's code, and one rough edge. `(150: Mod 100)` would be `50`,
by the ring's own meaning of 150, where `Fin` refuses an out-of-range numeral. I'd
accept that with a lint for a numeral at or above a known modulus (my call, in §9); it
is what `Mod.ofNat 150` already does, written shorter.

If Matt prefers A, `Rat` behaves identically; only `Mod n` and user rings wait.

**The term** (my call): `k` is `Rat.ofNat k` and `-k` is `Rat.neg (Rat.ofNat k)`, under
A or B, so `algebra` sees ring numerals; printed as `k` and `-k` (§7).

**How we'd know.** `examples/accept/rat-literals.sw`: `x + 1`, `2 * x - 3`, `x < 0`,
`([1, -2, 3]: List Rat)`, `let half: Rat := 1 / 2`; a theorem `∀ (x: Rat): (x + 1) * (x +
1) = x * x + 2 * x + 1 := algebra`. Reject examples: `r + n` with `n: Int` (the note),
`r + f` with `f: Float`.

## 4. Decimal numerals

**The problem.** Prices, probabilities and puzzle inputs are written in decimal. Today
`0.75` can only be a `Float`, where it happens to be exact, and `0.1` can only be a
`Float`, where it isn't: `0.1 + 0.2 = 0.30000000000000004` is a theorem in
`docs/syntax.md`. There is no way to write one tenth exactly except `Rat.fraction 1 10`.

**The change.** A decimal or exponent literal where a `Rat` is expected is that fraction
exactly: `0.75` is 3/4, `0.1` is 1/10, `1e-3` is 1/1000, `2.50` is 5/2. It is computed
from the literal's digits (mantissa over a power of ten, reduced), never by way of a
double. Every decimal literal is a rational, so at `Rat` none is refused for size the way
`1e400` is at `Float`; an absurd exponent (`1e99999999`) fails with the existing "too
large" resource error rather than hanging, and never rounds (D2543).

The group rule's step 2 changes from "a decimal literal makes the expression a `Float`"
to "... unless an operand with no literal in it is a `Rat`, which makes it a `Rat`". So
`r + 0.5` and `r < 0.25` work with `r: Rat`, and everything that is a `Float` today still
is. (Today `r + 0.5` would decide `Float` at step 2 and then fail on `r`,
`numbers.rs:1192-1197`.)

**What a decimal is when nothing says** (D4001). Two end states:

- **Float** (Lean, Haskell, Racket, Python, every mainstream language). `let x := 0.1`
  is a double, as now.
- **Rat** (Raku, Pyret). Exact unless marked. `0.1 + 0.2 == 0.3` is true with no
  annotation, and a double needs a marker or an annotation.

**Recommendation: Float.** A decimal with no type in sight is nearly always heading for
display, geometry or the JS boundary, where `Float` is the JS `number` and `Rat` is a
pair of big integers. Exact arithmetic that nobody asked for is the Racket guide's
warning and Raku's history (pitfall 6): sums of decimals grow denominators, and a
program gets slow with no error. And because groups wait for the rest of the
declaration, "nothing says" is rare in practice: `let h := 0.5` followed by `r + h`
makes `h` a `Rat` **[inferred]** from D2084's rule for `Int`; the stage tests it. The
cost of this choice is pitfall 2: `test "t" := 0.1 + 0.2 == 0.3` fails, and
`(0.1 + 0.2: Rat) == 0.3` passes. That is the truth about doubles, already in the
docs.

**Decimals at `Float` stay as they are:** correctly rounded, and inexact for most
literals. I considered refusing a `Float` literal that isn't exactly a double (as whole
numerals at `Float` are refused, `float.md` §2.3); it would refuse `0.1`, which makes
`Float` unusable. No change.

**The term** (my call): the reduced record itself, `{ num = 3, den = 4, denPos =
byComputing, reduced = byComputing }`, as a `SafeInt` numeral is built
(`numbers.rs:555-604`), so a literal costs nothing to evaluate and the kernel checks
`gcd 3 4 = 1` by computing. A decimal that is whole (`2.0` at `Rat`) uses the whole
numeral's term.

**How we'd know.** `theorem tenths: (0.1 + 0.2: Rat) = 0.3 := byComputing`; `(0.75: Rat)
== Rat.fraction 3 4`; `(1e-3: Rat).den == 1000`; `(2.50: Rat) == 5 / 2`; a 40-digit
decimal survives exactly (the Swift bug, pitfall 1, as a test); `examples/accept/
float-literals.sw` unchanged.

## 5. `/` on `Rat`, and fraction syntax

**The problem.** A half is `Rat.fraction 1 2`; dividing a row by its pivot is
`x.div pivot`. Neither reads as arithmetic, and `x.div y` nests badly in a formula.

**The change.** `/` works where the group's type is `Rat`, and is `Rat.div`: exact. With
§3, a fraction needs no syntax of its own: `1 / 2` where a `Rat` is expected is a half,
because both numerals are `Rat`s and the `/` is `Rat`'s. `%` on `Rat` is refused ("`%`
isn't defined on `Rat`", the existing message for an operator a number type lacks,
`numbers.rs:2255-2262`). No `Div` or `Field` interface is added: `Rat` joins the
operator table as `Float` did. An interface is right when a second field type exists
(the SW-6219 lane's recommendation, which I agree with); under D3999 it would be
`CommutativeRing` plus `inv`, `inv 0 = 0` and `x ≠ 0 → x * inv x = 1`, Mathlib's shape.

**Should `Nat` and `Int` keep `/`?** (D4000) With `Rat`, the same `/` floors at `Nat`,
is Euclidean at `Int`, and is exact at `Rat` and (nearly) at `Float`. Alternatives:

- **Rename integer division** to `//` (Python 3) or a word (`div`, Haskell). Then `/`
  always means "true" division and `7 / 2` at `Nat` is an error with a note.
- **Keep it** (Lean, Rust, C, Swift): `/` is the type's division.

**Recommendation: keep it.** Python's problem was dynamic: the operand types, and so
the operation, were only known at run time. Here the type is fixed where the expression
is checked, there is no implicit conversion, and hovers and goals show it. `/` on `Nat`
is in constant use in AoC and std (halving, indexing, digit arithmetic), and already
shares its symbol with `Float`'s exact-ish `/`. The remaining trap is small and
specific: an expression of literals only, with nothing saying its type, defaults to
`Nat`, so `IO.print (1 / 2)` prints `0`. That gets a lint (§12): a `/` between two
numerals that doesn't divide evenly, whose `Nat` type came only from the default,
"this is `0`: `Nat` division rounds down; write `(1 / 2: Rat)` or `0.5`".

**Fraction syntax** (D4003). Three options beyond "none":

- **`3/4` as one token** (Clojure, Racket, Pyret). It can't work here: `n/2` and `6/3`
  are ordinary divisions, and the formatter spaces operators, so `3/4` and `3 / 4`
  would have to differ in meaning by whitespace.
- **`3 // 4`** (Julia) or `3 % 4` (Haskell): an operator from two `Int`s to a `Rat`. It
  would decide the type with nothing expected (`let h := 3 // 4`) and convert variables
  (`n // d`). It is `Rat.fraction` as an operator. It costs a token in both lexers, an
  entry in the self-hosted formatter's proved operator list
  (`tools/fmt/src/Fmt/OperatorList.sw:9`, in slice 1), and a zero-denominator story of
  its own.
- **None:** `1 / 2` at an expected `Rat`; `(1 / 2: Rat)` or `Rat.fraction n d` otherwise.

**Recommendation: none.** `/` at `Rat` covers every fraction written among `Rat`s, and
an annotation covers the rest. A second spelling would earn its keep only for integer
variables, where `Rat.fraction n d` and `n.toRat / d.toRat` already serve.

**How we'd know.** `let half: Rat := 1 / 2`; `xs.map (x => x / 3)` for `xs: List Rat`;
`(7 / 2: Rat) == 3.5`; `7 / 2 == 3` still a `Nat` test; reject: `r % 2` at `Rat`.

## 6. Dividing a `Rat` by zero

**The problem.** `Rat.div` and `Rat.inv` take `[auto nonzero: y ≠ Rat.zero]`
(`Rat.sw:299-304`). For a closed divisor `auto` decides it. For a variable the caller
must be inside `if nonzero: y ≠ Rat.zero then …`, or thread a hypothesis to the call;
`(a - b) / (c - d)` needs a named test of `c - d` first. This is the cost SW-973 and
SW-741 recorded for `Nat` before D2469.

**The options.**

- **P. Keep the proof,** and have `/` insert it (possible, §1). Agda's rule. A zero
  divisor is a compile-time error everywhere, proved code or not. Every division site
  pays, and terms carry proofs.
- **T. Total: `x / 0 = 0`, `Rat.inv 0 = 0`.** Lean core's `Rat` ("Note: `div a 0 = 0`"),
  Mathlib's fields, Rocq's `Q`, Isabelle. `Rat.mulInv` and friends keep `x ≠ 0` as
  `[auto nonzero: …]`; `(x.inv).inv = x`, `(x * y).inv = x.inv * y.inv` and `x / y = x *
  y.inv` hold with no hypothesis **[inferred]**, checked by hand at 0.
- **O. `Option Rat`.** Honest, and unusable in a formula; right as a named extra
  (`Rat.divChecked`, like `Int.toNatChecked`), wrong as the operator.
- **I. An infinity** (`1//0`, Julia). Breaks `reduced`'s one-form-per-number and the
  ring laws. No.

**Recommendation: T** (D3999), plus `Rat.divChecked: Rat → Rat → Option Rat` for code
that wants to branch. The argument is `total-division.md` §4's, unchanged: the
obligation belongs where it does work, on a claim about the result; Stitchwort already
made this choice for `Nat`, `Int` (all six divisions, Q3: "one rule for every division
is easier to remember") and, differently, `Float`; and a `Rat` `/` that alone demanded
a proof would be the exception a user has to learn. The solver loses nothing it relies
on: elimination tests its pivot anyway, and its correctness proof will need `pivot ≠ 0`
for `x / pivot * pivot = x`, which is where the hypothesis is asked for.

What T gives up: in code with no proofs, dividing by a zero `Rat` gives `0` instead of
an error at compile time. That is the loss Matt accepted in Q1 for integers. The lint
of §5 also flags a literal zero divisor (`x / 0`), at any number type.

This reverses part of SW-6219 stage 1, merged today, whose ticket said "division
refusing zero". I found no decision of Matt's behind that wording; if there is one,
D3999 reopens it with the evidence above.

## 7. Goals, hovers and printing

**The problem.** If a goal prints a `Rat` as its record, or `x / y` as `Rat.div x y`,
the proof state stops looking like the program. How closed `Rat`s print in goals today
I did not run (paper lane); by the general rule for records it is the fields
**[inferred]**.

**The change.**

- **Superseded by D4005 (7 Dec 2026, docs/proposals/rat-default-decimals.md §4.4, SW-6236):
  a `Rat` whose decimal form ends now prints as that decimal (`0.75`, `-0.5`), others
  as `1/3`, whole numbers as `5`; "one form always" below no longer holds.**
  `${x}`, `IO.print` and `Show` stay as SW-6219 made them: `3/4`, `-1/2`, `5`. With §3
  and §5 this form now reads back wherever a `Rat` is expected (`-1/2` is `(-1) / 2`,
  since prefix minus binds tighter than `/`, `docs/syntax.md:2536`), as `3` does for an
  `Int`. One form always: never a decimal for some values and a fraction for others.
- Goals, hovers and messages show a closed `Rat` the same way, `3/4` or `5`, and print
  `Rat.div x y` as `x / y`, `Rat.ofNat k` as `k`, as `Float.add x y` prints as `x + y`
  (`docs/syntax.md:3906`). `3/4` the value and `3 / 4` the call are equal by computing,
  so showing both alike misleads nobody.
- A numeral's hover gives its type, `Rat`, which is what tells `7 / 2` at `Rat` from
  `7 / 2` at `Nat`. The "defaulted to `Nat`" note (`explain_default`,
  `numbers.rs:625`) already explains the other case.
- Not now, as std tickets (§12): `Rat.ofText` (reads `3/4`, `-2` and `0.75`; Python's
  constructor accepts the same three), `Rat.toDecimalText (places := n)` with a stated
  rounding, `Float.toRat` (every finite double is a rational; `None` for the NaN and
  infinities; its doc must show `Float.toRat 0.1`, pitfall 1) and `Rat.toFloat`.

## 8. Questions for Matt

- **D3999: Make `Rat`'s division total, `x / 0 = 0` and `Rat.inv 0 = 0`, as `Nat`'s and
  `Int`'s are, replacing stage 1's proof argument?** [rec: yes. One rule for every
  division (D2469 to D2473); the lemmas that need `y ≠ 0` ask for it; `Rat.divChecked`
  for code that wants an `Option`. Lean, Mathlib, Rocq and Isabelle do the same for
  rationals. Cost: an unproved program dividing by a zero `Rat` gets `0`, not a compile
  error.]
- **D4000: `/` on `Rat` is exact, and `/` on `Nat` and `Int` keeps its name and
  meaning?** [rec: yes. Types are static, so this isn't Python 2's trap; the one real
  trap, a literal-only `1 / 2` defaulting to `Nat`, gets a lint. The alternative is
  renaming integer division to `//`.]
- **D4001: A decimal numeral is exact where a `Rat` is expected, and a `Float` when
  nothing says?** [rec: yes. Exact at `Rat` is the point (`(0.1 + 0.2: Rat) == 0.3`);
  `Float` as the default matches the JS boundary and every mainstream language, and
  avoids exact arithmetic nobody asked for. The alternative, decimals default to `Rat`
  (Raku, Pyret), would change what `let x := 0.1` means.]
- **D4002: Whole numerals at every type with a `CommutativeRing` instance (so `Mod n`
  and users' rings too), not only `Rat`?** [rec: yes. The numeral's meaning is fixed by
  the interface's laws, the type always picks the numeral and never the reverse, and
  the next number type needs no elaborator work. Rough edge: `(150: Mod 100)` is `50`,
  with a lint. Saying no costs `Rat` nothing.]
- **D4003: No fraction literal syntax: neither a `3/4` token nor a `3 // 4`
  operator?** [rec: none. `1 / 2` at an expected `Rat` is the fraction; no new token
  means neither formatter and no proved `tools/fmt` slice changes.]

Each stands alone, except that D4000 "yes" is what makes D4003's "none" comfortable.

## 9. Calls I made

- Terms: `Rat.ofNat k` for whole numerals (so `algebra` reads them); the reduced record
  with `byComputing` proofs for other decimals.
- No implicit conversion to `Rat` from `Nat`, `Int` or `Float`, as between the others.
- No `Div` or `Field` interface until a second field type wants one.
- `%` on `Rat` is refused, not defined as a remainder.
- `Rat` joins the elaborator's number kinds the way `Float` did: a library type found
  by its registered identity, never by name, so a user's own `Rat` is unaffected.
- No automatic degrading or rounding anywhere, and no size limit on a `Rat`; a literal
  too large to build is the existing resource error (D2543).
- Number patterns on `Rat` (`match r with | 0 => …`) are out; use `==`.
- A `new` type over `Rat` `with literals` should work through the existing recursion
  (`numbers.rs:284-297`) **[inferred]**; `with arithmetic` over `Rat` is a backlog
  ticket, not part of this.
- The lint for `(k: Mod n)` with `k ≥ n` known, rather than an error, under D4002.

## 10. The formatters

The recommendation adds no token, operator, keyword or grammar rule: numerals, decimal
literals and `/` are all read and printed today by both formatters (`Num` and `Float`
are slice 1 atoms, `tools/fmt/src/Fmt/Grammar1.sw:93-97`; `/` is in
`OperatorList.sw:9`) **[read]**. So `crates/fmt` (frozen, D3677) and `tools/fmt`, its
slices and its proofs are untouched, and nothing moves into or out of a slice. Either
rejected syntax would change that: a `3/4` token changes both lexers and slice 1's
atoms; `//` adds to the proved operator list. Both would be scope questions for Matt
(D3688, D3704) on top of D4003.

## 11. Sources

Read on 7 December 2026.

1. Haskell 2010 Report, §6.4.1 (literals are `fromInteger` and `fromRational`), §6.4.2
   (`/` is `Fractional`'s; `quot` truncates toward zero, `div` toward negative
   infinity). <https://www.haskell.org/onlinereport/haskell2010/haskellch6.html>
2. Haskell 2010 Report, §4.3.4 (defaulting; `default (Integer, Double)`).
   <https://www.haskell.org/onlinereport/haskell2010/haskellch4.html>
3. `Data.Ratio`, base 4.22 (`%`, `Rational`).
   <https://hackage-content.haskell.org/package/base-4.22.1.0/docs/Data-Ratio.html>
4. Lean 4 source, `src/Init/Data/Rat/Basic.lean`, master (`structure Rat`; "Note: `inv 0
   = 0`", "Note: `div a 0 = 0`"; `instance : OfScientific Rat`; `instance : OfNat Rat
   n`; `Repr` as `(3 : Rat)/4`).
   <https://github.com/leanprover/lean4/blob/master/src/Init/Data/Rat/Basic.lean>
5. Lean 4 source, `src/Init/Data/OfScientific.lean`, master (`instance : OfScientific
   Float` with `@[default_instance mid+1]`).
   <https://github.com/leanprover/lean4/blob/master/src/Init/Data/OfScientific.lean>
6. Lean language reference, "Numeric Literals" (`1.23` is `OfScientific.ofScientific
   123 true 2`; no separate integer literals).
   <https://lean-lang.org/doc/reference/latest/Terms/Numeric-Literals/>
7. Lean language reference, "Natural Numbers" (`Nat.div`: "Division by `0` returns
   `0`"; `Fin`'s `OfNat` uses `Nat.mod`).
   <https://lean-lang.org/doc/reference/latest/Basic-Types/Natural-Numbers/>
8. Kevin Buzzard, "Division by zero in type theory: a FAQ", Xena, 5 July 2020.
   <https://xenaproject.wordpress.com/2020/07/05/division-by-zero-in-type-theory-a-faq/>
9. Rocq stdlib `QArith_base` (9.0): `Record Q`, `#`, `Qeq` a setoid equality, `Qinv` of
   0 is `0#1`, `Qmult_inv_r`, number notation for `Q`.
   <https://rocq-prover.org/doc/V9.0.0/stdlib/Stdlib.QArith.QArith_base.html>
10. Agda standard library, `Data.Rational.Base`, master (`record ℚ`, `_/_`, `1/_`,
    `_÷_` with `NonZero` instance arguments).
    <https://github.com/agda/agda-stdlib/blob/master/src/Data/Rational/Base.agda>
11. The Racket Guide, "Numbers" (exact and inexact; `#e0.5` reads as `1/2`; cost of
    exact non-integers). <https://docs.racket-lang.org/guide/numbers.html>
12. Clojure reference, "The Reader" ("Ratios are supported, e.g. `22/7`"; `M` suffix)
    and "Data Structures" (`(/ 2 3)` is `2/3`). <https://clojure.org/reference/reader>,
    <https://clojure.org/reference/data_structures>
13. Pyret documentation, "Numbers" (Exactnums and Roughnums; `0.5` is `1/2`; `~`).
    <https://pyret.org/docs/latest/numbers.html>
14. Raku documentation, "Numerics" (`0.1` is a `Rat`; `.1 + .2 == .3`; degrading to
    `Num` past a 64-bit denominator; `FatRat`; zero-denominator rationals; `<3/2>`).
    <https://docs.raku.org/language/numerics>
15. Python `fractions` documentation (`Fraction(1.1)`, `Fraction(Decimal('1.1'))`,
    `ZeroDivisionError`, formatting). <https://docs.python.org/3/library/fractions.html>
16. PEP 238, "Changing the Division Operator". <https://peps.python.org/pep-0238/>
17. Julia manual, "Complex and Rational Numbers" (`//`, reduction, `5//0`, `0//0`,
    `3//5 + 1`). <https://docs.julialang.org/en/v1/manual/complex-and-rational-numbers/>
18. Julia Discourse, on `Rational{Int}` overflow (found by search; forum threads, not
    the manual). <https://discourse.julialang.org/t/surprise-with-rational/88694>,
    <https://discourse.julialang.org/t/sum-of-rationals/87581>
19. Swift: SR-3317 (precise decimal literals; duplicate of SR-920, the literal
    protocols' redesign), and the forum thread with the `3.133` example (found by
    search; I did not open SR-920 itself). <https://github.com/swiftlang/swift/issues/45905>,
    <https://forums.swift.org/t/parsing-decimal-values-from-json/6906/8>
20. Rust `num-rational`, `Ratio` (`new` "Panics if `denom` is zero"; `checked_div`).
    <https://docs.rs/num-rational/latest/num_rational/struct.Ratio.html>

In this repository: `docs/proposals/total-division.md` (D2469 to D2473, and its survey
of division by zero), `integers.md` ("Literals", "Numeric expressions"), `float.md`
§2.3 and §2.4, `ring-algebra.md` §3, `docs/reviews/constraint-solver-review.md` (Matt's
decisions of 7 Dec 2026).

## 12. Tickets to file

In order. Stages 1 and 2 need D3999 to D4001; stage 3 needs D4002.

1. **Std: total `Rat` division** (Sonnet, 30 min; after SW-6219 stage 2 merges, same
   file). `Rat.inv` and `Rat.div` without the proof, `inv 0 = 0`; lemmas `Rat.invZero`,
   `Rat.divZero`, `Rat.mulInv [auto nonzero]`, `Rat.divMul [auto nonzero]`,
   `Rat.invInv`, `Rat.divEqMulInv`; `Rat.divChecked`; docs. Tests: `check --std` of
   `std/Rat/Rat.sw` only.
2. **Elaborator: numerals and `/` at `Rat`** (Opus, core language, 60 min). Whole,
   negative and decimal numerals at an expected `Rat`; step 2 of the group ladder; `/`
   to `Rat.div`; `%` refused; the `n.toRat` note; `docs/syntax.md` ("Numbers", the
   `Rat` paragraph, the operator table), the guide's numbers chapter. Tests by name:
   new `examples/accept/rat-literals.sw` and `examples/reject/rat-literal-*.sw`, and
   the existing `float-literals`, `int-literals`, `safe-literals`,
   `operators-numeric-only`, `int-binding-nat` examples; hash snapshots re-recorded if
   any term moves (none should).
3. **Elaborator: numerals at any `CommutativeRing`** (Opus, 45 min; only if D4002).
   `Mod n` and a user ring in `examples/accept/ring-literals.sw`; generic `2 * x`;
   `algebra` on a goal with numerals at `Mod 7`; the `Mod` lint; docs. Existing
   `mod-arith` example by name.
4. **Printing `Rat` in goals and hovers** (Sonnet, 40 min). Closed values as `3/4`,
   `Rat.div` as `/`, `Rat.ofNat k` as `k`; a goals example
   (`examples/goals/rat-goal.sw`).
5. **Lint: literal division that loses something** (DeepSeek, 30 min). A `/` of two
   numerals that doesn't divide evenly where `Nat` came from the default; a literal
   zero divisor of `/` or `%` at any number type. Accept and reject examples.
6. **Std: `Rat` conversions** (Sonnet, 45 min). `Rat.ofText`, `Rat.toDecimalText`,
   `Float.toRat`, `Rat.toFloat`, `Rat.floor`/`ceil`/`round` to `Int`.
7. **Finding to check: `Rat` at an `export`** (Opus, 30 min, read first). A proof field
   in a record checks nothing at the JS boundary (D702, `docs/syntax.md` "Numbers in an
   `export`"), so an exported function taking a `Rat` could be handed `{ num: 1n, den:
   0n }` or an unreduced pair, breaking `==`. Not verified; if true, `Rat` needs a
   checked codec as `SafeNat` has, or exports refuse it.
   **Checked (SW-6230): not a hole.** D702's sentence is about proofs inside a program;
   at the boundary a record's proof fields are re-established by their decision
   procedures (records.md §11.3), and `Rat`'s two (`0 < den`, the gcd equation) have
   them, so `{ num: 1n, den: 0n }` and `{ num: 2n, den: 4n }` are refused with
   `StitchwortInputError` naming the argument and field, nested ones with their path.
   Test: `extract::rats_are_checked_at_the_boundary`; `docs/syntax.md` now says so.
8. **Backlog:** `with arithmetic` over `Rat`; number patterns on `Rat`; a `Field`
   interface when a second field arrives.
