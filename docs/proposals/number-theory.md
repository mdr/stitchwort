# SW-5900: std's elementary number theory, for day 4's transform search

Paper lane, Fable, 4 Dec 2026. Decides what to prove; SW-5901 to SW-5906 prove it.

## Summary

- The proposed route is right and stays six stages. Three changes:
  1. **`searchFrom` cannot be proved total as written.** It loops for ever
     when `size` is 0 or any odd number from 3 up. It needs a hypothesis that
     `size` is a power of two (D3953).
  2. **No multiplicative order.** Stage 5 needs only "x^(2^k) = −1 mod an
     odd prime p gives p = c·2^(k+1) + 1", which follows from Fermat without
     defining an order. Drop the order from stage 3.
  3. **The stage 5 theorem carries an explicit upper limit on the prime**, a
     named function of `k` and `bound`, because a `decreasing` measure has to
     be a number computed from the arguments.
- A route that avoids stage 4 (polynomials, Lagrange) exists but saves
  little, about 30 to 45 minutes of agent time out of about 6 hours, and
  leaves std without the root bound. Recommended: keep stage 4 (D3952).
- Ring laws go in now as plain lemmas. They don't wait for SW-5871.
- Every statement below elaborates against main's std (probe: a scratch copy
  of std plus one file, `byComputing` as the failing placeholder).

## 1. What day 4 needs

The code is the AoC session's uncommitted
`/Users/matt/repos/mdr/stitchwort/aoc/src/Aoc/Year2026/Day04/Periodicity/Transform.sw`
(12:08 on 4 Dec). Main's copy still has the fixed modulus 998244353 and
neither function.

**`rootFrom modulus size bound base`** is already total (`decreasing modulus
- base`) and returns an `Option`. Only `searchFrom` and its callers are
`{Partial}`. So the task is one termination proof, for `searchFrom`, and
"`rootFrom` succeeds" is a lemma inside it.

`rootFrom p size bound 2` returns the first `g` in `[2, p)` whose candidate
`suits`, which means all three of:

| Test in `suits` | Holds because |
|---|---|
| `bound < p` | `p = multiple * size + 1` with `multiple ≥ bound / size + 1` (`Nat.ltMulDivSucc`, in std) |
| `size == 1 ∨ (g^((p−1)/size))^(size/2) = −1` | for even `size` dividing `p − 1` this is exactly `g^((p−1)/2) = −1` (`Mod.powMul`) |
| `Mod.inv (ofNat size)` is `Some` | `0 < size < p`, `p` prime (`Mod.invPrime`) |

So for a prime `p = c·size + 1` with `size` even, `rootFrom` succeeds if and
only if some `g` in `[2, p)` has `g^((p−1)/2) = −1`. "Some `g < p` is a
non-residue" is enough, in the form "some `g` has `g^((p−1)/2) = −1`":
- `g = 0` gives 0 and `g = 1` gives 1, neither is −1 for odd `p`, so a
  witness anywhere in `[0, p)` is in `[2, p)`. The statement below gives
  `2 ≤ g` directly.
- Euler's criterion is not needed in full. No statement mentions squares.
- "First `g` found" is an induction on `p − base`: if a suiting `g` with
  `base ≤ g < p` exists, the result is `Some`. Day 4's own lemma.

For `size = 1` any prime `p ≥ 3` works with `g = 2`. `p = 2` fails, because
`rootFrom 2 1 bound 2` tests `3 ≤ 2` and returns `None`.

**`searchFrom` does not terminate for every `size`:**
- `size = 0`: the candidate is always 1, never prime.
- `size` odd, 3 or more: `ω = g^((p−1)/size)` has `ω^size = 1` by Fermat.
  The test wants `ω^((size−1)/2) = −1`, so `ω^(size−1) = 1`, so `ω = 1`, so
  `1 = −1`, so `p = 2`, which is not `c·size + 1`. No prime ever suits.
- `size` even but not a power of two: it does terminate, but the proof needs
  primes ≡ 1 mod an arbitrary `n` (cyclotomic polynomials, Mathlib's
  `Nat.exists_prime_gt_modEq_one`). Out of reach here.

`correlate` only passes `Nat.nextPowerOfTwo …`, which is `Nat.pow 2
(Nat.ceilLog2 n)` by definition, so the hypothesis costs the caller one
`byComputing`. See D3953.

**The measure.** Std has no search-with-a-proof-of-existence (Lean's
`Nat.find`), and I didn't find a way for a `decreasing` measure to use an
`∃` witness. So the measure is `limit − candidate` for an explicit `limit`,
with an invariant passed along as a proof parameter: "some `c ≥ multiple`
has `c·size + 1 ≤ limit` prime with a root". When the current candidate
fails, the witness isn't `multiple`, so it is at least `multiple + 1`.
That is why `Nat.existsPrimeOneModPowTwoBelow` (stage 5) states a limit.
The limit is astronomically large and never computed.

### A cheaper route that skips stage 4

Pick the prime so that the witness is explicit. For `k ≥ 2`, take `x = 3z²`
with `z` the product of the odd numbers up to `bound`. Then `x ≡ 3 mod 8`,
`(x^(2^(k−1)) + 1) / 2 ≡ 1 + 2^k mod 2^(k+1)`, so one of its prime factors
`q` is not `≡ 1 mod 2^(k+1)`. That `q` is `m·2^k + 1` with `m` odd, and
`x^((q−1)/2) = (−1)^m = −1`, so `x mod q` is the witness.

It needs a 2-adic lemma (`x^(2^j) ≡ 1 + 2^(j+2) mod 2^(j+3)`), a lemma that
a product of numbers `≡ 1 mod m` is `≡ 1 mod m`, and separate cases for
sizes 1, 2 and 4 or more. Estimated 60 min of extra work in stages 5 and 6
against 90 min for stage 4, so it saves 30 to 45 min, and the lemmas are
one-off. Stage 4 gives std the root bound, which cyclic groups, primitive
roots and Euler's criterion all build on. Not recommended.

Nothing weaker works for `searchFrom` itself: any termination proof needs
infinitely many primes `≡ 1 mod 2^k`, so stages 1 to 3 and 5 are fixed.

## 2. Public statements

Conventions, from the existing files:
- Divisibility is `Nat.divides d n`, a `Bool` that reads as `∃ t, n = t * d`.
  Std has no `∣` operator.
- `Mod` lemmas are implicit in the modulus, `[n: Nat]`, or `[p: Nat]` with
  an explicit `(prime: Nat.Prime p)`. `Mod.size p` is `p` for `p ≠ 0`.
- Mathlib names marked * were checked today by GitHub code search of
  leanprover-community/mathlib4. The rest are from memory; check before
  quoting them in docs.

### Stage 1: `crates/elab/src/std/Nat/Prime.sw` (new)

```stitchwort
--| `p` is prime: at least 2, and divisible only by 1 and itself.
def Nat.Prime (p: Nat): Prop := 2 ≤ p ∧ ∀ (d: Nat) => Nat.divides d p → d = 1 ∨ d = p

@[reading]
theorem Nat.isPrimeIff ∀ (n: Nat): Nat.isPrime n = True ↔ Nat.Prime n
theorem Nat.existsPrimeFactor ∀ (n: Nat) (big: 2 ≤ n): ∃ (p: Nat) => Nat.Prime p ∧ Nat.divides p n
theorem Nat.existsPrimeAbove ∀ (bound: Nat): ∃ (p: Nat) => Nat.Prime p ∧ bound < p
theorem Nat.primeDividesMul ∀ (p a b: Nat) (prime: Nat.Prime p) (h: Nat.divides p (a * b)):
    Nat.divides p a ∨ Nat.divides p b
theorem Nat.gcdPrime ∀ (p a: Nat) (prime: Nat.Prime p) (h: Nat.divides p a = False): Nat.gcd a p = 1
```

In `Nat/Divides.sw`, beside `Nat.extendedGcd` and `Nat.factorial`'s users:

```stitchwort
theorem Nat.dividesFactorial ∀ (k n: Nat) (positive: 1 ≤ k) (within: k ≤ n): Nat.divides k (Nat.factorial n)
theorem Nat.extendedGcdGcd ∀ (a b: Nat): (Nat.extendedGcd a b).gcd = Nat.gcd a b
theorem Nat.extendedGcdBezout ∀ (a b: Nat):
    (Nat.extendedGcd a b).left * a.toInt + (Nat.extendedGcd a b).right * b.toInt = (Nat.gcd a b).toInt
```

| Name | Mathlib |
|---|---|
| `Nat.Prime` | `Nat.Prime`, in the form of `Nat.prime_def` |
| `Nat.isPrimeIff` | `Nat.decidablePrime` (the decision procedure is the instance) |
| `Nat.existsPrimeFactor` | `Nat.exists_prime_and_dvd` |
| `Nat.existsPrimeAbove` | `Nat.exists_infinite_primes` * |
| `Nat.primeDividesMul` | `Nat.Prime.dvd_mul` |
| `Nat.gcdPrime` | `Nat.Coprime` of `Nat.Prime.coprime_iff_not_dvd` |
| `Nat.dividesFactorial` | `Nat.dvd_factorial` * |
| `Nat.extendedGcdGcd`, `Bezout` | `Nat.xgcd`, `Nat.gcd_eq_gcd_ab` |

The two `extendedGcd` lemmas are here, not in stage 3, because they are pure
`Nat` and `Int`. Std's `Nat.gcdBezout` is about `Nat.gcd` only and says
nothing of the function `Mod.inv` calls. `Nat.primeDividesMul` is Euclid's
lemma, from `Nat.gcdBezout`.

### Stage 2: `crates/elab/src/std/Mod/Ring.sw` (new)

```stitchwort
theorem Mod.mulComm ∀ [n: Nat] (i j: Mod n): i * j = j * i
theorem Mod.mulAdd ∀ [n: Nat] (i j k: Mod n): i * (j + k) = i * j + i * k
theorem Mod.addMul ∀ [n: Nat] (i j k: Mod n): (i + j) * k = i * k + j * k
theorem Mod.mulZero ∀ [n: Nat] (i: Mod n): i * Mod.zero = Mod.zero
theorem Mod.mulNeg ∀ [n: Nat] (i j: Mod n): i * (-j) = -(i * j)
theorem Mod.ofNatAdd ∀ [n: Nat] (x y: Nat): (Mod.ofNat (x + y): Mod n) = Mod.ofNat x + Mod.ofNat y
theorem Mod.ofNatMul ∀ [n: Nat] (x y: Nat): (Mod.ofNat (x * y): Mod n) = Mod.ofNat x * Mod.ofNat y
theorem Mod.ofNatEqZero ∀ [n: Nat] (x: Nat): (Mod.ofNat x: Mod n) = Mod.zero ↔ Nat.divides (Mod.size n) x
theorem Mod.powSucc ∀ [n: Nat] (base: Mod n) (e: Nat): Mod.pow base (e + 1) = base * Mod.pow base e
theorem Mod.powOne ∀ [n: Nat] (base: Mod n): Mod.pow base 1 = base
theorem Mod.powAdd ∀ [n: Nat] (base: Mod n) (e f: Nat): Mod.pow base (e + f) = Mod.pow base e * Mod.pow base f
theorem Mod.powMul ∀ [n: Nat] (base: Mod n) (e f: Nat): Mod.pow base (e * f) = Mod.pow (Mod.pow base e) f
theorem Mod.mulPow ∀ [n: Nat] (i j: Mod n) (e: Nat): Mod.pow (i * j) e = Mod.pow i e * Mod.pow j e
theorem Mod.onePow ∀ [n: Nat] (e: Nat): Mod.pow (Mod.one: Mod n) e = Mod.one
theorem Mod.ofNatPow ∀ [n: Nat] (x e: Nat): (Mod.ofNat (Nat.pow x e): Mod n) = Mod.pow (Mod.ofNat x) e
```

Mathlib: `mul_comm`, `mul_add`, `add_mul`, `mul_zero`, `mul_neg`,
`Nat.cast_add`, `Nat.cast_mul`, `ZMod.natCast_eq_zero_iff`, `pow_succ'`,
`pow_one`, `pow_add`, `pow_mul`, `mul_pow`, `one_pow`, `Nat.cast_pow` (all
from memory). The existing lemmas are stated with `Mod.add i j`; `i + j` is
the same term through the instance, so either spelling is fine; the lane
keeps one.

`Mod.powSucc` is the one that matters: `Mod.pow` squares repeatedly, and
every other power law is an easy induction once `powSucc` hides that.

### Stage 3: `crates/elab/src/std/Mod/Field.sw` (new)

```stitchwort
theorem Mod.invSome ∀ [n: Nat] (i j: Mod n) (h: Mod.inv i = Some j): i * j = Mod.one
theorem Mod.invIsSome ∀ [n: Nat] (i: Mod n): (Mod.inv i).isSome = (Nat.gcd i.value (Mod.size n) == 1)
theorem Mod.invPrime ∀ [p: Nat] (prime: Nat.Prime p) (i: Mod p) (nonzero: i ≠ Mod.zero):
    ∃ (j: Mod p) => Mod.inv i = Some j ∧ i * j = Mod.one
theorem Mod.mulEqZero ∀ [p: Nat] (prime: Nat.Prime p) (i j: Mod p) (h: i * j = Mod.zero):
    i = Mod.zero ∨ j = Mod.zero
theorem Mod.mulCancelLeft ∀ [p: Nat] (prime: Nat.Prime p) (i j k: Mod p) (nonzero: i ≠ Mod.zero) (h: i * j = i * k):
    j = k
theorem Mod.squareEqOne ∀ [p: Nat] (prime: Nat.Prime p) (i: Mod p) (h: i * i = Mod.one):
    i = Mod.one ∨ i = -Mod.one
--| Fermat's little theorem.
theorem Mod.powPrimeSubOne ∀ [p: Nat] (prime: Nat.Prime p) (i: Mod p) (nonzero: i ≠ Mod.zero):
    Mod.pow i (p - 1) = Mod.one
theorem Mod.powGcd ∀ [n: Nat] (i: Mod n) (e f: Nat) (he: Mod.pow i e = Mod.one) (hf: Mod.pow i f = Mod.one):
    Mod.pow i (Nat.gcd e f) = Mod.one
```

| Name | Mathlib |
|---|---|
| `Mod.invSome`, `Mod.invIsSome` | `ZMod.mul_inv_eq_gcd` |
| `Mod.invPrime` | `ZMod.mul_inv_of_unit`; the `Field (ZMod p)` instance |
| `Mod.mulEqZero` | `mul_eq_zero` |
| `Mod.mulCancelLeft` | `mul_left_cancel₀` |
| `Mod.squareEqOne` | `sq_eq_one_iff_of_ne`-style; `mul_self_eq_one_iff` |
| `Mod.powPrimeSubOne` | `ZMod.pow_card_sub_one_eq_one` * |
| `Mod.powGcd` | `pow_gcd_eq_one` (not found by today's search; may be a `lemma`) |

No `Mod.order`. An order (the least `k > 0` with `g^k = 1`) is a search with
an existence proof, the same difficulty as day 4's own. `Mod.powGcd` gives
everything "order divides" would here: it is Euclid's algorithm on the
exponents (`x^a = 1` and `x^b = 1` give `x^(a % b) = 1`), needs no inverses,
and holds in any modulus. An order can come later, on top of it.

### Stage 4: `crates/elab/src/std/Mod/Roots.sw` (new)

```stitchwort
--| The value at `x` of the polynomial with these coefficients, highest power first (Horner's rule).
def Mod.evalPoly [n: Nat] (x: Mod n) (coefficients: List (Mod n)): Mod n :=
  coefficients.foldLeft Mod.zero (sum c => sum * x + c)

--| Lagrange: a polynomial of degree `d` over a prime field has at most `d` roots.
theorem Mod.rootsBound ∀ [p: Nat] (prime: Nat.Prime p) (lead: Mod p) (rest roots: List (Mod p))
    (nonzero: lead ≠ Mod.zero)
    (distinct: List.Distinct roots)
    (isRoot: ∀ (r ∈ roots) => r.evalPoly [lead, ..rest] = Mod.zero): roots.length ≤ rest.length
theorem Mod.powRootsBound ∀ [p: Nat] (prime: Nat.Prime p) (e: Nat) (roots: List (Mod p))
    (positive: 1 ≤ e)
    (distinct: List.Distinct roots)
    (isRoot: ∀ (r ∈ roots) => Mod.pow r e = Mod.one): roots.length ≤ e
theorem Mod.existsPowHalfNegOne ∀ [p: Nat] (prime: Nat.Prime p) (odd: p ≠ 2):
    ∃ (g: Nat) => 2 ≤ g ∧ g < p ∧ Mod.pow (Mod.ofNat g: Mod p) ((p - 1) / 2) = -Mod.one
```

Mathlib: `Polynomial.card_roots'` *, `card_nthRoots` *, and for the last
`ZMod.pow_div_two_eq_neg_one_or_one` * with `FiniteField.exists_nonsquare`
and `ZMod.euler_criterion` *. Ours is stated with the power, not with
squares, because that is what `rootFrom` tests.

Proof shape, for the brief:
- Dividing by `x − a` with Horner's rule gives
  `evalPoly x cs = (x − a) * evalPoly x (quotient a cs) + evalPoly a cs`,
  the quotient one shorter with the same leading coefficient.
- Induction on `roots`: the first root `a` divides out; every other root
  `b ≠ a` is a root of the quotient by `Mod.mulEqZero`.
- `powRootsBound`: the list `[1, 0, …, 0, −1]` evaluates to `x^e − 1`.
- `existsPowHalfNegOne`: the `p − 1` nonzero residues are distinct and
  `p − 1 > (p − 1) / 2`, so some `g` has `g^((p−1)/2) ≠ 1`; its square is 1
  by Fermat, so it is −1 by `Mod.squareEqOne`. The "some" comes from a
  `List.any` over the residues, not from classical logic.

### Stage 5: `crates/elab/src/std/Mod/PrimesOneMod.sw` (new)

```stitchwort
theorem Mod.primeOneModPowTwo ∀ [p: Nat] (prime: Nat.Prime p) (odd: p ≠ 2) (x: Mod p) (k: Nat)
    (h: Mod.pow x (Nat.pow 2 k) = -Mod.one): ∃ (c: Nat) => p = c * Nat.pow 2 (k + 1) + 1

--| An upper limit for the prime of [`Nat.existsPrimeOneModPowTwoBelow`]. Far too big to compute:
--| it is there so that a search for the prime has a `decreasing` measure.
def Nat.primeOneModPowTwoLimit (k bound: Nat): Nat := Nat.pow (Nat.factorial (bound + 2)) (Nat.pow 2 k) + 1

theorem Nat.existsPrimeOneModPowTwoBelow ∀ (k bound: Nat):
    ∃ (p: Nat) => ∃ (c: Nat) =>
      Nat.Prime p ∧ bound < p ∧ p = c * Nat.pow 2 k + 1 ∧ p ≤ Nat.primeOneModPowTwoLimit k bound
theorem Nat.existsPrimeOneModPowTwo ∀ (k bound: Nat):
    ∃ (p: Nat) => ∃ (c: Nat) => Nat.Prime p ∧ bound < p ∧ p = c * Nat.pow 2 k + 1
```

Mathlib: `Nat.exists_prime_gt_modEq_one` * (any modulus, by cyclotomic
polynomials; no limit) and `orderOf_eq_prime_pow` with
`ZMod.orderOf_dvd_card_sub_one` for the first. The conclusion is `p = c *
2^k + 1`, not `p % 2^k = 1`: it is the form `searchFrom` builds, and
`p % 1 = 1` is false at `k = 0`.

Proof shape:
- `primeOneModPowTwo`: write `p − 1 = 2^j · m` with `m` odd. If `j ≤ k`,
  then `x^(2^k · m) = 1` by Fermat, but it is `(−1)^m = −1`, and `1 ≠ −1`
  in an odd modulus. So `j ≥ k + 1`. (Or by `Mod.powGcd`.)
- `existsPrimeOneModPowTwoBelow`: `x = (bound + 2)!`, `N = x^(2^(k−1)) + 1`
  (`x + 1` at `k = 0`). `N ≥ 2`, so it has a prime factor `q`
  (`Nat.existsPrimeFactor`). `q` doesn't divide `x`, so `q > bound + 2`
  (`Nat.dividesFactorial`), so `q` is odd; and `x^(2^(k−1)) = −1` mod `q`.
  The limit holds because `q ≤ N`.

The prime is above `bound + 2`, so day 4 gets `p ≥ 3` for `size = 1`.
The lane may tighten `bound < p` to `bound + 2 < p` if day 4 wants it.

### Stage 6: day 4 (AoC session)

Not std. Three lemmas and the measure:
- `rootFrom` finds a suiting `g` at or after `base` if one exists.
- For `p = c * Nat.pow 2 k + 1` prime, `3 ≤ p`, `bound < p`: `rootFrom p
  (Nat.pow 2 k) bound 2` is `Some` (from `Mod.existsPowHalfNegOne`,
  `Mod.powMul`, `Mod.invPrime`).
- `searchFrom` gets the hypothesis of D3953 and an invariant parameter, with
  `decreasing Nat.primeOneModPowTwoLimit k bound - multiple * size`.

## 3. The ring interface and `algebra`

**Plain lemmas now.** `Add`, `Mul`, `Sub` and `Neg` already carry laws
(`Mod.instMul` supplies `oneMul`, `mulOne`, `assoc`; `Mod.instAdd` supplies
`comm`). A commutative-ring class, whenever SW-5871 (the Semigroup/Monoid
interface) settles how classes relate to `Add` and `Mul`, would take
`Mod.mulComm` and `Mod.mulAdd` as its fields. Nothing proved now is redone,
and nothing here leans on the interface. Waiting would block all of stages 3
to 6 on a design decision that changes none of their statements.

**`algebra` can be taught `Mod`, as a separate ticket.** It doesn't find
rings: it is hard-wired to `Nat` and `Int` (`crates/elab/src/ring.rs`,
`Sort::Nat` and `Sort::Int`), reads the goal into `Std.Ring`'s `NExpr` or
`ZExpr`, and applies `Std.Ring.proveNat` or `proveInt`, which the kernel
checks by running the library's normaliser. `Mod` fits by transfer: read a
`Mod n` equation into a `ZExpr` over `Mod` atoms, and prove once in std that
evaluating a `ZExpr` in `Mod n` is `Mod.ofInt` of evaluating it in `Int`
(from `Mod.ofIntAdd` and `Mod.ofIntNeg`, which exist, and an `ofIntMul`).
Then `proveMod` is `proveInt` under `Mod.ofInt`. That is a third `Sort` in
`ring.rs` and about one std theorem: a core tactic change, so Opus (D2506),
about 60 min. Stage 4 is where it pays (the Horner division identity).
Stage 2's lemmas are its ingredients, so it comes after stage 2 and is
useful, not required, before stage 4.

## 4. Polynomials

A list of coefficients, highest power first, with Horner evaluation
(`Mod.evalPoly`), is enough for Lagrange's bound: the proof needs evaluation
and division by `x − a`, never addition, multiplication or equality of
polynomials. The division function stays private to the file.

Don't make it std's polynomial type. A real one needs a normal form (no
leading zeros) for equality and degree, ring operations, and a coefficient
type more general than `Mod p`, which is the ring interface again. So:
`Mod.evalPoly` public, as a function on lists, with no `Polynomial` type
and no claim on the name. If a polynomial type arrives, `Mod.rootsBound`
restates in a line.

## 5. Stages

| Ticket | Contents | Model | Est. (agent time) | After |
|---|---|---|---|---|
| SW-5901 | `Nat/Prime.sw`; the three `Divides.sw` lemmas | Sonnet | 60 min | - |
| SW-5902 | `Mod/Ring.sw` | Sonnet | 45 min | - |
| SW-5903 | `Mod/Field.sw`, without the order | Opus | 75 min | 5901, 5902 |
| SW-5904 | `Mod/Roots.sw` | Opus | 90 min | 5903 |
| SW-5905 | `Mod/PrimesOneMod.sw` | Sonnet | 60 min | 5903 |
| SW-5906 | day 4 | AoC session | 45 min | 5904, 5905 |
| new | `algebra` on `Mod` | Opus | 60 min | 5902; optional before 5904 |

About 6 hours of agent time in all, 7 with `algebra`. SW-5901 and SW-5902
run side by side, then SW-5904 and SW-5905 side by side. No re-split, but
three moves between tickets: the `extendedGcd` lemmas and Euclid's lemma
move into SW-5901, the order leaves SW-5903, and SW-5905's theorem gains the
limit. The ticket titles for SW-5903 and SW-5905 should change to match.

Hard statements:
- **`Mod.powPrimeSubOne`** (Fermat, SW-5903), the hardest of stages 1 to 3.
  Route: multiplying the residues `1 … p−1` by `i` permutes them
  (`List.permOfSameMembers` is in std), so the two products are equal, and
  `(p−1)!` cancels. Needs a new lemma that `List.product` is the same for
  permuted lists when `*` commutes; std's `Mul` class has no commutativity,
  so state it for `Mod` or with a commutativity hypothesis.
- **`Mod.rootsBound`** (SW-5904): the invariant is the Horner division
  identity, with a lot of ring rewriting by hand unless `algebra` reads
  `Mod` by then.
- **`Nat.isPrimeIff`**, right to left (SW-5901): no divisor up to `√n`
  means no divisor at all, by the cofactor. Fiddly, not deep; Sonnet.
- **`Mod.powSucc`** (SW-5902): strong induction on the exponent with a
  parity split, against the repeated-squaring definition. Sonnet.
- **`Nat.extendedGcdBezout`** (SW-5901): `Int` arithmetic along the
  function's own recursion. Sonnet; escalate if stuck.
- The rest are routine.

A statement that turns out false or awkward stops the lane and comes back
here, as for any proof lane (D3682).

## D questions

**D3952: keep Lagrange's root bound (SW-5904), or take the shortcut?**
[rec: keep it]
- *The problem.* Day 4 needs, for the prime it finds, some `g` with
  `g^((p−1)/2) = −1`. The textbook proof goes through polynomials: a
  polynomial of degree `d` has at most `d` roots.
- *The change.* Either prove that (SW-5904, about 90 min), or choose the
  prime so the witness is known in advance (section 1), which needs no
  polynomials but about 60 min of one-off 2-adic lemmas and three cases in
  day 4's proof.
- *What it should do.* Keeping it costs an estimated 30 to 45 min more and
  gives std the root bound, the base for primitive roots and Euler's
  criterion. The shortcut gives std nothing reusable.

**D3953: give `searchFrom` and `findTransformModulus` a hypothesis that
`size` is a power of two?** [rec: yes]
- *The problem.* As written they loop for ever when `size` is 0 or an odd
  number from 3 up (section 1), so no proof can make them total for every
  `size`. Matt asked for no change to the algorithm.
- *The change.* A proof parameter, `(power: size = Nat.pow 2 k)`, erased at
  run time. `correlate` supplies it from `Nat.nextPowerOfTwo`'s definition.
  The search itself is untouched. The alternative, a run-time test that
  returns a dummy modulus for a bad `size`, does change the code that runs.
- *What it should do.* `{Partial}` goes from `searchFrom`,
  `findTransformModulus` and `correlate`, with the same steps executed.

## Findings

1. **`searchFrom` diverges for `size = 0` and odd `size ≥ 3`.** Argued
   above, not run. Worth telling the AoC session now, before SW-5906.
2. **The file in the brief isn't on main.** `searchFrom` and `rootFrom`
   exist only in the AoC session's working copy under `/Users/matt`. A
   lane for SW-5906 can't start until that is committed.
3. **`rootFrom` is already total.** SW-5906's title ("rootFrom succeeding")
   is right, but the brief's "two search functions marked {Partial}" is one.
4. **No way to recurse on "a witness exists".** Std has no `Nat.find`, so
   every unbounded search needs an explicit numeric limit and an invariant
   parameter. A small std helper (`Nat.firstFrom start p` with a limit and
   an existence proof, returning the first hit and its minimality) would
   serve day 4 and any later search. Ticket-worthy; SW-5906 could be its
   first user. Whether `decreasing` could take an `∃` directly is a kernel
   question I didn't look into.
5. **`algebra` on `Mod`** (section 3): file it; Opus, about 60 min.
6. **Std has no `∣`.** Number-theory statements read `Nat.divides p (a * b)`.
   An operator is user-visible language, so Matt's; not needed here.
7. **`Mul` has no commutativity**, so `List.product` has no permutation
   lemma. SW-5903 needs one for `Mod`; the general one belongs with SW-5871.
8. **Statements not probed:** stage 6's, since the file isn't on main.
   Statements were checked for elaborating only; none is proved, and I did
   not test them on small numbers beyond reading them.

## Working friction

- **The brief's file path pointed at main, where the code isn't.** Main's
  `Transform.sw` has neither function. Found the real file in Matt's clone
  through a memory note that the AoC session works there. About 5 tool
  calls. A line in the brief ("uncommitted, read it at /Users/matt/…")
  would have saved them.
- **Probing std statements needs a writable std.** The brief said to run
  `check --std --std-dir .` from `crates/elab/src/std`, but the repo is
  read-only for this lane and a project can't add to `Nat` or `Mod`
  (`E-STD-NAMESPACE`). Copying std to scratch and passing that as
  `--std-dir` worked. Two calls. Worth a line in the paper-lane brief
  template.
- **Mathlib names.** GitHub code search confirmed eight names in about a
  minute (rate-limited to roughly nine queries a minute); the rest are from
  memory and marked so.
