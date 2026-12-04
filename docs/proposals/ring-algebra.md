# Proposal: `algebra` and finite sums over any commutative ring (`Mod n` first)

**Status:** proposed, 4 December 2026. Tickets: SW-5980 (`algebra` over `Mod n`), SW-5981
(finite sums), SW-5983 (nearby std lemmas); this note is SW-5982. One D question (§8).
A paper design written against `main` at `f0c2a8ded`: nothing here was built or run, and
every time and cost below is an estimate, marked as one. Options are judged by where they
end up, not by what moving there costs (D2303).

Related notes: [proof-automation.md](proof-automation.md) §6.2 and "As built (stage 2)"
(today's `algebra`), [interfaces.md](interfaces.md) §5.8 (parents of an interface, and
diamonds), [subtraction.md](subtraction.md) §5 ("an `algebra` for any `Neg` and `Mul` type is
possible later … but is its own design": this is that design),
[fin-arithmetic.md](fin-arithmetic.md) (why `Mod n` exists).

## 0. Summary

**The problem.** `algebra` proves equations like `(a + b)·(a − b) = a·a − b·b`, but only
between `Nat`s or `Int`s. AoC 2026 day 4 proves an FFT correct, and its arithmetic is in
`Mod n`. There, `(u + v·w)·x = u·x + v·w·x`, which `algebra` would close in one word, has to
be unpacked by hand into `Mod.mulAdd`, `Mod.addAssoc`, `Mod.mulComm` and so on; a step like
`a³b − 2a²b² + ab³ = ab(a − b)²` costs a dozen lines. The proof also needs facts about
finite sums, `(0 ..< n).sumBy f`, in `Mod n`: pulling out a constant, splitting the sum into
evens and odds or into halves, shifting the index round, and the roots-of-unity filter.
std's sum lemmas that involve multiplication are almost all over `Nat`.

**The change.** A small std interface, `CommutativeRing`, for "numbers you can add, subtract and
multiply, in any order": it joins the `Add`, `Sub`, `Neg` and `Mul` interfaces std already
has, and adds the two laws they lack (multiplication commutes and distributes over
addition), plus how to write a whole number and a power in the type. `algebra`'s soundness
proof is written once over that interface, reusing today's normaliser unchanged, and
`Int` and `Mod n` get instances. `Nat` keeps today's route (it has no negatives, so it isn't
a ring). The sum lemmas that need only `+` are stated over `Add`, as std's already are;
the ones that multiply are stated over `CommutativeRing`, so they serve `Int` and `Mod n` alike.

**What it should do** (estimates). Users write `algebra` and `algebra [h]` as today, on
`Mod n` goals with `+`, `*`, `-`, prefix `-`, `Mod.zero`, `Mod.one`, `Mod.ofNat k` and
`Mod.pow x 3`, and on any type that later gets an instance, including inside generic code
over `[auto ring: CommutativeRing a]`. Each proof costs the kernel what an `Int` proof of the same
shape costs today (well under 2 ms for day 4's goals; today's degree-4, two-atom example
is 0.8 ms of kernel time, measured in SW-374). The first stage that unblocks day 4 is about
two lanes, running partly in parallel; from past lanes, about an hour of agent time in all.

## 1. What exists today

- **`algebra`** (`crates/elab/src/ring.rs`, 1,374 lines; `std/Ring/Ring.sw`, 302;
  `std/Ring/Sound.sw`, 379). The reader turns each side into syntax over numbered atoms
  (`Ring.NExpr` for `Nat`, `Ring.ZExpr` for `Int`). The normal form is a list of monomials,
  each an `Int` coefficient and a sorted list of variable numbers; it does not depend on the
  type at all. Only the *meaning* of a normal form (`Ring.Poly.eval`, into `Int`) and the
  soundness lemmas (`Ring.evalAdd`, `evalMul`, `evalNeg`, … `Ring.ZExpr.sound`) are tied to
  `Int`, through `Int`'s laws. A `Nat` side is evaluated as `OfNat` of its value, so one
  proof over `Int` serves both. Hypotheses go through `proveNatWith`/`proveIntWith`, which
  check `a + Σrᵢ` against `b + Σlᵢ` and cancel.
- **The interfaces** (`std/core/AddMul.sw`). `Add` is a commutative monoid (`zero`, `add`,
  `zeroAdd`, `assoc`, `comm`); `Sub` extends it with `sub` and `(x + y) − y = x`; `Neg`
  extends `Sub` with `neg` and `x + (−x) = 0`; `Mul` is a monoid (`one`, `mul`, `oneMul`,
  `mulOne`, `assoc`), not necessarily commutative. So a commutative ring is already "a `Neg`
  and a `Mul` on the same type, plus `mul` commutes and distributes". Instances: `Nat`
  (`Add`, `Sub`, `Mul`), `Int` (all four), `Mod n` (all four, `std/Mod/Mod.sw`).
- **`Mod n`** (`std/Mod/`). A record `{ value, isLt }`; `Mod.add`, `mul`, `neg`, `sub` each
  wrap once through `Mod.ofNat`. The ring laws are proved (`Mod.addComm`, `addAssoc`,
  `mulComm`, `mulAssoc`, `mulAdd`, `addMul`, `mulNeg`, …, SW-5902), as are `Mod.ofNat`'s
  homomorphism laws (`ofNatAdd`, `ofNatMul`, `ofNatPow`) and `Mod.pow`'s (`powZero`,
  `powSucc`, `powAdd`, `powMul`). `Mod.pow` is by repeated squaring with well-founded
  recursion, so `Mod.pow x 3` does **not** compute to `x * (x * x)` by conversion; its
  equations are lemmas (`Mod.powZero` is proved with `Mod.pow.unfold`).
- **Sums.** `List.sumBy` is already generic over `[auto add: Add b]`, and so are many of its
  lemmas: `sumByCons`, `sumByAppend`, `sumByAdd` (f + g), `sumByZero`, `sumBySwap` (double
  sums), `sumByMap`, `sumByPerm`, `sumByFilter`, `sumByCong`, `sumByCongRange`. The ones
  that multiply or that work on ranges are `Nat`-only: `List.sumByMulLeft`,
  `sumByRangeShift`, `sumByRangeSucc`, `sumByDistinctNonzero`; `Int.sumByMulLeft` is a
  separate copy for `Int`.
- **Other rings in std.** None today besides `Int` and `Mod n`. `Float` is not a ring (its
  `+` isn't associative); `Float.Model` works over `Nat` and `Int`. There are no matrices,
  polynomials or rationals in std; `Mod.evalPoly` (`Mod/Roots.sw`) evaluates a coefficient
  list but there is no polynomial type.

## 2. Option A: lift `Mod n` goals to `Int`

**How it works.** Every `x: Mod n` is `Mod.ofInt x.toInt` (`Mod.ofIntToInt`), and
`Mod.ofInt` is a ring homomorphism from `Int` onto `Mod n`. So a `Mod n` polynomial in atoms
`x₁ … xₖ` equals `Mod.ofInt` of the same `Int` polynomial in `x₁.toInt … xₖ.toInt`. Two
sides whose `Int` polynomials have the same normal form are therefore equal in `Mod n`. Done
reflectively: a new syntax `Ring.MExpr` for `Mod` sides (atoms, `Mod.zero`, `Mod.one`,
`Mod.ofNat k`, `+`, `*`, `−`, negation, `Mod.pow e k`), its `eval` into `Mod n`, a
translation `MExpr.toZ` into today's `ZExpr`, and one lemma,
`MExpr.eval env e = Mod.ofInt (ZExpr.eval env' (MExpr.toZ e))`, proved by induction from the
homomorphism laws. Then `Ring.proveMod env a b (ok: poly (toZ a) = poly (toZ b))` follows
from `Ring.ZExpr.sound`. With hypotheses, `proveModWith` checks the same combination as
`proveIntWith` and cancels in `Mod n`, using its negatives (an `Int` identity between
`a + Σrᵢ` and `b + Σlᵢ` maps to `Mod n`, where `lᵢ = rᵢ` holds, not in `Int`).

- **What users write.** `algebra`, `algebra [h]`, `algebra [c * h, −h2]`, unchanged.
- **Errors.** As today's `E-ALGEBRA`: both normal forms over the atoms by name and their
  difference. The goal-shape message becomes "this goal isn't an equation between `Nat`s,
  `Int`s or `Mod n`s". A new note when the sides differ by a multiple of a literal modulus
  (`x + x + x = Mod.zero` in `Mod 3`): "true in `Mod 3`, but not as polynomials; `algebra`
  doesn't reduce coefficients modulo n" (§5, stage 4, lifts that).
- **What it proves.** Every `Mod n` equation that holds as an `Int` polynomial identity, for
  any `n`, literal or not: negation, subtraction, numerals, `Mod.pow e k` with a literal `k`
  (a node whose soundness case is `Mod.powSucc`), and hypotheses.
- **Kernel cost** (estimate): the normal forms are the same `Int` lists as an `Int` proof of
  the same shape, plus a cheap `toZ` walk; under 2 ms for day 4's goals.
- **Sum lemmas.** Stated per type: over `Mod n` (and the existing `Int` copies stay copies).
- **Reuse.** All of `Ring.sw` and `Sound.sw`; in `ring.rs`, the Rust normaliser, the
  messages, the hypothesis handling; new: the reader's `Mod` heads and the `MExpr` emitter.
- **Other types.** None. The trick needs a homomorphism *from `Int` onto* the type, so it
  works for quotients of `Int` (`Mod n`) and nothing else: not polynomials, not matrices,
  not a user's type, not generic code over an interface.
- **Size** (estimate). std: `MExpr`, `toZ`, clean `Mod.ofInt` homomorphism lemmas (today's
  `Mod.ofIntAdd` and `ofIntNeg` are stated in a wrapped form; `ofIntMul` is missing), the
  bridge lemma and two theorems, about 150-200 lines. `ring.rs`: reading `Mod` heads and
  emitting `MExpr`, about 200-300 lines. One Opus lane; SW-374, which built the whole of
  today's `algebra` (library, soundness, reader, conversions), was one lane, and SW-5902
  (15 `Mod` ring lemmas) took 37 minutes. So about 45 minutes of agent time.

## 3. Option B: a `CommutativeRing` interface, with `algebra` proved once over it

**The interface** (sketch; names are for the lane to settle, but see §8):

```
--| Numbers you can add, subtract and multiply, in any order (a commutative ring).
interface CommutativeRing (a: Type) = {
  neg: Neg a,                    -- `+`, `-`, prefix `-`, through `Neg`'s parents
  mul: Mul a,                    -- `*`
  mulComm: ∀ (x y: a) => Mul.mul x y = Mul.mul y x,
  mulAdd: ∀ (x y z: a) => Mul.mul x (Add.add y z) = Add.add (Mul.mul x y) (Mul.mul x z),
  ofNat: Nat → a,                -- how the type writes a whole number
  ofNatZero: ofNat 0 = Add.zero,
  ofNatSucc: ∀ (k: Nat) => ofNat (Succ k) = Add.add (ofNat k) Mul.one,
  pow: a → Nat → a,              -- the type's own power function
  powZero: ∀ (x: a) => pow x 0 = Mul.one,
  powSucc: ∀ (x: a) (k: Nat) => pow x (Succ k) = Mul.mul x (pow x k)
}
```

Two parents, `Neg` and `Mul`, which share nothing, so there is no diamond (interfaces.md
§5.8 allows several parents and checks them). `ofNat` and `pow` are fields, not generic
definitions, so that the goal's own terms (`Mod.ofNat 3`, `Mod.pow x 3`) are what the
quoted side evaluates to, by unfolding the instance; a generic `pow` by recursion would not
convert with `Mod.pow`'s repeated squaring. Their laws are the only facts the soundness
proof needs about them.

Instances: `Int` (`ofNat = OfNat`, `pow` a plain recursion; std has no `Int.pow` today),
and `Mod n` (`Mod.ofNat`, `Mod.pow`, and the laws already proved).

**The library.** `Ring.sw`'s normal form and `poly` stay exactly as they are. A generic
`Ring.Poly.evalIn [ring: CommutativeRing a] (vars) p` gives a normal form its meaning in `a`: an
`Int` coefficient `c` means `ofNat c` or `−ofNat |c|`. `Sound.sw`'s lemmas (`evalInsert`,
`evalAdd`, `evalScale`, `evalMul`, `evalNeg`, `evalConst`, `evalSingle`) are re-proved over
the interface, with `Int`'s laws replaced by the interface's and a handful of derived ring
facts proved once (`x·0 = 0`, `(−x)·y = −(x·y)`, `ofNat` adds and multiplies). A syntax
`Ring.RExpr` (atoms, `RNat e` for `ofNat` of a `Nat` side, `+`, `*`, `−`, negation,
`RPow e k`) evaluates into `a`, and `Ring.prove [ring: CommutativeRing a] env x y (ok: poly x = poly
y)` and `Ring.proveWith` replace `proveInt`/`proveIntWith`. The `Nat` route stays: a `Nat`
side is still read as `NExpr` and means `OfNat` of its value, now through the `Int`
instance.

- **What users write.** `algebra` and `algebra [h]`, unchanged, at `Nat`, `Int`, `Mod n`,
  and any type with an instance. Generic code works too:

  ```
  theorem sumMulLeft ∀ [auto ring: CommutativeRing c] (xs: List a) (k: c) (f: a → c):
      xs.sumBy (x => k * f x) = k * xs.sumBy f := match xs with
    | [] => …
    | [x, ..rest] => rewrite List.sumByCons rest x _, List.sumByCons rest x f, sumMulLeft rest k f then
        algebra
  ```

- **Errors.** The goal-shape message becomes "`algebra` proves an equation between numbers
  of a commutative ring: `Nat`, `Int`, `Mod n`, or a type with a `CommutativeRing` instance". A
  type that has `+` and `*` but no instance gets a note naming the interface and the two
  laws to prove (`mulComm`, `mulAdd`). Differing sides show both normal forms, as today,
  with numerals in the type's own form (`Mod.ofNat 3`, or `3` where the type prints so).
  The literal-modulus note of §2 applies the same way, until stage 4.
- **What it proves.** The same goals as A at `Mod n` (negation, subtraction, numerals,
  `Mod.pow` with a literal exponent, hypotheses with coefficients); `Mod.ofNat e` with `e` a
  `Nat` expression is read through the cast (`Mod.ofNat (x * y + 1) = Mod.ofNat x * Mod.ofNat y
  + Mod.one` is one `algebra`), which A could add too. Beyond A: every other instance, and
  generic code.
- **Kernel cost** (estimate). The kernel computes `poly x` and `poly y`, the same `Int` lists
  as today, so the same cost as an `Int` proof of that shape; checking that `evalIn` of the
  quoted sides converts with the goal adds a few instance projections per node (a few
  microseconds for a 20-node side). The generic soundness proof is checked once, with std.
- **Sum lemmas.** Generic: over `Add` where only `+` is involved, over `CommutativeRing` where they
  multiply. One statement serves `Int`, `Mod n` and any later ring; the `Int` copy
  (`Int.sumByMulLeft`) becomes an instance of the generic lemma.
- **Reuse.** `Ring.sw` whole (normal form, `poly`, `insert`, `cmp`, the variable numbering);
  `Sound.sw`'s structure, lemma by lemma, re-proved over the interface (a port: the
  arguments stay, the laws they cite change); the `Nat` half of `Sound.sw`. In `ring.rs`:
  the Rust normaliser, messages, counterexample search hook, hypotheses (flip, scale,
  both-ways-round search); new: reading a goal's type as "has a `CommutativeRing` instance" and the
  operations through the instance's fields rather than by `Int.add` and friends.
- **Other types.** `Int` and `Mod n` now; any later commutative ring: Gaussian integers,
  polynomials over `Mod n` (day 4's `Mod.evalPoly` coefficients would be a natural first),
  `Mod n × Mod m`, a user's type in an AoC day. Not matrices (not commutative; `algebra`
  over a non-commutative ring is a different normal form) and not `Float` (not a ring).
  `Nat` stays on its route; a `CommSemiring` for `Nat` would add nothing `algebra` lacks.
- **Size** (estimate). std: the interface and two instances, about 60 lines; derived facts
  and the generic soundness port, about 400 lines (the size of `Sound.sw` plus ~100).
  `ring.rs`: the generic reader and emitter, replacing the `Int` path, about 300-400 lines
  changed. Two lanes: a std lane (Sonnet or Opus; a port with no new ideas) and an
  elaborator lane (Opus). From SW-374 and SW-5902's times, about 30-45 minutes each, the
  second partly overlapping the first once the theorem names are fixed. About an hour to
  stage 1, against A's 45 minutes.

## 4. Option C: what else was considered

- **C1, a laws record that isn't an interface.** The same as B, but the tactic's hook is an
  internal record (`Std.Ring.Laws a`) built per type in std and found by name, not a public
  interface. It avoids a new public name, but users can't give their own types `algebra`,
  and generic sum lemmas would take the record as an explicit argument. B with fewer uses;
  not better.
- **C2, congruences over `Int`.** Write `Mod n` facts as `Int` congruences and prove
  `a ≡ b (mod n)` with today's `algebra [k * n]`-style hypotheses. Users would have to state
  and convert every step, which is the unpacking the AoC session wants to stop. Rejected.
- **C3, A now, B later.** Build A to unblock day 4, then B. A's library and its reader are
  thrown away when B lands (B's `Mod n` instance replaces them), so this buys about 15
  minutes of earlier unblocking for a second build of the same reader. Not recommended,
  unless the D question in §8 is answered "no interface": then A is the plan.
- **C4, an improvement to B (adopted into it): reducing coefficients modulo a literal
  modulus.** In `Mod 3`, `x + x + x = Mod.zero` is true but not a polynomial identity. A
  generic theorem `Ring.proveChar [ring: CommutativeRing a] (m: Nat) (h: ofNat m = zero) …` accepts
  sides whose normal forms agree once coefficients are reduced mod `m`; for `Mod n` with `n`
  a literal, `h` is `Mod.ofNatEqZero`'s easy direction. It needs `m` to be a number, so it
  doesn't help day 4 (its modulus is chosen at run time); it is stage 4.

## 5. Recommendation: B, with C4 later

B is the better end state. It proves the same `Mod n` goals as A at the same kernel cost,
and also covers generic code, so the sum lemmas can themselves be proved by `algebra` and
stated once for every ring; any later ring type gets `algebra` from an instance of about
fifteen lines. A reaches only `Mod n`, keeps a second soundness path beside `Int`'s, and
would be replaced the first time a second ring appeared. The extra cost of B is about one
more lane (estimate), and the interface fills a gap the subtraction design already
expected ("a later `Ring` would have to join the chain with care", subtraction.md §2).

Kept as it is: the normal form, the variable numbering, the `Nat` route through `Int`, the
messages and the hypothesis syntax. `algebra` keeps its name (§8 asks only about the
interface).

## 6. Staged plan

Stage 1 is what day 4 needs. Each stage is one or two lanes; times are agent-time
estimates from past lanes (§3).

0. **Now, needing no decision: additive sum lemmas over `Add`** (SW-5981, part). Sonnet,
   in parallel with everything below. See §7 for the list.
1. **`algebra` over `CommutativeRing`, with `Int` and `Mod n` instances** (SW-5980).
   - 1a (std; Sonnet or Opus): `CommutativeRing` in `std/core` or `std/Ring` (wherever the load
     order allows `Int`'s instance; `core` has `Int`'s laws), derived facts, the instances,
     `Ring.RExpr`, generic `evalIn` and soundness, `Ring.prove`/`proveWith`, `flip`,
     `scale`, and `rfl` examples at `Mod n`. Fixes the theorem names first and hands them to
     1b. About 30-45 min.
   - 1b (elaborator; Opus): `ring.rs` reads the goal's type, resolves its `CommutativeRing`
     instance, reads `Add.add`/`Mul.mul`/`Sub.sub`/`Neg.neg` at that type, `Add.zero`,
     `Mul.one`, the instance's `ofNat` (with a `Nat` side inside) and `pow` (literal
     exponent), and also the folded `Mod.add`, `Mod.mul`, `Mod.neg`, `Mod.sub`, `Mod.pow`,
     `Mod.ofNat`, `Mod.zero`, `Mod.one` (a reader must stop at these heads: `Mod.add`
     unfolds to a record). Emits `Ring.prove`. `Int` still goes the old way in this stage.
     Docs: syntax.md "algebra", the guide's proofs chapter, an accept example of each
     day-4 shape and a reject example of the literal-modulus note. About 45 min.
   The day-4 identities in the ticket are its acceptance tests.
2. **Multiplicative and range sum lemmas over `CommutativeRing`** (SW-5981, rest; §7). Sonnet, or
   Opus for the roots-of-unity filter. Can start as soon as 1a is merged (it needs the
   interface, not the tactic), and gets shorter once 1b is in.
3. **`Int` through the generic path.** `algebra` at `Int` emits `Ring.prove` at the `Int`
   instance; `ZExpr`, `proveInt`, `proveIntWith` and the `Int`-only soundness lemmas go;
   `Int.sumByMulLeft` becomes the generic lemma at `Int`. Hashes of every `Int` `algebra`
   proof change (migration, not counted). Sonnet, about 30 min. `NegSucc k` must read as
   `−(ofNat k + 1)`; whether that converts at a stuck `k` is the lane's first check.
4. **C4**, coefficients reduced modulo a literal modulus. Opus, about 30 min. Only when a
   goal needs it.

## 7. Finite sums

**Can they start now without being redone?** Yes, in two parts.

- **Additive lemmas, now, over `[auto add: Add c]`**, as std already states `sumByAdd`,
  `sumBySwap` and `sumByPerm`. Nothing about them changes when `CommutativeRing` arrives (every
  `CommutativeRing` is an `Add` through its parents), so nothing is redone. Already there:
  linearity in `f + g` (`List.sumByAdd`), zeros (`sumByZero`), swapping a double sum
  (`sumBySwap`), halves (`sumByAppend` with `(0 ..< 2m) = (0 ..< m) ++ (m ..< 2m)`). To add,
  with `Nat`-only versions generalised in place where they exist:
  - `sumByRangeShift`/`sumByRangeSucc` over `Add` (they are `Nat` today; the proofs don't
    multiply);
  - evens and odds: `(0 ..< 2m).sumBy f = (0 ..< m).sumBy (j => f (2j)) + (0 ..< m).sumBy (j
    => f (2j + 1))`;
  - halves with a shift: `(m ..< 2m).sumBy f = (0 ..< m).sumBy (j => f (j + m))`;
  - reindexing round: `(0 ..< n).sumBy (j => f ((j + s) % n)) = (0 ..< n).sumBy f`, from
    `sumByPerm` and the fact that `j ↦ (j + s) % n` permutes `0 ..< n`;
  - a single nonzero term: if `f j = zero` for every `j ≠ i` in `0 ..< n` and `i < n`, then
    the sum is `f i` (generalises `sumByDistinctNonzero`'s idea from `Nat` to `Add`).
- **Multiplicative lemmas, after stage 1a, over `[auto ring: CommutativeRing c]`**: pulling a
  constant out on either side (`k * Σ f = Σ (k * f)`), negation and subtraction through a
  sum, the geometric sum `(ω − 1) · Σ_{j<n} ω^j = ω^n − 1`, and the roots-of-unity filter.
  The filter needs more than a ring: if `ω^n = 1` and `ω^k − 1` cancels (is not a zero
  divisor), then `Σ_{j<n} (ω^k)^j = 0`, and it is `ofNat n` when `ω^k = 1`. State it over
  `CommutativeRing` with the cancellation as a hypothesis; for `Mod p` with `p` prime,
  `Mod.mulCancelLeft` discharges it.
- **If the AoC session can't wait for stage 1a**, the multiplicative lemmas can be stated
  over `Mod n` now and generalised later. The generalisation is mechanical (`Mod n` becomes
  `c`, `[n: Nat]` becomes `[auto ring: CommutativeRing c]`, `Mod.mulAdd` becomes the interface's
  law) and each `Mod n` lemma becomes a one-line instance, so callers don't change. But 1a
  is about half an hour, so waiting for it is the cheaper path.

## 8. Decision for Matt

**D????: add a public std interface `CommutativeRing` (commutative rings), and make `algebra`
work for every type with an instance?** [rec: yes]

- *The problem:* `algebra` works only on `Nat` and `Int`, so day 4's FFT proof in `Mod n`
  is unpacked into ring laws by hand, and std's sum lemmas that multiply exist only for
  `Nat` and `Int`.
- *The change:* a `CommutativeRing` interface on top of the existing `Add`, `Sub`, `Neg` and
  `Mul` (two more laws, plus how the type writes whole numbers and powers), instances for
  `Int` and `Mod n`, and `algebra` proved once over it. The name avoids `Ring`, which is
  already std's namespace for `algebra`'s library, and says "commutative", which matters:
  the normaliser reorders products. `algebra` keeps its name.
- *What it should do:* `algebra` closes day 4's `Mod n` identities in one word (estimate:
  the dozen-line steps become one line each), and sum lemmas are stated once for every
  ring. Users can give their own types `algebra` with an instance of about fifteen lines.
  With "no", the plan is option A: `Mod n` only, about 15 minutes sooner, and no generic
  sums.

## 9. Risks

- **Reading `Mod` terms.** The reader follows values; `Mod.add x y` unfolds to a record
  built by `Mod.ofNat`, which is not arithmetic it knows. It must stop at the folded
  operation heads. The `Mod` instance's fields are named functions (`Mod.add`, not a
  lambda), which keeps that simple.
- **Instance resolution with two parents.** `+` in generic code over `[auto ring: CommutativeRing
  c]` must resolve to the `Add` inside the ring's `Neg`, and the `Mod n` instance's parents
  must be the global `Mod.instNeg`/`Mod.instMul` (interfaces.md §5.8's check). Stage 1a's
  first example should be exactly this.
- **Load cost.** A program that loads `Mod` would load the interface and, if `algebra` is
  used in `Mod`'s own files, the generic soundness proof (today's `Ring` costs 33 ms on a
  first uncached check, proof-automation.md "Load cost"). Measured in stage 1a.
- **Coefficients.** A coefficient `c` means `ofNat c`; with `Mod.ofNat`, a large `c` is
  wrapped, which is correct (it is a ring homomorphism) but makes messages show reduced
  numbers only when `n` is a literal.
