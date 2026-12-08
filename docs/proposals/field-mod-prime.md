# `Mod p` as a `Field` when `p` is prime (SW-6259)

**Status:** design note, 8 December 2026. Ticket SW-6259 (from SW-6258's report). Written
against `main` at `2011e608d`, after SW-6258 (`Field`) and the `VectorSpace` stages of
[multi-parameter-interfaces.md](multi-parameter-interfaces.md) (D4008-D4010) merged. Paper
lane: no build or test was run, but five small probe files were checked with the main
checkout's release binary (§2); what they showed is marked **[probed]**. Other labels:
**[read]** read in this repository at the place given; **[cited]** read today in a source in
§10; **[inferred]** my reasoning from those; **[estimate]** a rough figure, not measured;
**[unverified]** from memory, not relied on. Questions for Matt are D4014 and D4015 (§8).

## 0. In short

**The problem.** The AoC session wants to run its Gauss-Jordan solver (`Linear.solve` in
`aoc/src/Aoc/Common/Linear.sw`, generic over `[auto field: Field k]`) on numbers modulo a
prime. std's `Field` takes the type alone, `Field (Mod p)`, so its instance would be for
every `Mod p` at once, but `Mod p` is a field only when `p` is prime (`Mod 4` has `2 * 2 =
0`). Today an instance can't ask for a proof, so std has no `Field (Mod p)` at all, and
nothing a program can write gets one found automatically.

**The change.** Two steps:

1. Now, with no language change: a std function `Mod.field (prime: Nat.Prime p): Field (Mod
   p)`, built on a total reciprocal `Mod.invOrZero` (extended Euclid, which std already has
   and has proved). Code passes it by name, as it does `VectorSpace.ofField` (D4010). The
   whole thing checks today **[probed]**, in about 25 lines, all the proofs included.
2. The end state (D4014): an instance may ask for a **proof** about its type's variables,
   not only for other interfaces: `instance Mod.instField [p: Nat] [auto prime: Nat.Prime
   p]: Field (Mod p) := Mod.field prime`. The proof is found the way any `[auto h: P]`
   argument's is: from a hypothesis in scope, or, for a number written out, by a decision
   procedure (D4015). No new syntax, no kernel change.

**What it should do.** `Linear.solve equations` works over `Mod 1000000007` with nothing
passed by hand, and inside any function that has `[auto prime: Nat.Prime p]` or has tested
`if prime: Nat.isPrime p`. A composite modulus is an error that names the missing proof,
never a wrong answer. Deciding that a 30-bit number is prime costs about 1.5 s of checking
**[probed]**, once per declaration that needs it.

## 1. What is there today

- **`Mod`** (`std/Mod/Mod.sw`) **[read]**: `type Mod (n: Nat) = { value: Nat, isLt: value <
  Mod.size n }`. The modulus is an ordinary `Nat` the type depends on, not a literal-only
  type-level number: day 4 of 2026 uses `Mod chosen.modulus` with a modulus picked at run
  time (`aoc/src/Aoc/Year2026/Day04/Periodicity/Search.sw:11`). It has `Add`, `Mul`, `Sub`,
  `Neg`, `DecEq`, `Ord`, `Show` and `CommutativeRing` instances, all for every `n`.
- **The reciprocal** **[read]**: `Mod.inv (i: Mod n): Option (Mod n)` by
  `Nat.extendedGcd`, `Some` exactly when `gcd(i, n) = 1` (`Mod.invIsSome`), and
  `Mod.invPrime` (`std/Mod/Field.sw`): for prime `p` and `i ≠ 0`, `Mod.inv i = Some j` with
  `i * j = 1`. That file also has no zero divisors, cancellation, `Mod.oneNeZero` and
  Fermat's little theorem (`Mod.powPrimeSubOne`), each taking `(prime: Nat.Prime p)` as an
  explicit argument. Its header already says "`Mod p` is a field when `p` is prime".
- **Primes** (`std/Nat/Prime.sw`) **[read]**: `Nat.Prime p` is a proposition (`2 ≤ p ∧`
  only 1 and `p` divide it); `Nat.isPrime` decides it by trial division up to `√n`;
  `Nat.isPrimeIff` connects the two and is a `@[reading]`, so a test fact `Nat.isPrime p =
  True` in scope reads as `Nat.Prime p`. There is **no** `Decidable (Nat.Prime p)` instance:
  `if prime: Nat.Prime p` is `E-AUTO-NONE` today **[probed]**.
- **`Field`** (`std/Ring/Field.sw`) **[read]**: parents `CommutativeRing` and `DecEq`, a
  total `inv` with `inv 0 = 0`, `x ≠ 0 → x * inv x = 1`, and `0 ≠ 1`. `Rat` is the only
  instance.
- **Instances** (`crates/elab/src/interfaces.rs`, `register_instance`, around lines
  640-740) **[read]**: a parameter of an instance is a variable of its head, an `auto`
  prerequisite that is an *interface* of a head variable, or a variable such a
  prerequisite determines (D4008's R3). Anything else is refused. A proof-valued `auto`
  parameter gets `E-INSTANCE-CONTEXT` ("an instance may only ask for interfaces of the
  variables in `Field (Mod p)`") **[probed]**. A *type's* `auto` parameter must be an
  interface too (`E-DATA-AUTO`, `examples/reject/data-auto-not-interface.sw`) **[read]**.
- **Proofs in instance heads** work: `instance Zp.instShow [p: Nat] [prime: Nat.Prime p]:
  Show (Zp p prime)` for `type Zp (p: Nat) (prime: Nat.Prime p) = { value: Mod p }` checks
  and runs **[probed]**.
- **The kernel compares proofs irrelevantly** (`docs/core.md`, rule I) **[read]**: any two
  proofs of one proposition are equal, so `f p h1` and `f p h2` are the same term to
  conversion.

## 2. Probes

Five files in a scratch project, checked with `target/release/stitchwort` at `2011e608d`
(`STITCHWORT_JOBS=2`, one run each):

| Probe | Result |
|---|---|
| `instance instFieldMod [p: Nat] [auto prime: Nat.Prime p]: Field (Mod p)` | `E-INSTANCE-CONTEXT`, as quoted in §1 |
| `Mod.field prime` as a `def` (names without the `Mod.` prefix, since a program can't add to std's namespace), with `invOrZero`, `invZero` by `byComputing`, `mulInv` from `Mod.invPrime` in four lines | checks, no errors |
| A generic `solve [auto field: Field k]` and a `VectorSpace` function, called with `[field := Mod.field sevenPrime]` and `[vectorSpace := VectorSpace.ofField [field := …]]` at `Mod 7` | tests pass |
| A run-time modulus: `if prime: Nat.isPrime p then solve [field := Mod.field (Nat.primeOfIsPrime p prime)] …` | test passes (11 is a field, 12 gives `None`) |
| `theorem: Nat.Prime 998244353 := Nat.primeOfIsPrime 998244353 byComputing`, and the same for 1000000007 | 4.1 s and 4.3 s against 2.7 s for `Nat.Prime 7`, `check --no-cache`: about 1.5 s to decide a 30-bit prime |

## 3. What the design has to get right

1. **No wrong fields.** Whatever finds `Field (Mod p)` must hold a real proof that `p` is
   prime; a composite `p` must be refused, not trusted.
2. **Run-time moduli.** `p` is often not a literal (day 4). The design must work when `p`
   is a variable, given a proof or a test.
3. **Coherence.** Two pieces of code that both find `Field (Mod p)` for the same `p` must
   agree, or D4008's "two spaces over one field share it" breaks (multi-parameter-interfaces
   §2 (i)).
4. **Finding an instance stays a lookup, and ends** (multi-parameter-interfaces §2 (ii)).
5. **The call site reads on its own.** The AoC code should say `Linear.solve equations`.

## 4. The options

### (a) A wrapper type that carries the primality

Two shapes:

- **(a1)** `type Zp (p: Nat) (prime: Nat.Prime p) = { value: Mod p }`, the proof as a type
  argument, and `instance Zp.instField [p: Nat] [prime: Nat.Prime p]: Field (Zp p prime)`.
  Allowed today **[probed for `Show`; inferred for `Field`]**. By rule I, `Zp 7 h1` and
  `Zp 7 h2` are the same type, so coherence holds.
- **(a2)** A subtype of primes, `type Prime = { value: Nat, prime: Nat.Prime value }`, and
  `type ModPrime (p: Prime) = { value: Mod p.value }`. A program names its prime once:
  `def modulus: Prime := { value = 1000000007, prime = Nat.primeOfIsPrime 1000000007
  byComputing }`, then works in `ModPrime modulus`.

*User code.* `type F = ModPrime modulus`, equations built from `F` values, `Linear.solve
equations`, results read back with `.value.value`. A run-time modulus needs `{ value = p,
prime = … }` built after a test.

*Cost to build.* A new type that has to repeat all of `Mod`'s instances (`Add`, `Mul`,
`Sub`, `Neg`, `DecEq`, `Ord`, `Show`, `CommutativeRing`) through std's `Iso` transport
(`std/Iso`: `Add.transport`, `Sub.transport`, `Neg.transport` exist; a
`CommutativeRing.transport` doesn't), plus conversions both ways and whatever `Mod`
functions programs reach for (`pow`, `ofNat`, `ofInt`). About 1.5 h of lanes **[estimate]**,
and a second number type beside `Mod` from then on: every lemma in `Mod/Field.sw` is about
`Mod p`, so proofs about `ModPrime` code cross back and forth.

*Soundness and coherence.* Sound (the proof is in the type) and coherent (rule I).

*D4008-D4010.* Fits them as they are: `instance ModPrime.instVectorSpace [p: Prime]:
VectorSpace (ModPrime p) (ModPrime p) := VectorSpace.ofField`.

*Verdict.* Works without a language change, but it is two types for one thing, and the cost
falls on every program, which converts at its edges. Mathlib doesn't do this (below).

### (b) An instance that asks for a proof

```
instance Mod.instField [p: Nat] [auto prime: Nat.Prime p]: Field (Mod p) := Mod.field prime
instance Mod.instVectorSpace [p: Nat] [auto prime: Nat.Prime p]: VectorSpace (Mod p) (Mod p) :=
  VectorSpace.ofField
```

*The language change (R5).* An instance may have `auto` parameters whose type is a
proposition (not an interface) mentioning only its head's variables. When a goal `Field
(Mod q)` matches the instance, `p := q` and the instance's proof parameters are solved as an
`[auto h: P]` argument at that place is solved today (docs/syntax.md, the `[auto x: P]`
row): a hypothesis in scope, a part of one, a test fact read through its `@[reading]`, or a
decision procedure. If none is found, the instance doesn't apply and the error says which
proof was missing (and, when a decision ran and said no, that `12` isn't prime). Nothing
else in instance search changes: the key is still `(Field, Mod)`, there is still one
instance per interface and type name.

*How the proof is found.*
- In a function over any prime, `def solveMod [p: Nat] [auto prime: Nat.Prime p] …`: the
  parameter is in scope. This is how `Mod/Field.sw`'s lemmas already state their hypothesis,
  only implicit.
- After a run-time test, `if prime: Nat.isPrime p then Linear.solve …`: `prime: Nat.isPrime
  p = True` reads as `Nat.Prime p` through `Nat.isPrimeIff`, which `auto` already uses for
  test facts **[inferred from docs/syntax.md "In `auto` and `cases`"; not probed]**.
- For a number written out, `Mod 1000000007`: only a decision procedure can supply it. That
  needs `instance Nat.decPrime (n: Nat): Decidable (Nat.Prime n)` from `Nat.isPrime` and
  `Nat.isPrimeIff`, a few lines **[estimate]**. That is D4015, because it makes every use
  of `Mod 1000000007` as a field run trial division in the checker, about 1.5 s for a
  30-bit prime **[probed, via `byComputing`, which is what `d.sound byComputing` runs]**,
  once per declaration that resolves it (each declaration's `auto` is solved on its own; a
  memo per namespace is possible but not designed here). Without it, a literal modulus
  works by naming the proof once, `theorem modulusPrime: Nat.Prime 1000000007 := …`, and
  writing the solver call in a function that takes `[auto prime: Nat.Prime p]`, called
  with `[prime := modulusPrime]`.

*Termination.* A proof parameter starts no instance search for interfaces; the decision
procedures it may run are already bounded (depth 8, docs/syntax.md "`auto` limits how
deeply decision procedures depend on each other"). The "smaller type" rule that makes
search end is about interface prerequisites and is untouched **[inferred]**.

*Soundness.* Nothing new is trusted: the dictionary term is `Mod.instField q h` with `h` a
checked proof (a variable, or `d.sound byComputing` that the kernel runs again). The field
laws come from `h` through `Mod.invPrime` and `Mod.oneNeZero`.

*Coherence.* Two resolutions for the same `q` may hold different proofs, `Mod.instField q
h1` and `Mod.instField q h2`; rule I makes them equal by conversion, so D4008's "spaces over
one field share it" holds. One thing to watch: D4008's R4 "canonical check on dictionary
arguments" must compare dictionaries by conversion, or skip proof arguments, not compare
terms syntactically **[inferred; R4's code not read]**.

*D4008-D4010.* Fits: the instance is still for a type name (`Mod`), the vector type still
fixes the scalars (D4009: `VectorSpace (Mod p) (Mod p)`), and the "field over itself" line
is D4010's one-line instance, with the proof parameter added.

*Cost to build.* R5 in `register_instance` (a new `InstanceParam::Proof` kind) and in
resolution (solve it with the existing `auto` proof search after the head unifies), an error
message, an accept and two reject examples, guide and `docs/syntax.md`. About 40 min of an
Opus lane **[estimate, from SW-6037 stage 1's 19 min and D4008 stage 1]**, plus 15 min of
std. No syntax change, so nothing for either formatter; the parser already reads `[auto
prime: Nat.Prime p]` in an instance's parameters **[probed: the error came from the
elaborator]**.

*What others do.* Mathlib's field instance on `ZMod p` is `instance : Field (ZMod p)` under
`variable (p : ℕ) [hp : Fact p.Prime]` **[cited, M2]**: Lean's instance arguments must be
classes, so the proposition is wrapped in the class `Fact` and found by instance search; a
user supplies it with `haveI := Fact.mk hp` or declares `instance : Fact (Nat.Prime 7)`
**[unverified: Fact's definition and the usage idioms are from memory; the M3 fetch
failed]**. Stitchwort's `auto` already searches for proofs, so it needs no `Fact`
wrapper: R5 is Mathlib's design without the wrapper. Mathlib's `ZMod.inv` is
`Nat.gcdA i.val (n + 1)`, the extended-Euclid coefficient, total, with `inv 0 = 0` for every
`n` **[cited, M1]**, which is (d)'s choice below. Haskell's `mod` package gives `Mod m` a
`Fractional` (and `Field`) instance for every `m`, "lawful only for prime m", where division
by a non-invertible residue throws `DivideByZero`, plus `invertMod :: KnownNat m => Mod m ->
Maybe (Mod m)` **[cited, H1]**. Rust's arkworks (`ark-ff`) describes `FpConfig` as "the
configuration of a prime field" with no stated check on `MODULUS` **[cited, R1]**: the
implementer is trusted. Both of those accept a composite modulus silently; (b) refuses it.

*Verdict.* Meets all five of §3. The recommended end state.

### (c) Explicit evidence

- **(c1) `Field` itself takes evidence**, e.g. a second parameter or an `auto` bracket. There
  is nothing generic to put there: `Rat` needs no evidence, `Mod p` needs a proof about `p`,
  a finite field `GF(p^k)` would need an irreducible polynomial. It would change every
  `Field` user (`Linear.sw`, `VectorSpace`) for one instance's sake. Not pursued.
- **(c2) A named dictionary, `Mod.field (prime: Nat.Prime p): Field (Mod p)`, passed by
  name.** Checks today **[probed]**; the same shape as `VectorSpace.ofField` (D4010). The
  call site names both dictionaries, since `VectorSpace`'s field is its own `auto`
  parameter:

  ```
  let field := Mod.field prime
  Linear.solve [field := field] [vectorSpace := VectorSpace.ofField [field := field]] equations
  ```

  Sound (the proof is an argument), coherent (both names are the same term). Cost: about 15
  min of a Sonnet lane **[estimate]**. Its only fault is that the call site carries the
  plumbing, at every call of a generic function.

(c2) is not an alternative to (b) but its first step: (b)'s instance is defined as
`Mod.field prime`, so (c2) is built either way, and the AoC session can use it at once.

### (d) The reciprocal

`Field.inv` must be total with `inv 0 = 0`. Two ways to compute it:

| | Extended Euclid | Fermat, `i ^ (p - 2)` |
|---|---|---|
| Definition | `Mod.invOrZero i := if i.isZero then Mod.zero else (Mod.inv i).getOrElse Mod.zero` | `Mod.pow i (p - 2)` (already 0 at 0 for `p > 2`) |
| Run time | O(log p) steps of `Nat.extendedGcd` on `Int`s | O(log p) squarings, about 60 multiplications for 30 bits |
| Proof of `x ≠ 0 → x * inv x = 1` | four lines from `Mod.invPrime` **[probed]** | from `Mod.powPrimeSubOne` and `Mod.powSucc`, about 10 lines, with `p = 2` as its own case **[estimate]** |
| `inv 0 = 0` | `byComputing`, for every `n` **[probed]** | needs `p ≥ 2` and a case for `p = 2` (`0 ^ 0 = 1`) |
| Outside primes | still the inverse whenever one exists | meaningless |

Extended Euclid: it is what `Mod.inv` already computes and proves, it is right for any
modulus that has the inverse, and it is Mathlib's choice. Neither is measured faster; both are
logarithmic **[inferred]**. The guard on `isZero` makes `inv 0 = 0` hold by computation in
every modulus, including `Mod 1`, where `Mod.inv 0` is `Some 0` anyway.

## 5. AoC call site, before and after

The session's plan is Gauss-Jordan over `Mod p` with the generic `Linear.solve
[auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]`.

Today: impossible without writing the field dictionary in AoC (and AoC can't add to std's
`Mod` namespace, **[probed]**).

After step 1 (c2):

```
def solveModPrime (p: Nat) (prime: Nat.Prime p) (equations: List (LinearEquation Var (Mod p) (Mod p))):
    Option (Map Var (Mod p)) :=
  let field := Mod.field prime
  Linear.solve [field := field] [vectorSpace := VectorSpace.ofField [field := field]] equations
```

After step 2 (b), D4014 yes:

```
def solveModPrime [p: Nat] [auto prime: Nat.Prime p] (equations: List (LinearEquation Var (Mod p) (Mod p))):
    Option (Map Var (Mod p)) :=
  Linear.solve equations
```

and with D4015 yes as well, at a literal modulus anywhere: `Linear.solve (equations: List
(LinearEquation Var (Mod 1000000007) (Mod 1000000007)))`.

With (a2) instead: `type F = ModPrime modulus`, equations over `F`, `Linear.solve
equations`, and conversions from and to `Mod` where the puzzle's numbers come in and go out.

## 6. Comparison

| | (a) wrapper | (b) proof parameter | (c2) named dictionary | 
|---|---|---|---|
| Call site | `Linear.solve`, plus conversions | `Linear.solve` | two named dictionaries |
| Run-time modulus | build a `Prime` after a test | `if prime: Nat.isPrime p` | pass the proof |
| Composite modulus | can't be written | error naming the missing proof | can't be written |
| Language change | none | R5 (instances) | none |
| std cost | a second number type, all instances again (~1.5 h) | ~40 + 15 min | ~15 min |
| Coherence | by rule I | by rule I (R4 compares by conversion) | same term |

## 7. Recommendation and end state

- **Now (no decision needed, a plain std extension like D4010's `ofField`):** std gets
  `Mod.invOrZero`, its two lemmas, and `Mod.field (prime: Nat.Prime p): Field (Mod p)`, plus
  `Mod.vectorSpace prime` if the AoC call reads better with it. Where it lives is the
  orchestrator's call: `Mod.field` needs `Mod/Field.sw`'s `invPrime` and `oneNeZero`, so
  `Mod/Field.sw` is the natural home for the `def` (it would then load `Ring/Field.sw`; not checked for an import cycle).
- **End state (D4014):** R5, and `Mod.instField` and `Mod.instVectorSpace` as instances
  with a proof parameter, each one line over `Mod.field`. An instance must live in the
  interface's file or the type's (the comment at `std/Mod/Mod.sw` above the ring laws), so
  these two go in `Ring/Field.sw` and `Ring/VectorSpace.sw`, importing `Mod/Field.sw`'s
  lemmas; load cost is the loader's problem (D3976, D3977).
- **D4015:** a `Decidable (Nat.Prime n)` instance, so a written-out modulus needs nothing
  more. Recommended yes: the cost (about 1.5 s per declaration for a 30-bit prime) is paid
  only where a literal modulus is used as a field, and naming the proof once remains the way
  to avoid it.
- **Not recommended:** the wrapper type (a), and changing `Field`'s shape (c1).

## 8. Questions for Matt

**D4014: Let an instance ask for a proof about its type's variables, so `Mod p` is a `Field`
exactly when a proof that `p` is prime can be found?** [rec: yes]
- *The problem.* `Mod p` is a field only for prime `p`, but an instance can only ask for
  other interfaces, so std can't say "`Mod p` is a field when `p` is prime". Code over a
  prime modulus has to pass the field by hand at every generic call (`Linear.solve [field :=
  …] [vectorSpace := …]`).
- *The change.* `instance Mod.instField [p: Nat] [auto prime: Nat.Prime p]: Field (Mod p)`
  becomes legal: the proof is looked for as any `[auto h: P]` argument is (a hypothesis in
  scope, a passed `if Nat.isPrime p` test, or a decision procedure), and if none is found
  the instance doesn't apply. No new syntax, no kernel change, still one instance per
  interface and type. Mathlib does the same with its `Fact` class.
- *What it should do.* `Linear.solve equations` over `Mod p` in any function that has
  `[auto prime: Nat.Prime p]` or has tested primality; a composite modulus is an error
  naming the missing proof. About an hour of lanes (estimated).
- *If no:* the named dictionary `Mod.field prime` (built anyway) stays the only way, passed
  by name at each generic call.

**D4015: Should the checker decide by itself that a written-out modulus is prime, so `Mod
1000000007` is a field with nothing more written?** [rec: yes]
- *The problem.* With D4014, a literal modulus still needs a proof that it is prime, and
  only a decision procedure can find one for a number written out; std has none for
  `Nat.Prime`.
- *The change.* A `Decidable (Nat.Prime n)` instance from `Nat.isPrime` (trial division up
  to `√n`), which `auto` then runs, and the kernel checks again, where the proof is needed.
- *What it should do.* `Linear.solve` at `Mod 1000000007` just works. Each declaration that
  needs the proof pays for deciding it: about 1.5 s for a 30-bit prime (measured, one run),
  less for smaller ones, far more for 60-bit ones (√n steps). Naming the proof once
  (`theorem modulusPrime: Nat.Prime 1000000007`) and passing it avoids the cost; it also
  lets `if Nat.Prime n` be written in programs.
- *If no:* a literal modulus works through a function that takes `[auto prime: Nat.Prime
  p]`, called with the named proof.

Calls I made (reversible; say if any should be yours):

- The reciprocal is extended Euclid behind an `isZero` guard (`Mod.invOrZero`), not
  Fermat's power.
- Names: `Mod.invOrZero`, `Mod.field`, `Mod.instField`, `Mod.instVectorSpace`,
  `Nat.decPrime`.
- Step 1 (`Mod.field`) goes ahead without waiting for D4014, as a plain std extension.
- R5 allows proof parameters only about head variables, solved only after the head unifies;
  a proof parameter about a determined variable (D4008's R3) is refused for now.
- No memo of decided proofs across declarations; filed as a possible follow-up if D4015's
  cost shows up in an AoC day's check time.

## 9. Tickets to file

| # | What | Model | Est. | Targeted tests | After |
|---|---|---|---|---|---|
| 1 | **std `Mod.invOrZero` and `Mod.field`** in `Mod/Field.sw`: `Mod.invOrZeroZero` (`byComputing`), `Mod.mulInvOrZero` (from `Mod.invPrime`), `Mod.field (prime: Nat.Prime p): Field (Mod p)`; a `test` solving `3 * x = 1` in `Mod 7` through `Field`, and one through `VectorSpace.ofField [field := Mod.field …]`; docs/syntax.md's `Field` paragraph | Sonnet | 15 min | `check --std --std-dir crates/elab/src/std Mod/Field.sw`; its tests | none |
| 2 | **R5: proof parameters on instances** (`register_instance` and resolution), `Mod.instField` and `Mod.instVectorSpace` in std, with accept example (generic function with `[auto prime: Nat.Prime p]`, and after an `if Nat.isPrime p` test) and reject examples (no proof in scope; proof about a variable not in the head); guide page 05 and docs/syntax.md; check R4 compares dictionaries by conversion | Opus (core language, D2506) | 40 min | the new examples by name; `instance-context.sw`, `data-auto-not-interface.sw`; `check --std` on `Ring/Field.sw`, `Ring/VectorSpace.sw`; `hash_stability` prelude | D4014, 1 |
| 3 | **`Nat.decPrime`** and a test that `Mod 1000000007` is found as a field | Sonnet | 15 min | `check --std` on `Nat/Prime.sw`; the new test | D4015, 2 |

## What was not verified

- R5 was not built; everything about how resolution would solve proof parameters is read
  from docs/syntax.md and `register_instance`, not from the resolution code.
- That `auto` turns `Nat.isPrime p = True` into `Nat.Prime p` through the reading was not
  probed (the probe passed the proof by hand).
- The 1.5 s is two runs, one per prime, against one baseline run, on a loaded machine.
- D4008's R4 code (the canonical-dictionary check) was not read.
- Lean's `Fact` definition and idioms; the M3 fetch returned 404.

## 10. Sources

Fetched 8 December 2026.

- [M1] mathlib4, `Mathlib/Data/ZMod/Basic.lean` (`ZMod.inv`, `ZMod.inv_zero`): https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Data/ZMod/Basic.lean
- [M2] mathlib4, `Mathlib/Algebra/Field/ZMod.lean` (`instance : Field (ZMod p)`, `variable (p : ℕ) [hp : Fact p.Prime]`): https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Field/ZMod.lean
- [M3] mathlib4, `Mathlib/Logic/Basic.lean` (`Fact`): fetch failed (404), not used.
- [H1] Hackage, `mod-0.2.2.0`, `Data.Mod`: https://hackage.haskell.org/package/mod-0.2.2.0/docs/Data-Mod.html
- [R1] docs.rs, `ark_ff::fields::models::fp::FpConfig`: https://docs.rs/ark-ff/latest/ark_ff/fields/models/fp/trait.FpConfig.html
