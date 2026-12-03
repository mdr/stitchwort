# SW-5665: how to define big-O for machine-checked cost bounds

3 Dec 2026. Paper review: nothing was built, run or changed. Every source in §8 was read
today unless it is marked "not read" or "from memory". Facts about the repo cite file:line.
The equivalences in §3 and §4 that are marked "my derivation" are pencil-and-paper, a few
lines each, and are not machine-checked.

The current definition (`Cost.O`, crates/elab/src/std/Cost/Cost.sw:21) is treated here as
option (c), one candidate among six.

## 1. In plain words

**The problem.** "`sort.time ∈ O(n log n)`" has no single agreed meaning once it is a theorem.
The textbook definition was made for one number going to infinity, in number theory, and
algorithm books borrowed it. Three things then go wrong, and each has a paper about it:

- A bound that only speaks about "large enough" inputs can't be handed to a caller, because
  the caller may pass small ones. A function that costs `n` steps when `m = 0` can be
  "O(m·n) for large m and n"; call it with `m = 0` and the "O(0)" you read off is false
  (Guéneau, Charguéraud and Pottier's example; Rutanen has the same one).
- With two sizes, "large enough" has at least three meanings (both large, either large, one
  large and one free), and textbooks disagree: CLRS's 2nd and 3rd editions give different
  ones.
- The rules people use without thinking (a loop of `m` steps each O(g) is O(m·g); the sum of
  the steps' bounds bounds the sum) are false for the common definitions in two variables
  (Howell).

**What people do about it.** There are two families, and every mechanised project I found
sits in one of them or avoids O altogether.

| Family | The bound holds… | Who |
| --- | --- | --- |
| **Eventual** | for all large enough inputs: a threshold, or its generalisation, a *filter* | CLRS and most textbooks; Mathlib (`IsBigO`); Isabelle's `Landau_Symbols` (Eberl); Coq's bigO library (Guéneau and others); calf's `BigO` module |
| **Uniform** | on every input, no exceptions | Rutanen's thesis ("linear dominance", argued to be the only definition fit for algorithm analysis); Avigad and Donnelly's Isabelle `BigO`; Knuth's first definition (1968); Wikipedia's lead definition today; and ours, with a `+ d` |
| **No O** | a concrete bound with its constants | Nipkow's *Functional Algorithms, Verified!*; CSLib (Lean); calf's main results; Charguéraud and Pottier's union-find |

The decisive fact about the eventual family: **nobody who verifies programs with it attaches
the O to the program's cost directly.** Coq (Guéneau) and Isabelle (Zhan and Haslbeck;
Haslbeck and Lammich) both state two things: the program costs at most `cost(size)` on
*every* input, for a named cost function; and that function is O(g) in the eventual sense.
Guéneau adds that the cost function must be monotone, or bounds don't compose. So the part
of the statement that touches the program is uniform in both families. They differ in how
the last step, from a cost function to "n log n", is worded.

**Where ours sits.** `Cost.O g t := ∃ c d, ∀ x, t x ≤ c * g x + d` is in the uniform family.
Rutanen names exactly this form ("affine dominance") and analyses it: it keeps every
composition rule but one. It loses the product rule (a loop of `u` steps each in O(g) is in
O(u·g)), because a step can cost 1 where `g` is 0. It is the strict uniform definition
applied to `g + 1`. For one size and a bound that never decreases, it is also equivalent to
Guéneau's full specification (cost function, monotone, eventually O(g)): §4.3.

**Recommendation.** Stay in the uniform family: it is the one the literature shows to
compose, and the one in which a bound is a plain inequality that `arithmetic` can use. Within
it, make the strict form (d) the foundation in std, with the complete rule set including
products and loops, and keep the current `O` as the notation on top of it ("O(g) means at
most a constant times g + 1"), so one-size bounds still read `O(n * log2 n)`. This changes no
theorem. Before anything else, run a one-file pilot of what the definition is for and what
no proof does today: proving a caller's bound from its callees' O statements alone (§6).

## 2. What the sources say

Short accounts, with the points that bear on the choice. Details and links in §8.

### 2.1 Howell 2008: the common two-variable definitions break the usual rules

Howell lists five properties everyone uses and shows no definition has all five in two or
more variables. His counterexample: `g(m, n) = 2^n` if `m = 0`, else `m·n`. It is O(m·n)
"for all m, n ≥ N", yet the sum over `i < m` of `g(i, n)` is `2^n + …`, not O(m²·n): the
sum picks up the small value of `i` that the threshold ignored. The "either is large"
definition (`O∃`, which is CLRS 3rd edition's) keeps the sum rule but then `m·n + 1` is not
O(m·n), since `m·n` is 0 infinitely often. His proposal `Ô`: require the threshold bound
both for the functions and for their running maxima `f̂(m, n) = max {f(i, j) | i ≤ m, j ≤
n}`. He proves the rules hold when the bound is nondecreasing.

### 2.2 Rutanen 2016: uniform is the only definition with the composition rules

Rutanen's thesis (arXiv 1309.3210) asks what an O for *algorithm analysis* must satisfy,
states eight "primitive properties", and proves they pin down one definition, **linear
dominance**: `f ∈ O(g) ⟺ ∃ c > 0, f ≤ c·g` everywhere, on any set of inputs (Theorems 4.1
and 4.18). The properties, in his words for the first: "substituting a sub-algorithm called
with transformed input with a better or equivalent sub-algorithm results in a better or
equivalent algorithm" (sub-composability, `f ≼ g ⟹ f ∘ s ≼ g ∘ s` for every map `s`); the
same for a sub-algorithm in a branch (locality) and in a loop (sub-homogeneity, `f ≼ g ⟹
u·f ≼ u·g`); plus order-consistency, transitivity, scale-invariance and `n ⋠ 1`.

His Table G.1 compares six definitions. In his names:

| Definition | Primitive properties it fails |
| --- | --- |
| Asymptotic (all coordinates large; CLRS 2nd ed.) | sub-composability, even through injective maps |
| Coasymptotic (some coordinate large; CLRS 3rd ed.) | sub-composability |
| Cofinite (all but finitely many; Aho, Hopcroft and Ullman 1974) | sub-composability (holds for injective maps, and for strictly positive bounds) |
| Linear dominance | nothing |
| **Affine dominance** (`f ≤ c·g + c`: ours) | **sub-homogeneity** (the loop rule), and with it the product rule |

Beyond the primitive ones, affine dominance also has `O(0) = O(1)`, and the three eventual
definitions fail two further derived properties.

On affine dominance he writes that it "has surprisingly good properties … Its worst defect is
the failure of sub-homogeneity". He characterises the failure exactly (Theorem G.78):
`u · O(g) ⊆ O(u·g)` holds if and only if `u ∈ O(u·g)`. His examples of what eventual
definitions permit are the ones Guéneau gives: an algorithm that is Θ(0) on the plane and
whose caller is Θ(n). He also proves the Master theorems still hold under linear dominance,
without the usual regularity conditions (his Appendix F; I did not check the proofs).

History, from his §1.5: Landau's 1909 definition is the threshold one. Knuth's 1968 *Art of
Computer Programming* defined O as `∃ c, |f| ≤ c·|g|` with no threshold, and the 1973
edition changed to the threshold; Rutanen thinks the first was an omission. Aho, Hopcroft
and Ullman (1974) use "all but finitely many", and set exercises on both the uniform form
and the form with `+ d`. I have not read Knuth or Aho, Hopcroft and Ullman directly.

### 2.3 Guéneau, Charguéraud and Pottier 2018; Guéneau's thesis 2019: filters, with care

Their O is `f ≼ g := ∃ c, U x. |f x| ≤ c·|g x|`, where `U` ("ultimately") is a filter: a
chosen meaning of "for large enough x". The same definition is in Isabelle and Mathlib.
What matters for us is everything they add around it.

- **Chapter 3, four ways informal O reasoning is unsound.** (1) "Proving" a recursive
  function O(1) by induction: the constant silently depends on `n`. (2) Substituting `m =
  0` into "O(m·n)". (3) Howell's loop sum. (4) Proving a bound for a local function inside a
  proof where `n` is fixed: any function is O(1) "for this n".
- **The specification is not "the program is O(g)".** It is `specO` (paper Fig. 5): there
  exists a function `cost` of the sizes such that the program runs in `cost(sizes)` on every
  input; `cost ≼ bound`; `cost` is nonnegative; **`cost` is monotone**. Monotonicity is
  required because a caller knows only that an intermediate size is *at most* something
  (their example: `filter` then `length`, where the filtered list's length is not a function
  of the input's). Day 1 has exactly this shape: it sorts `d ≤ n` counts.
- **Lemma side conditions.** Sum of bounds: the bounds ultimately nonnegative. Constant ≼
  `g`: `g` tends to infinity. Product: none. Summation over a loop (Lemma 5.3.10, Howell's
  property 2): three conditions, including that the body's cost is nondecreasing in the loop
  index, each shown necessary by a counterexample. Composition through a map `p` (Lemma
  5.3.16): `p` must tend to infinity.
- **Several variables (§5.4).** The product filter (all large) can't be specialised. The
  **universal filter** (the bound holds everywhere: option (d)) "naturally allows any of the
  arguments to be instantiated freely, but departs from the usual interpretation", and they
  find `O(m + n + 1)` for array append "not completely satisfactory". They conclude the
  **norm filter** (some coordinate large) "is more compositional", and that "it is not
  possible to have m·n + 1 ∈ O(m·n), and at the same time allow m or n to be specialized".
- **Howell's `Ô` is the product filter plus monotone functions** (thesis §9.1), which is
  what `specO` already requires.

One claim in thesis §5.4 looks wrong to me: that `m·n + n + 1 ≼ m·n + n` under the norm
filter. At every point `(m, 0)` the left side is 1 and the right side 0, and those points
are not excluded by "some coordinate large". The neighbouring claim, `m + n + 1 ≼ m + n`,
is right. It shows how easy the zeros of a bound are to miss, even for the authors.

On the norm filter over naturals, "some coordinate large" is "all but finitely many
points", so for a bound that is never 0 it is exactly the uniform definition (d) (Rutanen,
§1.6: "coasymptotic linear dominance on ℕ^d — on positive functions — is equivalent to
linear dominance"). Guéneau's final preference and Rutanen's are the same definition
wherever the bound is positive.

### 2.4 Isabelle

- **Eberl, `Landau_Symbols`:** `O[F](g) = {f. ∃ c > 0. eventually (λx. norm (f x) ≤ c *
  norm (g x)) F}` (line 30). Composition is through `filterlim h F G`, the same side
  condition as Coq's and Mathlib's.
- **Avigad and Donnelly 2004, `BigO`:** the older library, still shipped. `O(f) = {h. ∃ c.
  ∀ x. |h x| ≤ c * |f x|}`: **uniform, no threshold**. The paper says why: the eventual
  reading is recovered as "`O(g)` eventually" or "`O(g)` on S" when wanted, and they note
  that `x + 1 ∈ O(x²)` "is false on our strict reading" over the naturals. They used it
  towards the prime number theorem.
- **Zhan and Haslbeck 2018:** for each procedure, a runtime function `f_time` of the size,
  defined by recursion; a Hoare triple saying the program runs in `f_time (length xs)`
  credits on every input; then `f_time ∈ Θ(λn. n * ln n)` with Eberl's library. Two variables
  use the product filter (`∀ n, m ≥ N`). So O is applied to a function of numbers, never to
  the program.
- **Haslbeck and Lammich 2021** (LLVM with time): the refinement proofs carry concrete cost
  functions throughout. The asymptotic result is a last step: `introsort_impl_allcost n =
  4693 + 5 * log n + 231 * n + 455 * (n * log n)`, "which, in turn, is routinely proved to
  be in O(n log n)".
- **Nipkow and others, *Functional Algorithms, Verified!*:** running-time functions `T_f`
  and concrete bounds only. §1.5.3: this "avoids the more sophisticated machinery of
  asymptotic notation … we have intentionally lowered the entry barrier … Of course this
  comes at a price: one has to come up with and reason about somewhat arbitrary constants".
  O appears only in the prose.

### 2.5 Lean

- **Mathlib:** `f =O[l] g ↔ ∃ c, ∀ᶠ x in l, ‖f x‖ ≤ c * ‖g x‖` (Defs.lean:99). The uniform
  form is the filter `⊤` (`isBigO_top`, Lemmas.lean:67). `isBigO_nat_atTop_iff`
  (Lemmas.lean:670): on ℕ the eventual and uniform forms agree when `g x = 0 → f x = 0`.
  Composition is `IsBigO.comp_tendsto` (Basic.lean:261), with the map tending to the filter.
  A constant is O(g) only when `g` is eventually bounded away from 0
  (`isBigO_const_left_iff_pos_le_norm`, Lemmas.lean:173). (SW-5645 cited the same four; I
  re-read them.)
- **CSLib:** no O. Merge sort is `(mergeSort xs).time ≤ n * clog 2 n`
  (Cslib/Algorithms/Lean/MergeSort/MergeSort.lean:190). The query-complexity side defines
  `UpperBound prog size bound := ∀ oracle n x, size x ≤ n → queries ≤ bound n`
  (Query/Bounds.lean:26), with a lemma for monotone bounds. `clog` rounds up, which is how
  they avoid a `+ 1`.

### 2.6 Others that avoid O, and why

- **calf** (Niu, Sterling, Grodin, Harper): results are `isBounded(A; e; c)` with a concrete
  cost, such as merge sort's `log2 |l| · |l|` (rounded up, if I read the extract rightly). The
  Agda library also has a `BigO` record:
  `∃ n' k, ∀ a, n' ≤ |a| → IsBounded (f a) (k · g |a|)`, a threshold on a size of the input
  (Calf/Data/BigO.agda).
- **Charguéraud and Pottier, union-find:** concrete credits (`α(N) + 2` for `find`). Not by
  choice: the authors' blog says they would rather write "O(α(N))" for modularity, and that
  "which notion of 'going to infinity' we should choose is not obvious, and all are not
  equivalent" (read through a summarising fetch; the paper itself not read). Fistful of
  Dollars is their answer.
- **RaML** (Hoffmann and others): infers concrete polynomial bounds with constants. From
  memory; not read today.

### 2.7 Textbooks

Read only through Rutanen's quotations and a search summary, except where said.

- **CLRS:** threshold in one variable. Two variables in an exercise: 2nd edition "all
  large", 3rd edition "`n ≥ n₀` or `m ≥ m₀`" (Rutanen §1.6; a solutions site confirms the
  3rd edition's wording). 4th edition not checked.
- **Graham, Knuth and Patashnik, *Concrete Mathematics*:** from memory, not checked today:
  chapter 9 first defines `f(n) = O(g(n))` "for all n" as `∃ C, |f(n)| ≤ C·|g(n)|` for all
  `n`, and gives the threshold form separately as the meaning of "as n → ∞". If so, it
  treats uniform as the base case, as Avigad and Donnelly do.
- **Wikipedia today** (through a summarising fetch): the lead definition is a bound "for all
  x ∈ D", with "large enough x" as the convention for positive integers; its several-
  variables examples say "the bound is uniform in both variables".
- **With `+ d`:** the only places I found the additive constant are Rutanen's "affine
  dominance" and an Aho, Hopcroft and Ullman exercise he cites ("cofinite affine
  dominance"). No mechanised library uses it. I found no course notes built on it.

## 3. The options

`t: s → Nat` is a time function on inputs, `g: s → Nat` the bound on the same inputs, with
sizes named by `where`. Definitions are in std's style; (a), (b) and (f) are sketches.

**(a) Threshold on a size** (CLRS; calf's `BigO`).

```
def Cost.OFrom [s: Type] (size: s → Nat) (g t: s → Nat): Prop :=
  ∃ (c n0: Nat) => ∀ (x: s) => n0 ≤ size x → t x ≤ c * g x
```

**(b) Filter-based** (Coq bigO, Isabelle `Landau_Symbols`, Mathlib). `Filter s` is a
well-behaved set of "large" sets of inputs; `Eventually F p` says `p` holds on one of them.

```
def Cost.OAt [s: Type] (F: Filter s) (g t: s → Nat): Prop :=
  ∃ (c: Nat) => Eventually F (x => t x ≤ c * g x)
```

The filters that matter for sizes `(n, m)`: *product* (both large; Zhan and Haslbeck, CLRS
2nd ed.); *norm* (either large, which on naturals is all but finitely many; Guéneau's
preference, CLRS 3rd ed., Howell's `O∃`); *mixed* (`n` large, every `m`); *restricted* (only
where `m ≤ n * n`); *universal* (everything: this is (d)). (a) is (b) at the filter "size
large".

**(c) Uniform with an additive constant** (current; Rutanen's affine dominance).

```
def Cost.O [s: Type] (g t: s → Nat): Prop := ∃ (c d: Nat) => ∀ (x: s) => t x ≤ c * g x + d
```

Equivalently `∃ C, ∀ x, t x ≤ C * (g x + 1)`: (d) applied to `g + 1`.

**(d) Strict uniform** (Rutanen's linear dominance; Avigad and Donnelly; Mathlib at `⊤`).

```
def Cost.Dominates [s: Type] (g t: s → Nat): Prop := ∃ (c: Nat) => ∀ (x: s) => t x ≤ c * g x
```

**(e) No O.** Only explicit bounds, `∀ xs, f.time xs ≤ 64 * (n * (n.log2 + 1)) + 15`, as
std's `…AtMost` theorems are today. Variant (e′), Guéneau's "abstract constants": `∃ a b, ∀
xs, f.time xs ≤ a * n + b`, which is (c) written out for one shape of bound.

**(f1) Howell's `Ô`.** Threshold on all sizes, for the functions and their running maxima.
For a bound that never decreases in any size it is equivalent to "read every size as at
least some constant" (my derivation, from his conditions 3.1 and 3.2):

```
def Cost.OPadded [s: Type] (sizes: s → Sizes) (g: Sizes → Nat) (t: s → Nat): Prop :=
  ∃ (c pad: Nat) => ∀ (x: s) => t x ≤ c * g ((sizes x).atLeast pad)
```

So `O(m * n)` under (f1) is at most a constant times `(m + 1) * (n + 1)`.

**(f2) Guéneau's `specO`.** A cost function between the program and the O:

```
def Cost.OSpec [s: Type] (F: Filter Sizes) (sizes: s → Sizes) (g: Sizes → Nat) (t: s → Nat): Prop :=
  ∃ (cost: Sizes → Nat) => (∀ (x: s) => t x ≤ cost (sizes x)) ∧ Monotone cost ∧ Cost.OAt F g cost
```

With the product filter this is (f1). With one size and a nondecreasing `g` that is
eventually at least 1 it is exactly (c) (§4.3).

## 4. Pros and cons

### 4.1 Four test cases

Shapes taken from the proofs we have.

1. **One size.** `sortWith.time`, `n = xs.length`, true cost about `n * (log2 n + 1)`;
   costs at least 1 on the empty list, where `n * log2 n = 0` (List/SortTime.sw:292).
2. **Two sizes.** `Bag.fromList.time`, `n` items, `d` distinct; true cost about `n * (log2 d
   + 1)`; `d` can stay 1 while `n` grows (Bag/Time.sw:108-114).
3. **Composing.** Day 1 part 1 counts `n` IDs into `d ≤ n` counts, sorts the counts, walks
   them; wanted: O(n log n) in `n` (Day01/Proofs/Cost.sw:57-80).
4. **A loop.** `u` iterations, each a call whose cost is O(g) (Howell's and Rutanen's test).

| | 1. sort | 2. bag: is `O(n * log2 d)` true? | 3. sort's bound in `d`, used at `d ≤ n` | 4. loop: `u` × O(g) is O(u·g)? |
| --- | --- | --- | --- | --- |
| (a) threshold | `O(n * log2 n)`, from `n ≥ 2`; silent on shorter lists | yes with "both ≥ 2"; silent on `d = 1` | **fails**: the bound says nothing when `d < 2` | no (Howell) |
| (b) product filter | same | yes; silent on `d = 1` | **fails** unless the map tends to infinity; `d` needn't | no; yes with three side conditions |
| (b) norm filter | same | **no**: `d = 1`, `n` large is not excluded; write `n * (log2 d + 1)` | fails for the same reason; works via (f2) | no in general |
| (c) current | `O(n * log2 n)` | **no**; write `n * (log2 d + 1)` | works: `Cost.compose`, then `Cost.comp` by monotonicity | **no**; O(u·(g + 1)) |
| (d) strict | `O(n * log2 n + 1)` | no; `O(n * (log2 d + 1) + 1)` | works, same lemmas | **yes**, no condition |
| (e) none | `≤ 64 * (n * (n.log2 + 1)) + 15` | explicit | works by arithmetic; constants leak into the caller | by arithmetic |
| (f1) Howell | `O(n * log2 n)` | **yes**, and it covers `d = 1` | works if `g` is nondecreasing | yes if `g` is nondecreasing |
| (f2) specO | as its filter | as its filter | works: this is what monotone `cost` is for | with the summation conditions |

### 4.2 Option by option

**(a) Threshold, and (b) filters, attached directly to the program's cost.**

- *Can state:* exactly the textbook sentence. Lower-order terms vanish: `n + 1` is `O(n)`,
  `m * n + 1` is `O(m * n)` on the product filter. Restricted filters can state "for graphs,
  where `m ≤ n²`". Little-o, Ω and Θ come from the same machinery.
- *Can't state:* anything about inputs below the threshold. There are infinitely many of
  them when a size is small but the input isn't (lists of one huge number; `d = 1` with any
  `n`), and the definition lets their cost be unbounded.
- *Several sizes:* the filter is part of the statement, and readers must know which. Product
  can't be specialised; norm can't drop `+ 1` terms.
- *Lemmas with side conditions:* constant (`g` bounded away from 0, or tending to
  infinity); composition (the map tends to the filter); loop sums (three conditions);
  `ofLe` from an explicit bound with a constant term (`g` eventually ≥ 1). Sum, max,
  product, transitivity: none.
- *Proofs in Stitchwort:* each explicit bound becomes a threshold plus an inequality under
  the hypothesis `n0 ≤ n`; composing needs a `Tendsto` proof per size map. Std would need
  filters (a few hundred lines before the first bound) for (b).
- *`where` sugar:* must say which sizes grow: `f.time ∈ O (m * n) where n := …, m := … as n,
  m → ∞`, or `as n → ∞` for "every m". A default (all named sizes) hides the choice Guéneau
  says must be explicit.
- *Automation:* `arithmetic` works under the threshold hypothesis; the `Eventually` and
  `Tendsto` goals need their own lemmas or a tactic (Coq's library ships tactics for
  exactly these; Isabelle has Eberl's).
- *Reader:* matches the textbook word for word.
- *Pitfalls:* the three unsound steps of §2.1-2.3 are all in this family. A machine-checked
  setting refuses them, so the cost is not unsoundness but **bounds that can't be used by
  callers**, which is why Coq and Isabelle use (f2) instead of attaching O to the program.

**(c) Uniform with `+ d` (current).**

- *Can state:* one-size bounds in textbook spelling, true on every input. `O(n * log2 n)`
  implies the textbook sentence wherever `g` is eventually ≥ 1 (SW-5645 §2).
- *Can't state:* "exactly zero cost where `g` is 0"; `O(0) = O(1)` (Rutanen's "zero-
  separation fails"). Irrelevant while every call costs at least 1.
- *Several sizes:* one bound in all of them; specialising any size is substitution. A term
  that vanishes on an infinite set while cost remains must be written: `n * (log2 d + 1)`,
  `m * n + n`. This is Guéneau's "price to pay to allow specializing".
- *Lemmas:* everything in Cost.sw holds with no side condition, including `const` and
  composition through any map (`Cost.compose`, Cost.sw:118; Rutanen Theorem G.76).
  **Product and loop rules fail** as usually written; the true forms carry `+ 1`: `t ∈ O(f)`
  and `u ∈ O(g)` give `t * u ∈ O((f + 1) * (g + 1))`. Std has neither today (SW-5645 §3).
- *Proofs:* `Cost.ofLe _ _ 686 384 (ids => arithmetic [part1AtMost ids, …])`: the explicit
  bound with its constant term plugs in directly (20 uses).
- *`where` sugar:* as today.
- *Automation:* unfolds to `∃ c d, ∀ x, t x ≤ c * g x + d`, a linear fact once `g x` is
  treated as an atom.
- *Reader:* spelling matches; meaning is "constant times `g + 1`, everywhere". The mismatch
  is silent in two cases: `O(0)`-like bounds, and two-size bounds where a textbook reader
  expects `O(n * log2 d)` to be acceptable.
- *Pitfall:* someone adds the product rule without the `+ 1`s; the kernel will refuse, so
  the risk is wasted time, not unsoundness. Day 1's header already says "O(n log d)" for a
  theorem that is `n * (log2 d + 1)` (Day01/Proofs/Cost.sw:4).

**(d) Strict uniform.**

- *Can state:* what is written is what is meant: at most a constant times `g`, everywhere.
  `O(0)` is "costs nothing".
- *Can't state:* `O(n)` or `O(n * log2 n)` for anything that costs a call on the empty
  input. Every bound needs a positive `g`: `O(n + 1)`, `O(n * log2 n + 1)`, `O(n * (log2 d +
  1) + 1)`. Guéneau found this "not completely satisfactory"; Avigad and Donnelly accepted
  it.
- *Several sizes:* as (c), and a little stricter.
- *Lemmas:* **all of them, unconditionally**: Rutanen's characterisation. Product, loop,
  sum over a subset, composition, restriction to a branch. `const` needs `g ≥ 1` (which a
  positive bound has). `ofLe` takes one constant: `t x ≤ c * g x + d` needs `g x ≥ 1`.
- *Proofs:* as (c) with one more `arithmetic` fact per bound (`1 ≤ g x`).
- *`where` sugar:* unchanged; bounds are written with their `+ 1`.
- *Automation:* as (c).
- *Reader:* an attentive reader is never misled; a casual one wonders about the `+ 1`. Hover
  would say "time O(n + 1)".
- *Pitfall:* none known. This is the only definition in the survey with a published proof
  that the informal rules are all valid for it.

**(e) No O.**

- *Can state:* the most: exact counts, the constants themselves.
- *Can't state:* a bound that survives a change of constants. Guéneau's `length` example:
  publishing `|l| + 1` rules out the faster implementation that takes `|l| + 2`, and
  changing it means "updating the specification and proof of every (direct and indirect)
  client … which is intolerable". Nipkow accepts "somewhat arbitrary constants" for a
  textbook; CSLib and calf do the same at small scale.
- *Everything else:* no definition, no lemmas, no side conditions; `arithmetic` does it all.
- *Reader:* `≤ 343 * (n * (n.log2 + 1)) + 41` is unambiguous but not what anyone asks for;
  hover and docs would have to derive the "O(n log n)" reading informally.
- *Where we are:* every composition in the repo is done this way today (§6.1).

**(f1) Howell's `Ô`, as padded sizes.**

- *Can state:* multi-size bounds in textbook spelling that are still usable at small sizes:
  `O(n * log2 d)` for the bag, `O(m * n)` for a function that costs `n` at `m = 0`.
  Specialising `m := 0` gives `c * pad * n`, which is right.
- *Can't state:* bounds that decrease in a size (`n - m`, `n / d`); the definition needs
  the bound nondecreasing, as a checked side condition or a restricted grammar of bounds.
- *Lemmas:* Howell proves sum, product and loop rules for nondecreasing bounds. Composition
  through a size map needs the map to respect the order on sizes.
- *Proofs:* every unfolding has `max pad n` in it; explicit bounds need an extra step to
  get there.
- *`where` sugar:* spelling unchanged, but the sizes become part of the meaning (today
  they are only `let`s inside `g`, docs/syntax.md:2126-2131), and `g` must be checked
  nondecreasing.
- *Reader:* closest to textbook intuition in several sizes ("pretend every size is at
  least 1 or 2"). But `O(m * n)` now admits a cost of `m + n`, which (c) and (d) would make
  the author write down.
- *Pitfall:* no mechanisation exists in this form; Guéneau reaches it only via (f2).

**(f2) `specO`: a monotone cost function, then a filter O.**

- *Can state / several sizes:* everything (b) can, and callers can use it: they get a
  pointwise bound `t x ≤ cost (sizes x)` and monotonicity.
- *Lemmas:* (b)'s side conditions, plus monotonicity and nonnegativity goals for every
  cost function (their library has tactics for these).
- *Proofs:* two phases, as Guéneau describes: synthesise a cost expression from the callees'
  abstract cost functions, then prove it is dominated. The callee's constants never appear.
- *`where` sugar:* as (b), and the statement hides an existential function.
- *Reader:* textbook wording, backed by the most careful mechanised treatment there is.
- *Cost:* the most machinery of any option: filters, limits, monotonicity, a filter choice
  per statement.

### 4.3 How the options relate

- (c) is (d) on `g + 1`. They have the same strength and the same composition behaviour;
  they differ in spelling and in whether the product rule needs `+ 1`.
- (f2) with one size and a nondecreasing `g` that is eventually ≥ 1 **is** (c) (my
  derivation). From `specO`: beyond the threshold `cost n ≤ c * g n`; below it `cost n ≤
  cost n0`, a constant `d`, by monotonicity; so `t x ≤ c * g (size x) + d`. Back: `cost :=
  c * g + d` is monotone and eventually at most `(c + d) * g`. So for the one-size bounds we
  have, the current definition says what Coq's specification says.
- (f2) with the product filter is (f1) (Guéneau §9.1), which for `m * n` means `(m + 1) *
  (n + 1)`.
- (b) with the norm filter and a bound that is never 0 is (d) (Rutanen).
- So "O(m·n)" has three live readings: at most a constant times `m·n` (d, norm filter);
  times `m·n + 1` (c); times `(m + 1)·(n + 1)` (f1, product filter with monotone costs).
  Only the first two refuse a cost of `n` at `m = 0`.

### 4.4 Pitfalls that no definition removes

- **A constant that depends on a parameter.** Guéneau's (1) and (4). Our sugar has this:
  `List.map.time ∈ O (n) where n := xs.length, fTime := x => k`, for a theorem parameter
  `k`, is "for each `k`, there are constants" (docs/syntax.md:2122-2125). True, and the
  constants grow with `k`; a reader may take it as uniform in `k`. The honest form puts `k`
  in the bound: `O (n * k)` or `O (n * (k + 1))`.
- **Finite domains.** Everything on a finite type is O(1) under every option (SW-5645 §4,
  Day 2's `distanceToConstant`).
- **What is counted.** Calls, with unit-cost arithmetic: SW-5645 §4's list. Nipkow states
  the same caveat.

## 5. Comparison

| | (a) threshold | (b) filter | (c) `+ d` (current) | (d) strict | (e) none | (f1) Howell | (f2) specO |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Usable by a caller on every input | no | no | yes | yes | yes | yes | yes |
| Composition through any size map | no | needs `Tendsto` | yes | yes | yes | order-preserving maps | via monotone cost |
| Product / loop rule | fails in 2+ sizes | product yes; loop 3 conditions | needs `+ 1` | **yes** | n/a | yes, `g` nondecreasing | with conditions |
| Constant ∈ O(g) | `g` eventually ≥ 1 | `g` → ∞ | yes | `g ≥ 1` | n/a | `g` eventually ≥ 1 | as filter |
| One size reads `O(n log n)` | yes | yes | yes | no: `+ 1` | no O | yes | yes |
| Two sizes: `O(n log d)` for the bag | yes, silent at `d = 1` | product yes; norm no | no | no | n/a | **yes, sound** | as filter |
| Hides constants from callers | yes | yes | yes | yes | **no** | yes | yes |
| Unfolds to a plain inequality | under a hypothesis | no | yes | yes | is one | with `max` | no |
| New machinery in std | small | filters, limits | none | none | none | size tuples, monotone check | filters, limits, monotone |
| Matches the textbook sentence | exactly | exactly | implies it, one size | implies it | no | implies it | exactly |
| Published proof the rules are valid | no (counterexamples) | with side conditions (Coq) | all but the loop rule (Rutanen) | **all** (Rutanen) | n/a | on paper (Howell) | Coq |
| Mechanised users | calf | Coq, Isabelle, Mathlib | none found | Isabelle `BigO`, Mathlib `⊤` | Isabelle FAV, CSLib, calf | none | Coq (CFML) |

## 6. Recommendation

### 6.1 A finding first: we don't compose with O yet

Every `∈ O` theorem in the repo is proved by `Cost.ofLe` (or `unscale` of it) from an
explicit `…AtMost` theorem. No proof outside Cost.sw uses `Cost.compose`, `Cost.comp`,
`Cost.add`, `Cost.addSum`, `Cost.addMax`, `Cost.trans`, `Cost.scale`, `Cost.const` or
`Cost.mono` (grep over `aoc/` and std, 3 Dec). Callers consume the explicit bounds, constants
and all: Day 1's `part1AtMost` has the sort's `64` in a `regroup` step
(Day01/Proofs/Cost.sw:74). So today we are in option (e), with O as a label on the result,
which is where Isabelle's FAV and Haslbeck and Lammich are. The proposal's aim, "constants
then don't leak into callers, so std can change a helper without breaking them"
(docs/proposals/cost-bounds.md §6.2), is not yet true of any proof.

That matters for this choice, because the options differ most in how well O statements
compose, and we have no experience of it under any of them.

### 6.2 What I'd choose

**Uniform, with (d) as the foundation and (c) as the notation.**

- *Uniform, not eventual.* The two sources that studied composition both end at a bound
  that holds on every input: Rutanen by proof that nothing else has the rules; Guéneau by
  building `specO`, whose program-facing half is a uniform bound, and by preferring the norm
  filter, which is (d) for positive bounds. Our theorems are about each input, get
  specialised (`d ≤ n`, fixed parameters), and must feed `arithmetic`. An eventual O
  attached to `f.time` would be the form the verification literature moved away from; doing
  it properly is (f2), which for one size proves the same thing as (c) with far more
  machinery.
- *(d) underneath.* It is the definition with the complete, condition-free rule set and a
  published characterisation. Std gets `Cost.Dominates` with the product, loop and
  composition rules stated once, without `+ 1` bookkeeping.
- *(c) on top.* `Cost.O g t ↔ Cost.Dominates (x => g x + 1) t`, kept as the meaning of the
  `∈ O (…)` statement, so one-size bounds read as people expect and every existing theorem
  stands. The docs say it in those words: "at most a constant times `g + 1`, on every
  input". SW-5645's bridge theorems to the textbook form still belong here.
- *Not (f1), for now.* It is the only option that makes `O(n * log2 d)` both true and usable,
  and that is attractive. But it changes what O admits (`O(m * n)` would accept a cost of
  `m + n`), needs a monotonicity check on every bound, has no mechanised precedent, and we
  have one two-size bound in std. Worth revisiting when there are ten.
- *Not (e) alone.* It is what we do, and it is why constants leak.

**What changes:** no definition and no statement. Std gains the strict relation and the
rules (c) lacks; the docs gain the precise wording; and a pilot finds out whether composing
by O statements works in practice before anything is built on it.

**If Matt prefers another option:**

- *(d) as the surface too:* about 20 statements gain `+ 1` (8 in std, 6 in each AoC day),
  hover says `O(n + 1)`; one Sonnet lane, 45 min. Nothing else changes.
- *(f1):* a design note first (Opus, 60 min): the `Sizes` type, the monotone check, what
  the sugar elaborates to; then about three lanes.
- *(b)/(f2):* a design note first (Opus, 90 min), then filters in std, the sugar's `as …
  → ∞` clause, tactics for the side conditions: the largest change here, several Opus
  lanes.

### 6.3 Stages

In order. Estimates are agent time.

1. **Strict core and bridges** (Sonnet, 30 min). In `std/Cost/Cost.sw`: `Cost.Dominates`;
   `Cost.O g t ↔ Cost.Dominates (g + 1) t`; product and loop rules for `Dominates`, and
   their `+ 1` corollaries for `O`; SW-5645's two bridges to the threshold form. Header and
   docs/syntax.md wording. Test: `check --std` of `Cost/Cost.sw`. Absorbs SW-5645's tickets
   1 and 2. Blocked on D3906 and D3907.
2. **Pilot: one caller's bound from O statements only** (Sonnet, 45 min). Re-prove Day 1's
   `part1Bound` from `Bag.fromListTimeBound`, the sort's bound and
   `productOfFirstThreeLinear`, using only `Cost.*` lemmas, with no callee constant in the
   proof. Report: lines against today's, which lemmas were missing (a bound in two sizes
   through `Cost.comp`; a sum of three), and whether `arithmetic` copes with abstract
   constants. Don't replace the existing proof. Test: `check` of the Day01 namespace. This
   decides whether stage 3 is worth doing, and gives the first evidence for or against
   (f1).
3. **If the pilot reads well: callers use O** (Sonnet, 2 × 45 min). Day 1 and Day 2 cost
   proofs composed from O statements; the `…AtMost` theorems stay as the explicit facts
   they are proved from.
4. **Wording sweep** (DeepSeek, 15 min): Day 1's header "O(n log d)"; Day 2's raw `Cost.O`
   and `distanceToConstant` (SW-5645's tickets 3 and 4); a note at `List.mapTimeBound` on
   the constant's dependence on `k` (§4.4).

## 7. Questions for Matt

- **D3906: which family should a time bound belong to: true on every input (uniform), or
  true for large enough inputs (the textbook's)?** The problem: a "large enough" bound
  can't be used by a caller that passes small inputs, and with two sizes it has several
  meanings. The change if uniform: none to the definition. What it does: every bound is a
  plain inequality a caller can use; the textbook sentence follows from it for one size.
  [rec: uniform. It is where the two studies of composition (Rutanen; Guéneau and others)
  end up, and the textbook form done properly needs a hidden cost function, monotonicity
  and filters to say, for one size, the same thing.]
- **D3907: should the surface keep the hidden `+ 1`?** That is: `sort.time ∈ O (n * log2
  n)` meaning "at most a constant times `n log n + 1`" (as now), or the strict reading,
  where it must be written `O (n * log2 n + 1)` and hover shows that. [rec: keep it hidden,
  with the strict relation underneath as `Cost.Dominates` and the docs saying "`g + 1`".
  The strict spelling is more honest and has the cleaner theory, but `O(n + 1)` on every
  hover is a steady cost for a distinction that only matters in the product rule.]
- **D3908: with several sizes, stay strict, or adopt Howell's reading?** Strict (now):
  `O (n * log2 d)` is false for the bag, because of `d = 1`, and the author writes `n *
  (log2 d + 1)`. Howell's: every size is read as at least a constant, so `O (n * log2 d)` is
  true and still usable at `d = 1`, but `O (m * n)` would also accept a cost of `m + n`.
  [rec: stay strict for now, and look again after the pilot and a few more two-size bounds.
  The strict form makes the author write the term a caller can hit; Howell's has no
  mechanised precedent and needs a monotonicity check on every bound.]

D3909 unused.

## Calls I made

- Treated "the program is O(g)" under the eventual family as two different options: O
  attached to the time function directly ((a), (b)), and Guéneau's cost-function
  specification (f2). The literature uses only the second for programs.
- Wrote Howell's `Ô` as "padded sizes" for nondecreasing bounds; that equivalence is mine.
- Kept `Cost.O`'s two-constant form in stage 1 rather than restating it through
  `Dominates`: `Cost.ofLe` with `c` and `d` is what 20 proofs use. Reversible.
- Put the composition pilot ahead of everything except the small std lane, and did not
  make it a D question: it is sequencing.
- Did not propose Ω or Θ. Under a uniform O they are Rutanen's `g ∈ Ω(f) ⟺ f ∈ O(g)`; no
  proof needs them yet.

## Tickets to file

Stages 1-4 of §6.3, as written there. Stage 1 replaces SW-5645's proposed bridge and
`Cost.mul` tickets; stage 4 replaces its wording tickets. One more finding:

- **Thesis slip, no action:** the `m·n + n + 1 ≼ m·n + n` claim in Guéneau's thesis §5.4
  (§2.3 above). Recorded here in case the thesis is cited for it.

## Not covered

- Whether `.time` counts the right thing (SW-5533's subject).
- Amortised bounds, and average-case or randomised bounds.
- Little-o, and asymptotic equivalence.
- Whether `arithmetic` copes with abstract multiplicative constants (`c * (n * log2 n)`
  with `c` a variable): the pilot will show.
- Rutanen's proofs (Chapter 4 and the appendices) were not checked, only the statements.

## 8. Sources

Read today (PDF text extracted, or source file fetched):

- K. Rutanen, *O-notation in Algorithm Analysis*, arXiv 1309.3210 (the PDF arXiv serves
  today: v32 stamp, title page dated 2024). Chapters 1-2, §4 statements, Appendix G, Table
  G.1. https://arxiv.org/abs/1309.3210
- R. Howell, *On Asymptotic Notation with Multiple Variables*, KSU TR 2007-4, 2008. §1-3.
  https://people.cs.ksu.edu/~rhowell/asymptotic.pdf
- A. Guéneau, *Mechanized Verification of the Correctness and Asymptotic Complexity of
  Programs*, PhD thesis, 2019. Chapters 3-5 and §9.1.
  https://gallium.inria.fr/~agueneau/phd/manuscript.pdf
- A. Guéneau, A. Charguéraud, F. Pottier, *A Fistful of Dollars*, ESOP 2018. Fig. 5 and the
  passages on filters and Howell; the thesis chapters are its extended version.
  https://armael.deuxfleurs.page/publis/gueneau-chargueraud-pottier-coq-bigO.pdf
- B. Zhan, M. Haslbeck, *Verifying Asymptotic Time Complexity of Imperative Programs in
  Isabelle*, IJCAR 2018. §2.2, §3.1, §4.2. https://arxiv.org/abs/1802.01336
- M. Haslbeck, P. Lammich, *For a Few Dollars More*, ESOP 2021. The passages stating the
  O(n log n) result. https://link.springer.com/chapter/10.1007/978-3-030-72019-3_11
- T. Nipkow and others, *Functional Algorithms, Verified!*, 2021 draft, §1.5.
  https://wwwnipkow.in.tum.de/teaching/fds/SS21/assets/book-draft.pdf
- Isabelle, `HOL/Library/Landau_Symbols.thy` (Eberl), lines 20-35, 550-562, 711, 1496.
  https://github.com/isabelle-prover/mirror-isabelle/blob/master/src/HOL/Library/Landau_Symbols.thy
- Isabelle, `HOL-ex/BigO` (Avigad, Donnelly), the definition.
  https://www.isabelle.in.tum.de/library/HOL/HOL-ex/BigO.html
- J. Avigad, K. Donnelly, *Formalizing O Notation in Isabelle/HOL*, IJCAR 2004. Definition
  1 and the discussion after it. https://www.andrew.cmu.edu/~avigad/Papers/bigo.pdf
- Mathlib, `Mathlib/Analysis/Asymptotics/{Defs,Basic,Lemmas}.lean`, `master` on 3 Dec 2026.
  https://github.com/leanprover-community/mathlib4/tree/master/Mathlib/Analysis/Asymptotics
- CSLib, `Cslib/Algorithms/Lean/MergeSort/MergeSort.lean` and
  `Cslib/Algorithms/Lean/Query/Bounds.lean`, `main` on 3 Dec 2026.
  https://github.com/leanprover/cslib
- Y. Niu, J. Sterling, H. Grodin, R. Harper, *A cost-aware logical framework*, POPL 2022
  (searched for its bound statements, not read through), and agda-calf's
  `src/Calf/Data/BigO.agda`. https://arxiv.org/abs/2107.04663
  https://github.com/jonsterling/agda-calf/blob/main/src/Calf/Data/BigO.agda

Read through a summarising fetch or search summary (quotations are as the tool returned
them):

- Guéneau's blog post on verified complexity with CFML.
  https://gallium.inria.fr/blog/formally-verified-complexity-with-cfml-part-1
- Wikipedia, "Big O notation". https://en.wikipedia.org/wiki/Big_O_notation
- CLRS 3rd edition, exercise 3.1-8, via a solutions site.
  https://donrwalsh.github.io/CLRS/solutions/03/e3.1-8.html
- A CSLib Zulip thread on time complexity (design discussion only).
  https://leanprover-community.github.io/archive/stream/513188-CSLib/topic/Proposal.20on.20Time.20Complexity.html

Not read; cited from another source or from memory, as marked in the text:

- Knuth, *The Art of Computer Programming* vol. 1 (1968, 1973), and "Big Omicron and Big
  Omega and Big Theta" (1976); Aho, Hopcroft and Ullman (1974); CLRS 2nd edition: via
  Rutanen §1.5-1.6.
- Graham, Knuth, Patashnik, *Concrete Mathematics*, chapter 9: from memory.
- RaML: from memory.
- Charguéraud and Pottier's union-find paper (ITP 2015, JAR 2017): via the blog and a search
  summary.
- Haslbeck and Lammich, *Refinement with Time* (ITP 2019, the NREST paper): not fetched;
  their ESOP 2021 paper stands in for it.
- Affeldt, Cohen, Rouhling (Coq, mathcomp-analysis): via Guéneau §9.1.
- CLRS 4th edition: not checked.
- Rutanen's journal version (*Minimal characterization of O-notation in algorithm
  analysis*, TCS 2018), which drops one of the primitive properties: abstract only.
