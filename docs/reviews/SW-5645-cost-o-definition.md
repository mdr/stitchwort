# SW-5645: is `Cost.O` the right definition of big-O?

3 Dec 2026. Paper review: nothing was built, run or changed. Claims about the code cite
file:line; the equivalences and counterexamples are pencil-and-paper arguments, short
enough to check by eye, and none is machine-checked yet (stage 1 below would do that).
Mathlib and Wikipedia facts were read today from the sources listed at the end.

## 1. In plain words

**The problem.** We write `solve.time ∈ O (m * log2 m)` and a reader takes it to mean
what their algorithms textbook means. Our definition is not the textbook's:

```
ours      Cost.O g t := ∃ c d, ∀ x, t x ≤ c * g x + d          (std/Cost/Cost.sw:21)
textbook  ∃ M n₀, ∀ n ≥ n₀, t n ≤ M * g n
Mathlib   f =O[l] g ↔ ∃ c, ∀ᶠ x in l, ‖f x‖ ≤ c * ‖g x‖         (isBigO_iff; l = atTop)
```

So: do they say the same thing, and if not, which of ours are weaker than they look?

**The answer.** Ours is the same as "`t` is at most a constant times `g + 1`, on every
input, with no exceptions":

```
Cost.O g t  ↔  ∃ C, ∀ x, t x ≤ C * (g x + 1)
```

(Left to right take `C = max c d`; right to left take `c = d = C`.) For every bound we
have proved, that is **at least as strong** as the textbook statement, and it implies
it. It differs only where `g` is 0: there the textbook form demands nothing below its
threshold and exactly 0 above it, and ours allows a constant. That is the "O(0) = O(1)"
quirk, and it is the whole of the difference.

**Recommendation.** Keep the definition. Add three small bridge theorems to std so the
relation to the textbook form is a checked fact instead of a sentence in a doc comment,
and say "constant times `g + 1`, on every input" where the docs explain `O`. One lane,
about 30 minutes.

## 2. Equivalence

Three settings matter, because our time functions take *inputs* (a `Text`, a list, a
tuple of arguments), not numbers.

### 2.1 Functions of one number (`t g: Nat → Nat`)

- **Textbook ⇒ ours, always.** Below `n₀` there are finitely many `n`; let `d` be the
  largest `t n` among them. Then `t n ≤ M * g n + d` everywhere.
- **Ours ⇒ textbook, when `g n ≥ 1` from some point on.** Past that point
  `c * g n + d ≤ (c + d) * g n`.
- **That condition is exact.** The constant function `t = 1` is always in ours
  (`Cost.const`, Cost.sw:43). It is in the textbook class only if `1 ≤ M * g n` for all
  large `n`. So the two classes are equal precisely when `g` is eventually at least 1,
  and otherwise ours is strictly larger.

Mathlib's `IsBigO` at `atTop` on `ℕ` is the textbook form (the filter's "eventually" is
"for all `n ≥ n₀`"). Mathlib records the same boundary: `isBigO_nat_atTop_iff` says
`f =O[atTop] g ↔ ∃ C, ∀ x, ‖f x‖ ≤ C * ‖g x‖` under the hypothesis
`∀ x, g x = 0 → f x = 0`. The zeros of `g` are where "eventually" and "everywhere" part
company there too. In Mathlib's terms ours is `t =O[⊤] (g + 1)` (`isBigO_top`).

Wikipedia's article, as it reads today, gives the *general* definition as a bound "for
all x∈D" on a domain, with `g` non-negative, and calls the `x → ∞` threshold form "a
more restrictive and somewhat conflicting definition" that is "still in common use",
especially in computer science. So ours is closer to its first definition than Matt's
comparison suggested: uniform over the whole domain, with `g + 1` in place of `g`.

### 2.2 Concrete cases

| `g` | `t` | Ours | Textbook / Mathlib `atTop` | Everywhere, no `+ d` (Mathlib `⊤`) |
| --- | --- | --- | --- | --- |
| `0` | `1` | yes (`c = 0, d = 1`) | **no**: needs `1 ≤ M * 0` | no |
| `n mod 2` | `1` | yes | **no**: fails at every even `n` | no |
| `log2 n` | `1` | yes | yes (`n₀ = 2`) | **no**: `log2 0 = log2 1 = 0` |
| `n * log2 n` | `n * (log2 n + 1)` | yes (`c = 2, d = 1`, `Nat.mulLog2SuccLe`, Nat/Bits.sw:187) | yes (`n₀ = 2, M = 2`) | **no**: at `n = 1`, `1 ≤ C * 0` |
| `n * m` (two sizes) | `n` | **no**: at `m = 0`, needs `n ≤ d` | yes if the threshold is "both `n, m ≥ 1`" | no |
| `n * log2 d` (two sizes) | `n` | **no**: at `d = 1`, needs `n ≤ d'` | yes if the threshold is "both large" | no |

Rows 1 and 2 are where ours is looser: only where `g` is 0 infinitely often, and only by
a constant. Rows 3 and 4 are the log cases the brief asks about: `g` is 0 at sizes 0
and 1 only, so ours and the textbook agree, and the strict "everywhere" form could not
state `O(n log n)` at all (a sort of one item costs at least one call). That is what
`+ d` is for.

Rows 5 and 6 are where ours is **stricter**, and rightly. With two sizes the textbook
has no single meaning: "for all large inputs" has to say which sizes are large. If both
must be, a bound `O(n * m)` says nothing about `m = 0` with `n` huge. Ours says the cost
there is at most a constant, so a function that takes `n` steps when `m = 0` is not in
`O(n * m)`; its author must write `O(n * m + n)`. Row 6 is live in std: counting `n`
items into a bag with `d` different keys costs about `n` even when `d = 1`, and
`Bag.fromList`'s bound is written `n * (log2 d + 1)` for that reason (Bag/Time.sw:114).

### 2.3 Functions of inputs

The textbook's `T(n)` is "the worst case over inputs of size `n`", a maximum that has
to exist before anything can be said. Ours never forms it: the bound holds for each
input.

- **Ours ⇒ textbook-by-size** when `g x ≥ 1` for every input of size at least `n₀`:
  `∃ M, ∀ x, size x ≥ n₀ → t x ≤ M * g x`.
- **Textbook-by-size ⇏ ours.** There can be infinitely many inputs below the threshold
  (lists of numbers of length 0 or 1, pairs of arguments), and the threshold form lets
  the cost on them be unbounded. Example: inputs `(k, xs)`, size `xs.length`, a function
  that loops `k` times when `xs` is empty and returns at once otherwise. It is `O(1)` by
  size with threshold 1; it is not `Cost.O` of anything in `xs.length`. Ours cannot hide
  that; the threshold form can.

So a `Cost.O` statement in `n * log2 n` also promises that all inputs of size 0 and 1
cost at most one fixed constant, which the textbook statement does not.

## 3. The lemmas

All in `crates/elab/src/std/Cost/Cost.sw`. "Threshold" means the textbook form with a
size and `n₀`, or Mathlib at a filter. "Strict" means everywhere with no `+ d`.

| Lemma | Ours | Threshold | Strict |
| --- | --- | --- | --- |
| `ofLe` (`t ≤ c * g + d`), :31 | holds | **needs** `g ≥ 1` past the threshold, or `d = 0` | **breaks** unless `d = 0` |
| `ofPointwise`, `refl`, `mono`, :36-66 | hold | hold | hold |
| `const` (`O(1) ⊆ O(g)`), :43 | holds | **needs** `g` eventually `≥ 1` | **needs** `g ≥ 1` everywhere |
| `linearInSquare`, :51 | holds | holds | holds |
| `trans`, `add`, `addSum`, `addMax`, `scale`, `unscale`, :55-113 | hold | hold | hold |
| `compose` (through a size map), :118 | holds, no condition | **needs** the map to send large to large | holds |
| `comp` (monotone `g`, `small ≤ large`), :127 | holds | holds | holds |
| `logLinearOfSucc`, :141 | holds | holds (threshold 2) | **false** (size 1) |
| product: `t ∈ O(f)`, `u ∈ O(g)` ⇒ `t * u ∈ O(f * g)` | **false**; not in std | holds | holds |

What this means in practice:

- **`ofLe` is how every bound is made.** All 20 uses outside `Cost.sw` (8 in std, 6 in each AoC day) pass
  `d ≥ 1`, because every call costs at least 1 and most bounds are 0 at the empty input.
  Under the threshold form each would carry a side condition, or the explicit bounds
  would have to be restated without their constant term.
- **`const`** under Mathlib needs exactly the "bounded away from 0" condition:
  `isBigO_const_left_iff_pos_le_norm`.
- **`compose` is the important one.** Mathlib's version, `IsBigO.comp_tendsto`, takes a
  proof that the map tends to the filter. Without it the lemma is false: `t 0 = 5`,
  `g 0 = 0`, `t = g` elsewhere is textbook-`O(g)`, and through the map `y ↦ 0` it
  becomes `5 ∈ O(0)`. This is not a corner case for us. Day 1 sorts `d` counts where
  `d ≤ n` (Day01/Proofs/Cost.sw:65), and `d` may stay 1 while `n` grows; a bound on the
  sort that only speaks about large `d` can't be carried to a bound in `n`. Bounds that
  compose have to hold on every input. This is the strongest reason for our form.
- **The product rule is the one thing ours lacks.** `n` items each costing `O(log2 d)`
  is not `O(n * log2 d)` under ours (row 6 above). The true rule is
  `t * u ∈ O((f + 1) * (g + 1))`, or `O(f * g)` when `f, g ≥ 1` everywhere. Std has no
  product lemma today, so nothing is wrong; whoever adds one must add the `+ 1`s.

Nothing in the file is wrong or mis-described. One wording note: the header's "the
`+ d` makes 'for large enough `x`' unnecessary" (Cost.sw:5-6) is true but undersells the
difference; §6 proposes the replacement.

## 4. The theorems

### Day 1, `dayBound` (Day01/Proofs/Cost.sw:213)

It unfolds to: there are `c, d` with `solve.time input ≤ c * (m * log2 m) + d` for
**every** `Text`, `m = input.length`. From the proof the constants are `c = 4265`,
`d = 3652` (`853 * 5` through `Cost.unscale`; `solveAtMost` at :167 gives
`2131 * m * (log2 m + 1) + 1521`, and `Nat.mulLog2SuccLe` turns that into
`4262 * (m * log2 m) + 3652`).

- **Not vacuous.** The domain is all texts, `m` is unbounded, and `d` is one constant
  for all of them, so it can absorb nothing but the inputs of length 0 and 1.
- **Implies the textbook statement.** `m * log2 m ≥ 1` from `m = 2`, so for every input
  of length at least 2, `solve.time input ≤ 7917 * (m * log2 m)`. The worst case over
  inputs of length `m` is therefore textbook-`O(m log m)`.
- **Says more.** It holds for each input, not a worst case; it covers failed parses
  (:124); and it bounds the two smallest sizes by a constant.

The same holds for `idCountsBound`, `part1Bound`, `part2Bound` (:112-122, `g` zero only
at `n ≤ 1`) and for the linear ones (`parseIdsLinear` :210, `productOfFirstThreeLinear`
:115, `g` zero only at the empty input).

### Day 2 (Day02/Proofs/Cost.sw)

`dayBound` (:158) is the same shape with `c = 758`, `d = 575`; `furthestFirstBound`
(:54), `part2Bound` (:106), `part1Linear` (:35) and `parseProgramLinear` (:82)
likewise. All imply their textbook statements, by the same argument.

One is content-free, under every definition: `distanceToConstant: distanceTo.time ∈
O (1)` (:13). Its domain is pairs of the six colours, 36 inputs, and any function on a
finite domain is `O(1)` in ours, the textbook's and Mathlib's alike. The fact with
content is the line above it, `distanceToAtMost: … ≤ 8` (:11). Harmless, but it is the
brief's "finite domain" case, and the only one.

### What a reader might assume that the theorems don't say

None of these is about the definition of `O`; they are what `.time` counts
(docs/proposals/cost-bounds.md §6.1). A reader of the definition review should still
have them in one place.

1. **Calls, not seconds,** with arithmetic on numbers costing 1 whatever their size.
   Day 1 reads decimal IDs with `toNat`; an ID a million digits long is a million
   unit-cost steps in the bound.
2. **`solve`, not `main`.** Each day's `solve` is defined in the proofs file (Day01
   :155, Day02 :111) because `main` reads and prints. That `main` does nothing costly
   beyond `solve` is read off the code, not proved.
3. **Upper bounds only.** `O`, not Θ: nothing says the sort isn't faster.
4. **Text costs** follow the table D3873 chose, not a measurement (§2.2 of the proposal).
5. **The file headers speak loosely.** Day 1's header says counting is "O(n log d)"
   (:4); the theorem that holds is `n * (log2 d + 1)` (Bag/Time.sw:114), and under our
   definition `O(n * log2 d)` would be false at `d = 1`.

## 5. Options

| | What it is | Costs | Rules out |
| --- | --- | --- | --- |
| **A. Keep, add bridges** (recommended) | Definition unchanged. Three theorems in std relate it to the other forms; docs say "`g + 1`, on every input" | One Sonnet lane, about 30 min, about 50 lines. No statement changes | Nothing |
| B. Keep, restate as `∃ C, ∀ x, t x ≤ C * (g x + 1)` | Same class, one constant | Every `ofLe` proof re-done with a single constant, so explicit bounds like `15 * n + 6` no longer plug in directly | Nothing; buys nothing |
| C. Switch to the threshold form | `Cost.O` takes a size and a threshold, or a filter as in Mathlib | Side conditions on `ofLe` (20 uses), `const` and `compose`; the `where` sugar must say which sizes go to infinity and how (jointly, or each); filters in std if done Mathlib's way. Several Opus lanes | Bounds that hold on small inputs; composing through a size that stays small (`d ≤ n`); honest two-size bounds without extra hypotheses |
| D. Strict, no `+ d` | `∃ C, ∀ x, t x ≤ C * g x` | Every bound restated with `+ 1` (`O(n + 1)`, `O(n * (log2 n + 1))`); `logLinearOfSucc` is false | Writing `O(n)` or `O(n log n)` at all |

Why A. The textbook form is designed for one number going to infinity and a worst-case
function someone has already defined. Our statements are about every input, often in
two sizes, and get composed; C makes each of those harder and the resulting theorems
weaker, to gain a match with a formula that our theorems already imply wherever the
formula makes sense. D is honest but unreadable. B is A with more churn.

**The bridges** (names are the implementer's call):

1. `Cost.O g t ↔ ∃ C, ∀ x, t x ≤ C * (g x + 1)`: the plain reading.
2. To the textbook: `Cost.O g t → (∀ x, size x ≥ n₀ → g x ≥ 1) → ∃ M, ∀ x, size x ≥ n₀ →
   t x ≤ M * g x`.
3. From the textbook, on numbers: for `t g: Nat → Nat`,
   `(∃ M n₀, ∀ n ≥ n₀, t n ≤ M * g n) → Cost.O g t` (induction on `n₀` for the bound
   below it).

With 2, any day can state its textbook corollary in one line if Matt wants it shown
(D3887).

**Proposed wording** for Cost.sw's header and docs/syntax.md "Time bounds" (:2105):
"`t ∈ O(g)` says `t` is at most a constant times `g + 1` on every input. Where `g` is at
least 1 from some size on, that implies the textbook 'for all large enough `n`'
statement (`Cost.…`). It is stricter than the textbook for small inputs and for bounds
in two sizes: `O(n * m)` promises constant cost when `m = 0`. `O(0)` is `O(1)`."

## 6. Questions for Matt

- **D3886: keep `Cost.O` as it is, and add the bridge theorems and the doc wording?**
  [rec: yes. Every proved bound already implies its textbook statement; switching would
  add side conditions to 20 proofs and the composition lemma, and weaken what the
  theorems say about small inputs and two sizes.]
- **D3887: should each AoC day also state its bound in the textbook form** (for example
  `∃ M, ∀ input, input.length ≥ 2 → solve.time input ≤ M * (m * log2 m)`), beside the
  `∈ O (…)` one? [rec: no. One general theorem in std says it for all of them; a second
  statement per day is noise. Worth one worked example in the language guide.]

D3888 and D3889 unused.

## 7. Calls I made

- Treated "textbook" for inputs as "threshold on a named size"; the brief's form is
  stated for numbers only.
- Did not propose a product lemma now: no proof needs one yet. Filed as a ticket with
  the `+ 1` shape so it isn't added wrongly later.
- Left the wording of docs to the bridge lane, with a draft above.

## 8. Tickets to file

In order; 1 is the only one that matters.

1. **Bridge theorems for `Cost.O`** (Sonnet, 30 min). The three in §5 in
   `std/Cost/Cost.sw`, the header and docs/syntax.md wording, a sentence in the guide's
   time-bounds page. Test: `check --std` of `Cost/Cost.sw` only. Blocked on D3886.
2. **`Cost.mul`, the product rule with `+ 1`** (Sonnet, 20 min):
   `t ∈ O(f) → u ∈ O(g) → (x => t x * u x) ∈ O(x => (f x + 1) * (g x + 1))`, and the
   corollary under `f, g ≥ 1`. When a proof first wants it; backlog.
3. **Day 2's `part2Bound` uses raw `Cost.O`** (Day02/Proofs/Cost.sw:106) where its
   neighbours use `∈ O (…) where`; **Day 1's header says "O(n log d)"** (:4) for a
   bound that is `n * (log2 d + 1)`. DeepSeek, 10 min, check of those two namespaces.
4. **Optional:** drop `distanceToConstant` (Day02 :13) or note beside it that `O(1)` on
   a finite type is automatic. Fold into 3.

## 9. Not covered

- Whether `.time` counts the right thing (the cost model, the natives' table, the
  audit): SW-5533's subject, touched only in §4's list.
- Ω and Θ. Lower bounds would need their own definition, and there `+ d` does not carry
  over (a lower bound "up to a constant" is vacuous for bounded `g`).
- Howell's and Guéneau, Charguéraud and Pottier's papers on multi-variable `O`, which
  the proposal cites: not re-read; rows 5 and 6 of §2.2 are argued directly.
- Mathlib's `IsBigO.add` and the scaling lemmas were not looked up; that sums and
  constant factors hold under the threshold form is by the same arithmetic as ours.

## Sources

- Mathlib, `Mathlib/Analysis/Asymptotics/Defs.lean`: `IsBigOWith`, `IsBigO`,
  `isBigO_iff`.
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Asymptotics/Defs.lean
- Mathlib, `Mathlib/Analysis/Asymptotics/Basic.lean`: `IsBigO.comp_tendsto` (l. 261),
  `IsBigO.trans` (l. 311).
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Asymptotics/Basic.lean
- Mathlib, `Mathlib/Analysis/Asymptotics/Lemmas.lean`: `isBigO_top` (l. 67),
  `isBigO_const_left_iff_pos_le_norm` (l. 173), `isBigO_nat_atTop_iff` (l. 670),
  `isBigO_cofinite_iff`.
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Asymptotics/Lemmas.lean
  (Line numbers are `master` on 3 Dec 2026.)
- Wikipedia, "Big O notation", read 3 Dec 2026 through a summarising fetch, so the
  quoted phrases are as that tool returned them.
  https://en.wikipedia.org/wiki/Big_O_notation
