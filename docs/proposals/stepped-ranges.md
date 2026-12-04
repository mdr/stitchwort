# Stepped ranges and strided slices: every n-th element from an offset (SW-5870)

**Status:** design note, 4 December 2026, paper lane. Prompted by the AoC
session (2026 day 4 Reddit thread: about half of ~80 solutions read column
`r` of a period-`p` barcode as `barcode[r::p]` or a stepped range).
Builds on [ranges.md](ranges.md), whose §8 and decision R6 already said:
no step syntax; "if a site needs a step, add a function with named
arguments" (`List.stepRange`). This note says what that function is, adds the
element-side twin, and asks whether to reopen R6.

Claims about Stitchwort are **[checked]** (read on `main` at `53fc2955f`, or
run with main's release binary in a probe) or **[estimate]**. Claims about
other languages cite primary docs or source (Sources, at the end); what I
couldn't verify is left out or marked.

## 1. In short

- **The problem.** Day 4 asks, for each length `p`, whether each column
  `r` (stripes `r, r + p, r + 2p, …`) holds at most one known colour.
  Stitchwort has no way to say "every `p`-th stripe from `r`": the day's
  solution walks every stripe and files it under `index % length`
  (`aoc/src/Aoc/Year2026/Day04/Day04.sw:39-47`) **[checked]**, and std has
  no stepped range, `stepBy`, `everyNth` or `stride` **[checked: grep over
  `crates/elab/src/std`, `aoc/src`, `docs/`]**. The nearest tools are
  `List.chunksOf p |> .transpose` (`List/Toolkit.sw:829`, `:540`), which
  builds every column at once, and `.filter` on `i % p == r`, which walks
  everything and divides at every element.
- **The change.** Two library functions, no syntax:
  - numbers: `List.stepRange (from) (until) (step)`, the numbers `from,
    from + step, …` below `until`, built directly (O(count), not a filter
    over `from ..< until`);
  - elements: `xs.everyNth step (from := r)`, Python's `xs[r::step]`, on
    `List`, `Array` (O(n / step) run time, by index) and `Text`.
  - Step 0 gives just the start (`[from]`, or `[]` if empty), chosen so
    the membership fact needs no side condition (§5).
- **What it does.** Day 4's check becomes
  `(0 ..< p).all (column => barcode.everyNth p (from := column) |> fitsOneColour)`,
  and `x ∈ List.stepRange a b p ↔ a ≤ x < b ∧ (x - a) % p = 0` is one
  library lemma, whose bounds half `arithmetic` and `auto` read as they
  read `x ∈ a ..< b` today.

## 2. What other languages do

| Language | Numbers | Elements of a sequence | Step 0 | Source |
|---|---|---|---|---|
| Python | `range(a, b, k)`: `r[i] = start + step*i`, `i >= 0`, `r[i] < stop` | `s[i:j:k]`: indices `i + n*k`, `0 <= n < (j-i)/k` | `range`: `ValueError`; slices: "k cannot be zero" | stdtypes |
| Rust | `(a..b).step_by(k)` | `xs.iter().step_by(k)`, `.skip(r).step_by(k)`; one adaptor for both | panics ("will panic if the given step is `0`") | `Iterator::step_by` |
| Kotlin | `0..<8 step 2` (infix function), `downTo` | none in the ranges page (not checked further) | "a non-zero `step`" is part of a progression; what `step 0` does is not on the page | ranges.html, `step` |
| F# | `start .. skip .. finish` (`1 .. 2 .. 10` is `1 3 5 7 9`); negative skip counts down | through the same range in an array/list expression | not stated on the page | for…in |
| Haskell | `[e1, e2 .. e3]`, increment `e2 - e1` (gives the second element, not the step) | none in the Report | zero increment: "all the list elements are the same" (infinite unless `e1 > e3`) | Report ch. 6 |
| Lean 4 | `List.range' start len (step := 1)`: `[start, start+step, …, start+(len-1)*step]`; counted by length, not by end | — (not checked) | not special: a length-`len` list of `start` | `Init/Data/List/Basic.lean` |
| Scala | `r.start until r.end by step`; a range has a "non-zero step value" | — | zero not documented on the page read | `immutable.Range` |
| Swift | `stride(from:to:by:)`, `stride(from:through:by:)`: "each successive value … adds `stride` until the next value would be equal to or beyond `end`"; a stride away from `end` gives nothing | — | precondition "Stride size must not be zero" | `Stride.swift` |

What the survey says:

- **Steps are almost never base syntax.** Only F# (`a .. s .. b`) and
  Haskell (`[a, b .. c]`) put the step in the range's own syntax, and
  ranges.md §8 already judged both easy to misread (a third operand;
  Haskell's "second element"). Kotlin's `step` and Scala's `by` *look* like
  syntax but are infix methods on a progression or range value.
- **Rust has one tool for both halves**, `step_by`, because a range is an
  iterator like any other. Stitchwort's range is a `List` (ranges.md R3),
  and a list is built in full, so the same trick would build the whole
  range and keep one in `p` of it: fine on a barcode, wasteful on numbers
  (§3).
- **Swift and Lean are the shapes to copy** for numbers: a function with
  named ends and a step (Swift), or a counted primitive for induction
  (Lean's `range'`, which is exactly the shape of Stitchwort's
  `List.rangeFrom`, `List/Toolkit.sw:259`).
- **Step 0 is an error everywhere that checks** (Python, Rust, Swift), and
  silently degenerate in Haskell (repeats forever) and Lean (repeats the
  start). A total language can't panic; §5 picks the degenerate answer that
  keeps the facts clean.

## 3. The user-visible form

### 3.1 The options

| | Numbers | Elements | Cost |
|---|---|---|---|
| **A. Functions only** (recommended) | `List.stepRange r n p`, named: `List.stepRange (from := r) (until := n) (step := p)` | `xs.everyNth p (from := r)` | std only |
| B. Syntax | `r ..< n by p`, `r ..= n by p` → `List.stepRange` | as A | parser, both formatters, precedence, printing back, lint, guide; `by` contextual |
| C. Method on a range | `(r ..< n).stepBy p` | `xs.stepBy p` | one list function; but on a written range it builds all of `r ..< n` |
| D. Both A and B | | | B's cost, later |

- **C is the Rust shape and the tempting one**, but a range is a list, so
  `(0 ..< n).stepBy p` builds n numbers to keep n / p. In day 4 that is the
  difference between O(n) and O(n · p) per length `p`, so O(n²) against
  O(n³) over all lengths **[estimate]**. A compiler special case that turns
  `(a ..< b).stepBy p` into `List.stepRange` would be a different term from
  what is written, which is the kind of hidden rewrite ranges.md avoided
  (R3, R7 kept the proposition the written term). So C stays out; but A's
  `everyNth` *is* C's function on ordinary lists, and a lemma connects them
  (`(a ..< b).everyNth p = List.stepRange a b p`, §4).
- **B** reads well (`0 ..< n by 3`; Kotlin and Scala users would expect it)
  and costs a parser rule, a precedence row (looser than the range, tighter
  than `in`, comparisons and `|>`), printing `List.stepRange a b p` back as
  `a ..< b by p` in goals, a `range`-lint extension, both formatters
  (`crates/fmt` and `tools/fmt`, with the slice proofs if ranges are in a
  slice's grammar; otherwise `tools/fmt` refuses the source, CLAUDE.md
  "The two formatters"), and the guide, syntax.md and a tour page. `by`
  is not reserved today: it is only a hint for Lean habits when used as an
  unknown name (`crates/elab/src/scope.rs:3910`) **[checked]**, so it
  would be contextual, as `at` is in `rewrite`, after a range only. That
  keeps `by` free as a name but gives the Lean-habit hint a near-miss: `a
  ..< b by p` is fine while `theorem … := by simp` still gets the hint.
  [estimate: 3 lanes, about 1.5 h of agent time all told, against A's one.]
- **The evidence for B is thin.** The Reddit counts are about *elements*
  (`s[i::n]` on the barcode), which no range syntax helps with; std and
  `aoc/` have no stepped-range site at all **[checked: grep]**, as ranges.md
  §8 found a month ago.

**Recommendation: A now, B only if sites appear.** It is what R6 said, it
answers the request (the element stride is the part people used), and
adding B later changes no term: `r ..< n by p` would elaborate to the same
`List.stepRange` call, so every hash and proof written meanwhile stays.

### 3.2 The functions

```
--| The numbers from `from` below `until`, `step` apart: `List.stepRange 1 10 3` is
--| `[1, 4, 7]`. Empty when `until ≤ from`; step 0 gives only `from`.
def List.stepRange (from until step: Nat): List Nat :=
  List.stepRangeFrom (stepCount (until - from) step) from step

--| `count` numbers from `start`, `step` apart (Lean's `List.range'`); the
--| shape induction goes through, as `List.rangeFrom` is for `List.range`.
def List.stepRangeFrom (count start step: Nat): List Nat

--| Every `step`-th element, starting at index `from`: Python's `xs[from::step]`.
--| `[0, 1, 2, 3, 4, 5, 6].everyNth 3 (from := 1)` is `[1, 4]`.
def List.everyNth (xs: List a) (step: Nat) (from: Nat := 0): List a
def Array.everyNth (array: Array a) (step: Nat) (from: Nat := 0): List a
def Text.everyNth (text: Text) (step: Nat) (from: Nat := 0): Text
```

where `stepCount len step` is `(len + step - 1) / step` for `step > 0` and
`min 1 len` for step 0.

- **Names.** `stepRange` is the name ranges.md §8 floated; `everyNth`
  says what it keeps, with the step first since it is the one always
  given (`xs.everyNth 2` is the evens), and the offset a named default as
  CLAUDE.md asks of a call with two numbers. A probe of exactly this
  signature (required `step`, then `from: Nat := 0`) checks and runs on
  main: `everyNth [0, 1, 2, 3, 4, 5, 6] 3 (from := 1) == [1, 4]`, and the
  call with the default **[checked: probe, 3 tests passed]**. The names
  are my call; Matt may prefer `stride` (Swift) or `stepBy` (Rust).
- **`everyNth` returns a `List` from an `Array`**, since the usual next
  step is a fold; `.toArray` is a dot away. `Text.everyNth` returns `Text`.
- **Counting down** stays `.reverse` (ranges.md R6). No negative steps:
  `Nat` has none.

## 4. Arrays and text: O(n / step), not O(n)

- **List.** `xs.everyNth p (from := r)` must walk the list anyway: `drop
  r`, then keep the head and drop `p - 1`, repeatedly. Defined by fuel on
  the length (as `chunksOfPositive` is, `List/Toolkit.sw:816`), O(n).
- **Array.** `Array.getLt` is constant time when run
  (docs/syntax.md:459, `Array/Array.sw:69`) **[checked]**. So
  `Array.everyNth` is `[for i in List.stepRange from array.size step =>
  array.getLt i]`, with `getLt`'s `[auto ok: i < array.size]` proved from
  the generator's membership once `auto` reads `i ∈ List.stepRange a b p`
  as `a ≤ i < b` (stage 2). Its run time is O(n / step) plus the list it
  returns. To proofs it is `array.toList.everyNth step (from := …)`, by a
  lemma, as every `Array` function is its list's.
- **Text.** `Text.getLt` goes through `text.toList` (`Text/Slice.sw:30`)
  **[checked]**; whether the native and JS runtimes make that constant
  time I did not check **[unverified]**. Stage 1 defines
  `Text.everyNth` through `text.toList` (O(n), still one pass), and a
  later stage can index directly if a profile says so.
- **Day 4's check** with these, for a length `p`:
  `let stripes := barcode.toArray` once, then `(0 ..< p).all (column =>
  stripes.everyNth p (from := column) |> .map .requirement |> fitsOneColour)`:
  n array reads per length, no division, no state array. Whether that is
  faster than the current `% length` walk is for the AoC session to
  measure **[estimate: similar; the win is reading, not speed]**.

## 5. Step 0, and a step that doesn't divide

- **A step that doesn't divide the length** stops at the last element
  below the end, as in Python, Swift, Kotlin ("the `last` element is not
  always the same as the specified end value") and Lean's count form:
  `List.stepRange 1 10 3 = [1, 4, 7]`, `List.stepRange 0 9 3 = [0, 3, 6]`
  **[checked: probe]**. An offset past the end gives `[]`; reversed
  ends give `[]` (ranges.md R6).
- **Step 0: three totals to choose from.**
  1. **`[from]` (recommended).** "Every 0th element from `r`" is element
     `r` alone. It is the one choice under which the membership fact needs
     no condition, because `x % 0 = x` in Stitchwort (`Nat.mod`;
     `arithmetic` knows `x % 0 = x`, docs/syntax.md:3547) **[checked]**:
     `(x - a) % 0 = 0` exactly when `x = a`. So
     `x ∈ List.stepRange a b p ↔ a ≤ x < b ∧ (x - a) % p = 0` holds for
     every `p`, and nothing in a proof or a lambda has to show `p ≠ 0`.
  2. **`[]`.** Also total; the lemma then needs `p ≠ 0` on the right.
  3. **A proof argument `[auto pos: step ≠ 0]`**, as
     `List.chunksOfPositive` has (`Toolkit.sw:816`). The probe shows a
     literal step discharges it **[checked]**, but day 4's step is a
     lambda's parameter `p` from `1 ..= barcode.length`: there `auto` must
     see `p ∈ 1 ..= n`, which a `.find` lambda does not have in scope
     **[estimate: likely friction]**. Rust, Python and Swift fail at run
     time here; Stitchwort's equivalent is this argument, and it costs
     every caller.

  Option 1 follows std's habit of total degenerate cases (`chunksOf 0`
  is the whole list, `Toolkit.sw:826`; `x / 0 = 0`). Its risk is a
  computed step that is 0 by mistake giving one element instead of an
  error. A `List.everyNthPositive` with the proof argument can come later
  if a site wants the check, as `chunksOfPositive` sits beside
  `chunksOf`. This is D3945.

## 6. Proofs

Facts, in `Std.List` beside `List.memRange` (`List/Membership.sw:459`) and
`List.lengthRange` (`List/Append.sw:131`):

| Lemma | Statement |
|---|---|
| `List.memStepRange` | `x ∈ List.stepRange a b p ↔ (a ≤ x < b ∧ (x - a) % p = 0)` |
| `List.memStepRangeBounds` | `x ∈ List.stepRange a b p → a ≤ x < b` (what `auto`/`arithmetic` read) |
| `List.lengthStepRange` | `p ≠ 0 → (List.stepRange a b p).length = (b - a + p - 1) / p` |
| `List.lengthStepRangeFrom` | `(List.stepRangeFrom c s p).length = c` (proved in the probe by a two-line `match`) |
| `List.stepRangeOne` | `List.stepRange a b 1 = a ..< b` |
| `List.getStepRange` | `i < length → (List.stepRange a b p).get i = Some (a + i * p)` |
| `List.everyNthIndex` | `(xs.everyNth p (from := r)).get i = xs.get (r + i * p)` while in range |
| `List.everyNthRange` | `(a ..< b).everyNth p = List.stepRange a b p` (the C form, §3.1) |
| `List.everyNthMod` | `r < p → xs.everyNth p (from := r) = xs.withIndex.filterMap (match some \| (i, x) if i % p = r => x)` |
| `List.everyNthColumns` | `p ≠ 0 → (0 ..< p).flatMap (r => xs.everyNth p (from := r))` is a permutation of `xs` |
| `Array.everyNthToList` | `array.everyNth p (from := r) = array.toList.everyNth p (from := r)` |

- **What `arithmetic` gets.** The bounds half, `a ≤ x < b`, from a
  hypothesis `x ∈ List.stepRange a b p`, exactly as SW-1359's machinery
  does for `x ∈ a ..< b` (`List.memRangeBounds`, docs/syntax.md "Ranges")
  **[checked that it exists; the extension is an estimate]**. The
  divisibility half `(x - a) % p = 0` is, for an unknown `p`, an atom
  `arithmetic` knows nothing about (docs/syntax.md:3547: "a division by an
  unknown" is an atom) **[checked]**; for a numeral step it computes, so
  `x ∈ List.stepRange 0 n 2 → x % 2 = 0` is in reach. `Nat.dividesMod`
  (`Nat/Divides.sw:70`) turns it into `Nat.divides p (x - a) = True` and
  `Nat.dividesIff` into `∃ t, x - a = t * p`. There is no `∣` operator
  today, so the statement uses `%`, not `p ∣ x - r` as the brief wrote it.
- **The `% p` formulation** is `List.everyNthMod`: column `r` of the
  stripes is the stripes whose index is `r` mod `p`. That is the bridge
  between the stride code and a spec written with `%` (today's day 4
  code is the `%` form); with `List.everyNthColumns`, "every column fits"
  is "every stripe fits its column", which is how a day 4 proof would go.

## 7. Syntax rules (only if D3944 is answered no)

If Matt wants `a ..< b by p`: `by` contextual after a range, outside
brackets' other meanings; precedence just looser than the range operators
and tighter than `in`, comparisons and `|>`, non-associative (`a ..< b by
p by q` is `E-PARSE`); `..=` with `by` is `List.stepRange a (b + 1) p`;
goals print `List.stepRange a b p` back as `a ..< b by p`; the `range` lint
suggests it for a written `List.stepRange`; both formatters print it (a
space either side of `by`); docs/syntax.md's Ranges section and operator
table, the guide's ranges page and a feature-tour entry; a Lean user's
`by` at the start of a proof keeps its hint. Elsewhere `by` stays a name.

## 8. Calls I made

- No special elaboration of `(a ..< b).everyNth p`; a lemma relates it.
- `everyNth` returns a `List` from an `Array`; `Text.everyNth` returns `Text`.
- Step first, offset as a named default.
- Divisibility stated with `%`, not a new `∣` operator.
- Membership facts' bounds go to `auto`/`arithmetic` in the same stage as
  the `Array` version, which needs them.

## 9. Decisions for Matt

- **D3944: stepped ranges as library functions, no syntax (reaffirm
  ranges.md R6).**
  *The problem:* "every p-th element from r" has no spelling; the day 4
  thread wrote it as `s[r::p]` (elements) and occasionally a stepped
  range (numbers). *The change:* `xs.everyNth p (from := r)` on lists,
  arrays and text, and `List.stepRange a b p` for numbers; no `a ..< b by
  p` syntax for now. *What it should do:* day 4's column check reads as
  "each column fits one colour" with no `% length` bookkeeping; std and
  `aoc/` have no stepped-range site today (grep), so syntax would serve
  no existing code; adding it later changes no term. **[rec: yes,
  functions only, because the demand is for the element stride, which
  syntax wouldn't cover, and syntax costs about three lanes across both
  formatters for no current site]**
- **D3945: step 0 gives just the start.**
  *The problem:* every language that checks rejects step 0 at run time;
  Stitchwort can't, and must pick a total answer or demand a proof.
  *The change:* `List.stepRange a b 0 = [a]` (when `a < b`) and
  `xs.everyNth 0 (from := r) = [xs[r]]`. *What it should do:* the
  membership fact `x ∈ stepRange a b p ↔ a ≤ x < b ∧ (x - a) % p = 0`
  holds with no condition (since `x % 0 = x`), and callers such as day 4,
  whose step is a lambda's parameter, need no `p ≠ 0` proof; the cost is
  that a step of 0 computed by mistake gives one element, not an error.
  **[rec: yes, because it matches `x % 0 = x` and `chunksOf 0`, keeps
  every lemma condition-free, and a checked `…Positive` twin can follow
  if wanted]**

(D3944 and D3945 follow the highest D number found in docs/ and board/, D3943; the orchestrator renumbers if taken.)

## 10. Tickets to file

1. **Stage 1, std functions and facts** (Sonnet, 45 min, est.; past lanes
   ran about a third of estimates, so likely 15-25 min): `List.stepRange`,
   `List.stepRangeFrom`, `List.everyNth`, `Text.everyNth`, with full API
   docs, tests (non-dividing step, offset past the end, reversed ends,
   step 0), and the lemmas `memStepRange`, `lengthStepRange(From)`,
   `stepRangeOne`, `getStepRange`, `everyNthIndex`, `everyNthRange`.
   Guide and docs/syntax.md (a line under Ranges, a list-function entry).
   Tests: `check --std --std-dir crates/elab/src/std` on the touched files;
   std's own tests of `List` by name.
2. **Stage 2, `auto`/`arithmetic` read `x ∈ List.stepRange a b p`, and
   `Array.everyNth`** (Sonnet, 45 min est.; Opus if the membership-facts
   code in `auto.rs` is tangled): the bounds half, as `memRangeBounds`;
   then `Array.everyNth` by `getLt` over the stride, with
   `Array.everyNthToList`. Tests: `examples/accept/ranges-omega.sw`-style
   new example, `check --std` on `Array/Array.sw`, the ranges examples by
   name.
3. **Stage 3, the `%` bridge** (Opus, 60 min est.: the permutation proof
   is the hard part): `List.everyNthMod`, `List.everyNthColumns`. Tests:
   `check --std` on the file.
4. **Stage 4, day 4 adopts it** (AoC session's own lane, Sonnet, 20 min):
   `printableIn` by columns; measure against the `%` version.
5. Only if D3944 is no: **syntax `a ..< b by p`** (Opus, about 3 lanes:
   parser and printing back; `crates/fmt` and `tools/fmt` with proofs;
   lint and docs), after stage 1.

Order: 1, then 2 and 3 in parallel (different files), then 4.
No existing ticket is replaced; this closes the open "steps" item of
ranges.md §8.

## 11. Findings

- No `∣` (divides) operator or proposition: divisibility is `Nat.divides
  d n = True` or `∃ t, n = t * d` (`Nat/Divides.sw:22,51`), and the brief's
  own statement `p ∣ x - r` couldn't be written. Worth a small ticket if
  more number-theory statements appear (backlog).
- `List.transpose` cuts to the first row's width (`Toolkit.sw:540`), so
  `xs.chunksOf p |> .transpose`, the obvious "columns" idiom today, is
  correct only because the first chunk is the longest; worth a doc line
  pointing at `everyNth` once it exists.
- `rewrite h then byComputing` warned `L-REWRITE-THEN-COMPUTING` in my probe
  (a good lint; I was writing from an older habit).

## Working friction

- `dev/briefs/design.md` says to write the note in `docs/proposals/` and
  to run no `stitchwort`; this brief said the scratch folder and allowed
  probes. I followed the brief (no time lost; a line in the brief saying
  "this overrides design.md's location and no-run rule" would remove the
  doubt).
- Apple's Swift documentation page renders empty to the web fetcher; the
  Swift source on GitHub had the doc comment. About a minute.

## Sources

Fetched 4 December 2026:

- Python: https://docs.python.org/3/library/stdtypes.html (sequence
  operations note 5; ranges).
- Rust: https://doc.rust-lang.org/std/iter/trait.Iterator.html
  (`step_by`: "The first element of the iterator will always be
  returned"; "will panic if the given step is `0`").
- Kotlin: https://kotlinlang.org/docs/ranges.html (progressions, `step`,
  last element), https://kotlinlang.org/api/core/kotlin-stdlib/kotlin.ranges/step.html.
  What `step 0` throws is not on either page; left out.
- F#: https://learn.microsoft.com/en-us/dotnet/fsharp/language-reference/loops-for-in-expression
  (`start .. skip .. finish`).
- Haskell: Haskell 2010 Report, chapter 6,
  https://www.haskell.org/onlinereport/haskell2010/haskellch6.html.
- Lean 4: https://raw.githubusercontent.com/leanprover/lean4/master/src/Init/Data/List/Basic.lean
  (`List.range'`). Mathlib not checked; left out.
- Scala: https://www.scala-lang.org/api/2.13.x/scala/collection/immutable/Range.html
  (`by`; "non-zero step value"); the zero-step exception not on the page.
- Swift: https://raw.githubusercontent.com/swiftlang/swift/main/stdlib/public/core/Stride.swift
  (doc comment; `_precondition(stride != 0, "Stride size must not be zero")`).
  Apple's documentation page did not render for the fetcher.
