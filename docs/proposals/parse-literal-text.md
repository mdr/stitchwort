# Matching a parser's words without turning them into lists (SW-7393)

**Status:** design note, 20 December 2026, for Matt's decisions D4136 and
D4137 ([§6](#6-decisions-for-matt)). A paper lane: nothing was built or
changed. Probes ran with the main checkout's release binary (at
`831d5e725d`), copied to a scratch folder, on the 2020 day 18 input
repeated 20 times (7,440 lines). Labels: **[measured]** (a probe here),
**[checked]** (I read the code), **[cited]** (a ticket or the performance
log), **[estimated]** (my reasoning, not run).

## 1. The problem

`Parse.text` and `Parse.pick` match a `Text` against the input by turning
it into a list of characters, because the operation they go through,
`Parse.literal`, takes a `Parse.Literal t = { items: List t, same: t → t →
Bool }` and the handler runs `List.stripPrefixBy state.at.rest
literal.items literal.same`, then counts `literal.items.length` to move
the offset on **[checked]** (`std/Parse/Parse.sw`, `Parse.runFrom`).
The input itself is a `List Char` (`Parse.Mark.rest`); only the word is a
`Text`.

SW-7388 made `%TextToList` of a *literal* a constant, and SW-7392 unrolls
a literal of up to seven characters into straight-line comparisons
**[cited]** (performance log, both 20 Dec). A word known only at run
time still costs, on every try:

1. `%TextToList(word)`: a list built, one cell per character, and later
   dropped;
2. `Std.List.stripPrefixBy[0]` (the copy specialised to `Text.sameChar`):
   a call per character compared;
3. `Std.List.lengthOnto(chars, 0)` on success: a call per character.

That is exactly what the handler twin of `pick`'s test becomes in day 18
(`STITCHWORT_DUMP_IR='*'`, **[measured]**):

```
fn Std.Parse.pick.λ68[closure][handled](v0, v1) =
  let v2 = %TextToList(match v0: Pair { MkPair(fst: v2) => v2 })
  ... let v10 = Std.List.stripPrefixBy[0](v7, v2)
      ... Some(v11) => let v12 = Std.List.lengthOnto(v2, 0) ...
```

The words come from data (`Operator.spaced`, `" + "` and `" * "`, paired
with their operators and tried by `NonEmptyList.find`), so neither of the
compile-time rules can see them.

### Measured cost (machine profile, day 18 ×20)

`run --machine --profile`, 1.727 s in the program **[measured]** (samply
isn't on the agent's PATH, so there is no native profile here):

| Row | Calls | Self | Of which from `pick`'s words |
|---|---|---|---|
| `Std.List.stripPrefixBy` | 923,120 | 9.1% | all (79% from the twin, 21% from the generic `pick.λ68`) |
| `Std.List.lengthOnto` | 1,807,680 | 10.7% | 42% (31% twin, 11% generic) ≈ 4.5%; the rest is `nat`'s digit run |
| `TextToList` (native) | 364,762 | not sampled separately; charged to its caller | all but the 14,880 line conversions |
| `Std.Parse.pick.λ68[handled]` | 277,080 | 1.7% | the closure around them |

So about **14% of day 18's machine time is matching run-time words as
lists** (9.1% + 4.5%, plus the list's allocation and drop, which are in
the callers' rows), about 11% of it in the handler twin and 3% in the
generic path **[measured, shares; the split of allocation estimated]**.

On native code (what the benchmark counts) the share is probably larger:
before SW-7388 `stripPrefixBy` was 17% of expressions' native self time,
and SW-7388 removed only 3.5% (the literal `(` and `)`), since the
operators aren't literals **[cited]**. I estimate **10-15% of expressions'
44.2 G instructions** is this work **[estimated]**. Scan's remaining
`stripPrefixBy` (214,081 calls on ×20) and part of its `lengthOnto`
(589,522) are `pick`'s `"do()"`/`"don't()"`, turned into lists inside
`List.find`'s twin **[cited, SW-7392]**: a few per cent of scan
**[estimated]**.

Two larger costs in the same profile are not this ticket's (§7):
`nat`'s digits (`spanOnto` + `reverseOnto` + `lengthOnto` + `map` +
`foldLeft`, about 25%), and day 18 rebuilding its `(word, operator)`
list on every try (`List.map`, 12.3% self, 1.6 M calls).

## 2. Options

Every option keeps the input a `List Char`; only option C changes that.

### A. A compiler fusion and a native, no std change

The end state: the optimiser rewrites

- `Std.List.stripPrefixBy(xs, %TextToList(t), Std.Text.sameChar)` (and
  its copy specialised to `sameChar`) to a new primitive
  `%TextStripPrefixChars(t, xs)`, which walks the text's characters and
  the list's cells together and returns `Some` of the input's own tail
  (shared, never copied) or `None`; and
- `Std.List.lengthOnto(%TextToList(t), 0)` and `List.length(%TextToList
  t)` to `%TextLength(t)`, O(1). This is `Text.length`'s own definition
  read backwards (`Text.length text := text.toList.length`).

After both, the `%TextToList(t)` has no reader and the pure IR drops it,
so a run-time word costs one native call that allocates one `Some` cell.
A literal word of up to seven characters keeps SW-7392's unrolling, which
is better still; the fusion is for run-time words and long literals.

- **Std API and proofs:** none. No definition, statement or proof
  changes; hashes stay as they are. D3688 doesn't arise.
- **Trust:** a new trusted rule, of the same kind as the text natives:
  `stripPrefixBy` and `sameChar` recognised by content hash, as
  `natives.rs` binds natives, so a changed definition turns the rule off
  rather than miscompiling; tested against the definitions (the
  extraction tests' pattern) on empty, longer-than-input, non-ASCII and
  mismatching-in-the-middle words, on machine, native and reference.
- **Reach:** wherever the record is visible to the optimiser: handler
  twins (since SW-7388's rule 2 binds the record's fields to `let`s) and
  direct calls of `Text.stripPrefixChars`/`Text.startsWith`-shaped code
  anywhere, user code included. Not the generic handler: when handler
  removal leaves a parser on the effect runtime, its `literal` arm sees a
  run-time record, and nothing changes there (day 18's generic `pick.λ68`,
  about 3% of its machine time).
- **JS:** compiles kernel terms, not this IR: untouched, and agrees by
  construction.
- **Formatter, AoC:** `tools/fmt` doesn't use `Std.Parse`; no AoC source
  names `Parse.literal` or `Parse.Literal` **[checked]**. Nothing to edit.
- **Gain:** expressions −8 to −12%, scan −1 to −3%; others flat
  **[estimated]** (the twin's share above, less a native loop costing a
  few instructions a character).
- **Risk:** the rule must fire before the specialiser copies
  `stripPrefixBy` for `sameChar` (or recognise the copy by its origin and
  known argument), or it never sees the shape; the dump above shows the
  copy is what's left by the time the twin is built.

### B. `Parse.Literal` carries its own matcher (std change)

The end state: the record gains run-time fields and proof fields tying
them to the list, as `Float` carries `valid`:

```
type Parse.Literal (t: Type) = {
  items: List t, same: t → t → Bool,
  strip: List t → Option (List t), count: Nat,
  strips: ∀ (input: List t) => strip input = List.stripPrefixBy input items same,
  counts: count = items.length
}
```

with constructors `Parse.Literal.of items same` (strip from
`stripPrefixBy`) and `Parse.Literal.ofText word` (strip from a new
`Text.stripFrom word`, a std definition over `word.toList` with a native
bound by hash; count `word.length`). The handler calls `literal.strip`
and adds `literal.count`; `items` is then read only by proofs, and the
pure IR drops it.

- **Std API:** `Parse.Literal`'s shape and every `Parse.literal { … }`
  call (38 in `ReadsChars.sw` and `RunsChars.sw`, plus `Chars.sw`'s
  pieces) change to the constructors. A user-visible type.
- **Proofs:** every statement stays as it is: `readsLiteral`,
  `runsLiteral`, `runsLiteralAbsent`, `runFromLiteral` and the tree lemmas
  of `Reads.sw`/`Runs.sw` speak of `items` and `same`, and their proofs
  rewrite with `literal.strips`/`literal.counts` first (about 15 proof
  sites in `Reads.sw` and `Runs.sw` that match on `stripPrefixBy`).
  `readsText`, `runsText`, `runsPick` and the rest that AoC proofs cite
  keep their statements, so AoC proofs are untouched. Nothing weaker.
  Needs checking first: that proof fields are erased at run time, and
  that `byComputing` proofs over a concrete parse (such as
  `Parse.runFromOneOfExample`) still compute through `strip`.
- **Reach:** everywhere, the generic handler included.
- **Gain:** A's, plus the generic path (day 18 about another 2-3% on the
  machine) **[estimated]**.
- **Cost:** a std API change and a proof sweep over the Parse files,
  for a few per cent over A, which only shows where handler removal
  already failed.

### C. Parse over a text cursor

The end state: `Parse.Mark` holds a `Text` and an offset instead of the
rest of a list, so neither the input nor the words become lists; `span`
returns a slice.

- **Std API:** `Parse t` is generic over the item type and its marks,
  `span` and every lemma speak of `List t`; a text cursor needs either a
  `Parse` for `Char` separate from the one for tokens, or an abstraction
  over sources. Every `Reads`/`Runs` lemma (about 10,000 lines) and every
  AoC parser proof stated as `state.at.rest = word.toList ++ rest` would
  be restated and re-proved.
- **Gain:** the largest: also `Parse.all`'s one conversion of the input,
  and `span` building and reversing lists (`nat`'s digits, the 25% above)
  **[estimated]**. But most of that can be had inside the list API
  (§7's `nat` finding).
- Too large for this problem; worth its own note only if the span costs
  can't be fused away.

### D. A lazy character view in the runtime

The end state: `%TextToList` returns a list value that is a text slice
until a match takes it apart, one cell at a time.

- **Std API and proofs:** none.
- **Runtime:** every match on a `List`, the reuse and borrow analyses
  (which test a cell's uniqueness to update it in place), native code's
  inline matches, the machine and the reference evaluator must know a
  second representation of `Cons`. It touches every program's hot path to
  speed up one shape, and a mismatch between back ends would be silent.
- **Gain:** A's on this shape (comparison still goes cell by cell, just
  without building the cells first), plus `text.toList` everywhere else.
- Not recommended: the risk is spread over all code for a gain A gets
  locally.

### E. Nothing beyond SW-7388 and SW-7392

Literals are already constants and unrolled. Run-time words keep costing
the estimated 10-15% of expressions. A `Parse.pickBy` combinator (§7)
would save day 18 rebuilding its pairs, but not the list built from each
word.

## 3. Recommendation

**Option A.** It removes almost all of the measured cost where parsers
actually run (handler twins), changes no std definition, statement,
proof or hash, and touches neither the formatter nor AoC. It is an
optimisation with results unchanged, which D3447 makes the
orchestrator's call, except that it adds a trusted rewrite, which is why
D4137 asks. Keep B as the follow-up if a measured program shows the
generic path matters (over 2% of a benchmark); don't do C or D for this.

## 4. What A has to get right

- **Equality.** `sameChar a b = Nat.equal (toNat a) (toNat b)`, so the
  native compares Unicode scalar values, as the text natives do; a `Text`
  is a slice of a buffer (`start`, `len` in characters,
  `crates/rt/src/text.rs`), so the walk indexes characters, not bytes.
- **Result sharing.** `Some` holds the input's own tail cell, with its
  count raised; never a copy (the reuse pass may then update the tail
  in place only if it is unique, as now).
- **Recognition.** By content hash of `Std.List.stripPrefixBy` and
  `Std.Text.sameChar` (and `lengthOnto`/`length`), the way `natives.rs`
  binds natives, with the test that fails when a hash changes.
- **Order.** Before the specialiser copies `stripPrefixBy` for a known
  `same`, or on the copy with its origin recorded; and after SW-7392's
  literal unrolling has had its chance, so short literals stay unrolled.
- **Switch.** `STITCHWORT_FUSE_TEXT=0` to turn it off for measuring, as
  `STITCHWORT_UNROLL_CHARS` does, listed in `docs/testing.md`.

## 5. Staged plan

Estimates are agent time; past perf lanes on this ground ran SW-7388 25
min (est. 45) and SW-7392 70 min with a review fix (est. 45).

1. **Stage 1, option A (Opus, the optimiser).** Measure first: a native
   profile or instruction counts of expressions with the twin's share,
   prediction and stop line before building (prediction: expressions
   −8%, stop under −4%). Add `%TextStripPrefixChars`, the two fusion
   rules, the switch, a `lower::` test of the twin's shape (no
   `%TextToList`, no `stripPrefixBy`) and agreement probes on machine,
   native and reference; performance-log entry. **Est. 45 min**, expected
   about 25-45.
2. **Review (Opus).** The rule's soundness argument and the hash
   binding. **Est. 20 min.**
3. **Stage 2, only if measured worth it (Sonnet for the proofs, Opus for
   the record design).** Option B, behind its own D question with the
   generic path's measured share. **Est. 90 min** if it comes to it.

## 6. Decisions for Matt

- **D4136:** keep the parser library's API list-shaped (`Parse.Literal`
  stays `{ items, same }`, no change to any Parse lemma) and get the
  speed for run-time words in the compiler, rather than changing the
  library's types (option B) or its input (option C)? **[rec: yes]**
- **D4137:** may the compiler carry a trusted rewrite that recognises
  `List.stripPrefixBy … Text.sameChar` over a text's characters and
  replaces it with a native, bound by content hash and tested against
  the definitions, as the text natives are? **[rec: yes]**

## 7. Findings outside this ticket

- **`nat`'s digits are a quarter of day 18's machine time.** The twin of
  `Parse.nat` spans the digits into a list (`spanOnto`, then
  `reverseOnto`), counts it (`lengthOnto`), maps `digitValue` over it and
  folds it: `spanOnto` + `reverseOnto` 63% of 9.5% + `lengthOnto` 49% of
  10.7% + `map`/`foldLeft` from `level[handled]` **[measured]**. A
  digit-reading fast path (a native over the list, or a fused
  span-and-fold in std with a lemma) is worth a measure-first ticket.
- **Day 18 rebuilds its words on every try.** `operator operators` maps
  `operators` to `(spaced, operator)` pairs each time it is called
  (`List.map`, 1,607,262 calls, 12.3% self, from `chain.λ87[handled]`
  and `level[handled]`). Std has lemmas for exactly this shape
  (`readsPickBy`, `runsPickBy`, stated over `pick (values.map (value =>
  (word value, value)))`) but no `Parse.pickBy values word` combinator
  that tries each value's word without building the pairs; adding one,
  with those lemmas restated over it, is a small std ticket, and day 18
  would then use it (for the AoC session).
