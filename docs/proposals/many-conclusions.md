# Proposal: theorems with many conclusions

**Status:** draft 1, 28 November 2026. Ticket SW-5044 (Opus, paper), for
D3782 (Matt, 28 Nov: "yes, proceed"). Nothing in the compiler or std
changes here. The rule in §5 goes into the proving guide once the tool work
of §6 (SW-A and SW-B) has landed, as D3782's condition says.

D3782 says: a plain `∧` for up to three facts; separate theorems when the
facts stand alone; a Prop record once a theorem concludes more than three
facts that callers use separately, such as

```stitchwort
type Stream.FoundRepeat (s: Stream a) (n: Nat) (r: Stream.Repeat a): Prop = {
  firstBefore: r.first < r.again,
  withinBound: r.again < n,
  same: s.at r.first = s.at r.again,
  noEarlierRepeat: ∀ (x y: Nat) => x < y → y < r.again → s.at x ≠ s.at y,
  notBeforeFirst: ∀ (k: Nat) => k < r.first → s.at k ≠ s.at r.again,
  valueAtAgain: r.value = s.at r.again
}
```

The condition was that `stitchwort search` and `auto` learn record fields
first, where they don't already handle them. This note checks which tools do and
which don't, measures how many theorems the rule touches, drafts the rule,
and lists the follow-up tickets.

**In short:** `byFacts`, `cases`' goal splitting, pattern `let`s and record
update already treat a record of proofs as they treat `∧`. `search`,
`auto`, `arithmetic` and `walk`'s leaf facts don't. Each needs one new arm
where it already takes `∧` apart. Nothing found argues against the rule.
One finding argues for it: today's six-part `∧` chains are already partly
hidden from `search` (three levels deep at most) and `walk` (four), so a
long chain is the worse form even before records.

## 0. The probe

A probe project, written in the lane's scratch folder and not committed,
defines `Found`, D3782's record over `Stream Nat`, and tries each tool on
it. It was checked with the main checkout's release binary at `770712d95`.

| Probe | Result |
|---|---|
| `{ firstBefore = h.left, withinBound = h.right.left, … }` from `Stream.findRepeatSome` | checks |
| `let (firstBefore, withinBound, same, …) := Stream.findRepeatSome s n r e` then `{ firstBefore, withinBound, same, … }` (punned) | checks |
| `let h := Stream.findRepeatSome s n r e` then `byFacts`, goal `Found s n r` | checks: `byFacts` splits a record goal into its fields |
| `(f: Found s n r)`, goal `r.first < n`, `byFacts` | checks: `byFacts` takes a record hypothesis apart |
| same, `let { firstBefore, withinBound, .. } := f` then `arithmetic` | checks |
| same, `arithmetic [f.firstBefore, f.withinBound]` | checks |
| same, `arithmetic` | **fails**: `E-ARITHMETIC`, "facts: none in scope" |
| same, `arithmetic [f]` | **fails**: "`Found s n r` isn't an arithmetic fact it reads" |
| `(f: r.first < r.again ∧ r.again < n ∧ …)`, `arithmetic` | checks (the `∧` control) |
| `need r.again` with `def need (x: Nat) [auto ok: x < 5]` and `(f: Found s 5 r)` | **fails**: `E-AUTO-STUCK`, "can't decide `r.again ≤ 4`" |
| the same with `(f: r.first < r.again ∧ r.again < 5)` | checks (the `∧` control) |
| `{ f \| withinBound = h }` with `(h: r.again < m)`: `Found s n r` to `Found s m r` | checks: an update may change the record's parameters |
| `{ f \| withinBound = arithmetic }`: `Found s n r` to `Found s (n + 1) r` | **fails** (`arithmetic` doesn't see `f.withinBound`), checks with `arithmetic [f.withinBound]` |
| a six-part tuple where `Found s n r` is expected | `E-TYPE-MISMATCH`, with the note "`Found s n r` is a record: write `{ firstBefore = …, … }`" (D3632) |
| `search '(_: Stream.Repeat Nat).again < _'` | finds the accessor `Found.withinBound : Found s n r → r.again < n` first, and `findRepeatSome (its right.left conjunct)`; never the theorem `found` that concludes `Found` |
| `search '"findRepeatSome", (_: Stream.Repeat _).value = _'` | finds the sixth fact of the `∧` chain only inside `findRepeatSome (its right.right.right conjunct)`, a three-part `∧`, and through the relaxed pass: the chain is split three levels deep at most |

## 1. `stitchwort search`

**Today.** A theorem whose conclusion is an `∧`, as written or through a
definition that unfolds to one, is also searched as each conjunct
(`Item::Part`, `crates/elab/src/search.rs:382-390`). `conjuncts`
(`search.rs:437`) and `split_conjunction` (`search.rs:487-512`) take the
conclusion apart only where it is `Std.And` (`search.rs:500-505`), and only
to `MAX_PART_DEPTH = 3` (`search.rs:401`). A `Part` is a path of
left/right sides (`search.rs:393-424`), printed as "its right.left
conjunct" (`crates/cli/src/search_render.rs:166-168`); the proof text wraps
the theorem in `And.left`/`And.right` (`crates/elab/src/closing.rs:589-606`,
and `crates/driver/src/search_at.rs:441-466` for `--at`).

**A record's field as the conclusion: not found.** A record of proofs is a
data type other than `And`, so `split_conjunction` returns at once. The
theorem `found: … → Found s n r` doesn't match `_ < _` at all.

**Through a field projection: found, but not linked.** A record's
accessors are ordinary definitions, `Found.withinBound : ∀ [s n r] =>
Found s n r → r.again < n`, and search finds them by their conclusion
(first, in the probe). A reader then has to search again for what
concludes `Found _ _ _`. That is two searches where `∧` takes one, and
`--at`, which applies a candidate to close a goal, would need a `Found` in
scope to use the accessor.

**Also today: long `∧` chains are cut.** At depth 3 the six facts of
`Stream.findRepeatSome` give parts `left`, `right.left`, `right.right.left`
and `right.right.right`; facts four to six are only found inside the last.

**The change** (ticket SW-A). In `split_conjunction`, after forcing, a
`Value::Data(d, args)` with `facts::is_record_of_proofs(cx, d)`
(`crates/elab/src/facts.rs:1882`) yields one part per field, each field's
type evaluated under the record's parameters as `facts.rs:443-470` and
`cases.rs:1592-1617` already do (`Refl` for the earlier fields, which no
field mentions). `Part` grows a final step "field `i`" beside its sides, so
`Part::name` prints `withinBound` and a nested one `right.withinBound`; a
record's fields count as one level towards `MAX_PART_DEPTH`. The proof text
becomes `(found s n r e).withinBound` (`closing.rs:589-606`,
`search_at.rs:441-466`), the JSON's `conjunct` carries the field's name
(`crates/driver/src/search.rs:504-508`, `search_at.rs:299-302`), and the
text says "(its withinBound field)" (`search_render.rs:167`;
`search_at.rs:2306`). `stable_key` (`search.rs:575-580`) takes the field
index. `is_record_of_proofs` takes a `Ctx`; search has an `Ev`, so it moves
to (or gets a twin over) `Ev`. Raising `MAX_PART_DEPTH` from 3 to 8, as
`auto` has it, would show the whole of today's chains; it's a separate
question of result count, left to the ticket.

## 2. Automatic fact-gathering

**`auto` does not split records.** `take_apart`
(`crates/elab/src/auto.rs:629-695`) splits `p ∧ q` (`auto.rs:638-664`) and
test facts' readings, nothing else; `hypothesis_parts`
(`auto.rs:589-615`) is all `auto` sees of the hypotheses
(`from_hypothesis_parts`, `auto.rs:565-578`; `from_rules`, `auto.rs:826`).
The probe's `E-AUTO-STUCK` is this.

Every place that takes `∧` apart specially, in `crates/elab`:

| Place | Splits `∧` | Splits a record of proofs |
|---|---|---|
| `auto.rs:629` `take_apart` (`auto`; and through `hypothesis_parts`, `cases`' hypothesis closer, `cases.rs:1544`, `cases.rs:3558`) | yes, 8 deep | **no** |
| `omega.rs:1544` `read`, arm at `omega.rs:1682` (`arithmetic`, facts in scope and listed facts) | yes | **no** (probe: "facts: none in scope") |
| `omega.rs:291`, `omega.rs:1206` (`arithmetic`'s goal) | an `∧` goal, as a pair | no; minor, `byFacts` does it |
| `walk/leaf.rs:367` `conjunct_facts` (a walk leaf's `arithmetic` facts) | yes, under 4 deep | **no** |
| `facts.rs:401-470` (`byFacts`, hypotheses) | yes | **yes** (`facts.rs:443`) |
| `facts.rs:730-770` (`byFacts`, goal) | yes | **yes** (`facts.rs:747`) |
| `cases.rs:1592` `goal_parts` / `by_parts` (closing a goal part by part) | yes | **yes** |
| `patlet.rs:255`, `patlet.rs:394`; `lib.rs:5423`, `lib.rs:6224`, `lib.rs:7489`; `check.rs:7294`; `missing.rs:205` (proof tuples) | tuples build and open `∧`/`∃` | no, by design (D3632): records use `{ … }` patterns and literals, which work |
| `reading.rs:812` (readings of `&&`/`\|\|`) | the reading of `&&` | not applicable: a record is read by its own derived reading (`T.%holdsReads`) |
| `counterexample/inputs.rs:444`, `:460` (which goals to test) | yes | no; minor |
| `derive.rs:1999`, `derive_decide.rs:424`, `derive_ord.rs:557`, `ring.rs:1270`, `omega.rs:4168`, `equations.rs:4732`, `derive_induct.rs:330` | build or read their own `∧` terms | not applicable |

**The change** (ticket SW-B). One shared helper, beside
`is_record_of_proofs` in `facts.rs`: a record-of-proofs value's fields as
`(name, type)` pairs, with the proof `Term::Proj(d, i, proof)` for a record
with eta and the accessor otherwise (the code at `facts.rs:443-470`, which
`cases.rs:1592-1617` repeats without the proofs). Then a record arm in:

- `auto.rs:take_apart`, beside the `∧` arm, with the same depth count. This
  also gives `cases` its hypothesis closer's record fields.
- `omega.rs:read`, beside the `∧` arm at `:1682`, so `arithmetic` reads a
  record in scope and `arithmetic [f]` reads a listed record.
- `walk/leaf.rs:conjunct_facts`, as `Expr::Field` with the field's name,
  as it writes `h.left` today.

`byFacts`, `cases`' goal splitting and `let { … }` need nothing.

## 3. Building and opening the record in a proof

- **Building**: a record literal, `{ firstBefore = …, withinBound = …, … }`,
  in any order; a bare `f` is `f = f`, so a proof that names its facts
  first writes `{ firstBefore, withinBound, same, noEarlierRepeat,
  notBeforeFirst, valueAtAgain }`. `byFacts` builds the whole record from
  the facts in scope. A record update `{ h | withinBound = … }` rebuilds
  one field, also when the parameters change (`Found s n r` to `Found s m
  r`): the step case of `Stream.Cells.findRepeatSome`, today
  `Both h.left (Both arithmetic h.right.right)`, becomes
  `{ h | withinBound = arithmetic }` once `arithmetic` sees `h.withinBound`
  (SW-B), and `{ h | withinBound = arithmetic [h.withinBound] }` before.
- **No positional form**: a tuple where a record is expected is
  `E-TYPE-MISMATCH` with a note that lists the fields (D3632, docs/syntax.md
  "Proof tuples", "Not covered"), and a record type's name isn't a
  constructor (docs/syntax.md:543). So no `⟨a, b, …⟩`.
- **Opening**: `let { withinBound, same, .. } := found s n r e` (projections,
  as for `∧`), or `f.withinBound`.

The cost against `∧`: each part is written with its name, about 15
characters a field, once per construction. Against it, every use reads
`f.withinBound` for `h.right.left`, and a `let` names only the fields it
wants, in any order, where the tuple `let` lists every part up to the last
one used, in order. Statements cost the record type's declaration, a few
lines, once.

## 4. How many theorems the rule touches

Counted by a script over the source (top-level `theorem` and Prop-valued
`def` declarations; the conclusion is what follows the last `→` outside any
`∀`, and a chain stops at a conjunct that starts with `∀` or `∃`, which runs
to the end). Uses are classed by a second script from the lines around each
use of the short name: *position* is `.left`/`.right` on the result, *tuple*
a pattern `let` or a `match` arm `| (…)`, *whole* anything else (passed as an
argument, listed to a tactic, or opened in a way the script doesn't spot).
Short names shared by several theorems (`part2Correct`) count each other's
uses, so the aoc *whole* counts are high.

**Theorems whose conclusion is a plain `∧` chain**

| | 4 or more parts | 3 parts |
|---|---|---|
| std | 5 | 4 |
| aoc | 1 | 15 |
| tools/fmt | 13 | 29 |

Std's, all of them:

| Theorem | File | Parts | Uses |
|---|---|---|---|
| `Stream.findRepeatSome` | `Stream/Stream.sw:899` | 6 | by position: built from `Stream.Cells.findRepeatSome` with `h.left`, `h.right.right`; no other callers in the repo (no AoC 2018 here: aoc has 2020, 2021, 2024 and 2025) |
| `Stream.Cells.findRepeatSome` | `Stream/Stream.sw:839` | 6 | by position: its own recursive call and the one above |
| `Doc.Proofs.heldTouches` | `Doc/Touches.sw:591` | 6 | one tuple `match` (`Doc/Touches.sw:730`) |
| `Doc.Proofs.closeWaiting` | `Doc/Joins.sw:801` | 5 | one tuple `match` (`Doc/Joins.sw:927`) |
| `Stream.Cells.findIndexSome` | `Stream/Stream.sw:602` | 4 | by position (`r.right.right.left`, `r.right.right.right`), one tuple, one whole |
| `Stream.findIndexSome` | `Stream/Stream.sw:640` | 3 | by position, tuple, whole |
| `Parse.nextTakes` | `Parse/Reads.sw:563` | 3 | whole |
| `List.findIndexFromSome` | `List/Membership.sw:653` | 3 | tuple (2) |
| `Doc.Proofs.printedJoins` | `Doc/Joins.sw:1326` | 3 | tuple (3), whole (8) |

aoc's one with four, `leftmostFitSome` (`Year2024/Day09/Proofs/FreeSpace.sw:129`),
has no uses. tools/fmt's thirteen: `wordKinds`, `openerParts`, `flatParts`,
`fitsParts` (5 parts each), `printedPiecesOk`, `notesOk`, `nameKindFlat`,
`lexLaidProved`, `declsOk`, `declPiecesOk`, `commaDeletedDrop`,
`assembleLaid`, `argumentsSteps` (4); their uses are mostly tuple `let`s
(`let (notComma, notCloser, _) := flatParts …`), some whole.

**Prop definitions that unfold to a chain**, which a theorem then
concludes, such as `Stream.SeenOk` (4 parts, opened as
`ok.right.right.left`):

| | 4 or more parts | 3 parts |
|---|---|---|
| std | 9 | 11 |
| aoc | 10 | 31 |
| tools/fmt | 39 | 35 |

Std's with four or more: `Doc.Proofs.AgreesParts` (`Doc/Places.sw:758`, a
`match` whose arms are chains), `Parse.OperatorTree.Formed`
(`Parse/RunsOperators.sw:255`, 6), `Doc.Proofs.Lays` (`Doc/Lays.sw:123`, 6),
`Doc.Proofs.Puts` (`Doc/Places.sw:223`, 5), `Doc.Proofs.CloseJoins`
(`Doc/Joins.sw:72`, 5), `Stream.SeenOk` (`Stream/Stream.sw:789`, 4),
`Parse.DigitsRead` (`Parse/ReadsChars.sw:952`, 4), `Doc.Proofs.SoundParts`
(`Doc/Joins.sw:452`, 4), `Doc.Proofs.ReadsAs` (`Doc/Told.sw:82`, 4). aoc
has one well-known case: `WideSeparate` in 2024 day 15, opened as
`separate.right.right.right.left` (`Year2024/Day15/Proofs/Part2.sw:321`).

**Conclusions `∃ (x: T) => a ∧ b ∧ …`** (not counted above): std 5 with
four or more parts after the witnesses (`Parse.locatedToEndReads`,
`Parse.locatedToEndFromReads`, `Parse.tokensReads`, `Parse.manyRunsOfEach`,
`Parse.eachSteps`), 14 with three; aoc 5 and 12; tools/fmt 9 and 18. They
are opened by a tuple, which names each witness and fact once in the pattern;
D3782 doesn't cover them, and I'd leave them out of the rule (§5).

So in std the rule touches four theorems today (both `findRepeatSome`s,
`heldTouches`, `closeWaiting`; `Stream.Cells.findIndexSome` has four parts
but is internal, its public form has three) and the four-part-or-longer
Prop definitions that callers open by position. In aoc and tools/fmt it
touches 14 theorems and 49 definitions, mostly opened by tuple `let`s.

## 5. The rule, as it should read in the proving guide

To go in docs/proving-guide.md, "Writing statements", after the paragraph
on proof tuples, once SW-A and SW-B have landed:

> **How many facts a statement concludes** (D3782). Up to three facts that
> belong together go in one statement, joined with `∧`: `k < n ∧ p (s.at
> k) ∧ ∀ (j: Nat) => j < k → p (s.at j) = False`. A fact that stands on its
> own, that a caller would want without the others, is a theorem of its
> own. Past three facts that callers take separately, conclude a
> proposition record instead, with a name for each fact:
>
> ```stitchwort
> type Stream.FoundRepeat (s: Stream a) (n: Nat) (r: Stream.Repeat a): Prop = {
>   firstBefore: r.first < r.again,
>   withinBound: r.again < n,
>   …
> }
>
> theorem Stream.findRepeatSome ∀ [auto ord: Ord a] (s: Stream a) (n: Nat) (r: Stream.Repeat a)
>     (found: s.findRepeat n = Some r):
>     Stream.FoundRepeat s n r := …
> ```
>
> Callers write `(Stream.findRepeatSome s n r found).withinBound`, or
> `let { withinBound, same, .. } := …`, never `h.right.right.left`; build
> one with a record literal (`{ firstBefore, withinBound, … }` once the
> facts have those names, or `{ h | withinBound = … }` from another), or
> with `byFacts`. `auto`, `arithmetic`, `byFacts`, `cases` and `search` see
> each field as they see each side of an `∧`. The same holds for a
> definition of a proposition: past three parts that proofs open
> separately, make it a record (`Stream.SeenOk`). Each field is a proof
> whose statement doesn't mention the other fields; name the fields after
> what they say (`withinBound`), not their position. A conclusion `∃ (x:
> T) => …` stays an `∃`, opened by a tuple that names its parts.

The record's doc says what the whole says, as a theorem's does, and each
field gets a line of doc where its name isn't enough (std's API docs,
D2351).

## 6. Follow-up tickets

Estimates are agent time, from similar past lanes (the median lane ran at a
third of its estimate; these are already discounted).

| Ticket | Work | Model | Estimate | After |
|---|---|---|---|---|
| **SW-A** | `search` and `search --at`: a record of proofs in a theorem's conclusion gives one part per field (§1): `Part` gets a field step, `split_conjunction`, the proof text, the JSON's `conjunct`, the text "(its withinBound field)". Tests: a `search_at` library test beside `a_conjunct_of_a_theorem_closes` (`crates/driver/tests/library/search_at.rs:600`), and a `search` one with a record conclusion. Docs: docs/syntax.md "Conjuncts" (line 2029). The `MAX_PART_DEPTH` question goes on the ticket | Sonnet | 40 min | — |
| **SW-B** | `auto`, `arithmetic` and `walk`'s leaf facts take a record of proofs in scope, or listed to `arithmetic`, apart into its fields (§2), through one shared helper in `facts.rs`. Tests: accept examples for each (the probe's `arithRecord`, `autoRecord`, `listedWhole` and `widened`, which fail today), plus `cases` closing a goal from a record's field. Docs: docs/syntax.md's `auto` and `arithmetic` sections ("A conjunction given as a hypothesis", line 2134) | Opus (tactics are core, D2506) | 45 min | — |
| **SW-C** | Convert `Stream.findRepeatSome` to `Stream.FoundRepeat` (D3782's shape), with `Stream.Cells.findRepeatSome` concluding a record over `g` and the bound (`Stream.Cells.FoundRepeat g (i + n) r`, same field names; the public proof rebuilds the public record by `byFacts` or a literal), and `Stream.SeenOk` as a record (`positions`, `firstSeen`, `covers`, `distinct`, or better names). `Stream.Tests` and docs/guide/examples/streams.sw use `findRepeat` only, not the theorem, so nothing else moves; no AoC day calls it. Std's `audit:touched` on `Std.Stream`; hash snapshots for std change | Sonnet | 30 min | SW-A, SW-B |
| **SW-D** | Apply the rule in std: `Doc.Proofs.heldTouches` (6) and `closeWaiting` (5) to records, and the Prop definitions of four or more parts that proofs open by position (§4: `Parse.OperatorTree.Formed`, `Doc.Proofs.Lays`, `Puts`, `CloseJoins`, `Parse.DigitsRead`, `Doc.Proofs.SoundParts`, `ReadsAs`; `AgreesParts` per arm if worth it), each only where its uses read better. Then the proving-guide rule of §5 | Sonnet | 60 min | SW-C |
| **SW-E** (backlog) | aoc and tools/fmt follow the rule when a day or proof file is next touched, not as a sweep. tools/fmt's lemma statements are internal; its top theorems and must-accept files are untouched (D3688), and restating a lemma as a record changes no meaning, but it is churn in a proved tool under work, so only with that work. aoc's `WideSeparate` (2024 day 15) is the clearest case | — | — | SW-D |

## 7. Does anything argue against the rule?

No. The tools that would make a record worse than `∧` are the four in
§2 and §1, each a small arm beside an existing `∧` arm, with the field
logic already written in `facts.rs`. The proving cost is the field names,
which are the point. Two smaller notes:

- A Prop definition that unfolds to `∧` gets every tool for free today,
  since they all force the type first, and a record only after SW-A and
  SW-B. That's the order D3782 set.
- Long `∧` chains are already the weaker form for tools: `search` sees
  three levels and `walk` four, so the last facts of a six-part chain are
  out of their reach today. A record's fields are one level.
