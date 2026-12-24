# Std and Aoc.Common candidates, December 2026 (SW-6712)

Survey, 12 Dec 2026 (Fable, read and grep only: nothing built, checked or
run). Read at `775eb63b6` (`main`). It follows the 7 Nov survey,
[SW-2159-aoc-lemmas-to-std.md](SW-2159-aoc-lemmas-to-std.md), and doesn't
repeat its tables: where a lemma is already listed there or on an open
ticket, this note gives the ticket and its status only.

## Summary

- `aoc/src` and `games/rogue/src` hold 4,042 theorems and 3,645 defs in 823
  files (3,018 theorems on 7 Nov). A mechanical filter passed 285 theorems
  whose statements name nothing of their own day; I read all of them, plus
  137 from 2018, 2026, `Aoc.Common` and rogue that name exactly one local
  thing.
- **The largest stock of std candidates is already filed and still
  waiting.** Five of the 7 Nov survey's seven lanes have not run: SW-2170
  (List: last, reverse, counts, sums, `allSome`, ranges), SW-2172 (Nat
  digits and bits), SW-2173 (Parse and Text, with `runsAsValue` still
  copied in 8 days), SW-2174 (Option, Pair, Map, Set) and SW-2175 (folds
  and `Nat.iterate`). I checked 48 of their proposed names against std
  today, by name and the likelier ones by shape: none has landed (table 0). About 75 lemmas sit behind these five
  tickets, against 28 new ones here. Running them is worth more than
  anything new in this note.
- **New std candidates, not on any ticket: 28**, in four batches (table 1):
  Array (5), Nat and Mod (9), List, Option, Bag and Vec (10), Parse (4).
- **Local copies of what std now has: 13** (table 2). Delete and point at
  std; no std edit needed.
- **Aoc.Common candidates: 11** (table 3), in three batches.
- Two module-sized candidates are noted at the end, not sized as lanes.

SW-6706's four lemmas (`Map.keySetSize`, `Map.minGet` and the rest) are
not in this checkout: `Year2026/Day09/Proofs/Loop.sw` isn't on `main` at
`775eb63b6`, so I couldn't read them. They are already filed.

## Method and limits

- A script listed every `theorem` and `def` under `aoc/src/Aoc` and
  `games/rogue/src`, took each statement up to `:=`, and dropped those
  that name a declaration of the same day folder (or `Aoc.Common`, or
  rogue). Two variants of the filter were unioned. The scripts are in the
  lane's scratch folder, not committed.
- Each candidate was checked against std by grepping an index of std's
  7,870 `theorem` and `def` headers for the name and the shape, then
  reading the std statement where one looked close.
- Each name was looked up in `board/tickets.json`. Anything on an open
  ticket is left out of tables 1 to 3 and counted in table 0.
- "Uses" is a `grep -w` count of the name outside its own declaration,
  over `aoc/src` and `games/rogue/src`. It is today's use by the one day
  that proved it, so it is a floor on reuse, not a forecast.
- "Size" is the local proof's line count. A move also needs API docs and
  the day's call sites changed.
- Not done: nothing was checked or built, so "std already has it" means
  the statements read the same, not that a swap was tried. Theorems that
  name two or more local things were not read outside the repeated-name
  list, so near-generic lemmas hidden behind a day's types are
  under-counted. 2024 and 2021 got no fresh reading beyond the filter,
  since the 7 Nov survey read them.

## Table 0: already filed, still open

| Ticket | Lane of SW-2159 | Checked today | Still local (examples, current lines) |
| --- | --- | --- | --- |
| SW-2170 | L2: List takeWhile, last and reverse, counts, sums, `allSome`, ranges | 22 names, 0 in std (the takeWhile pair landed in SW-4218) | `lastCons` 2024/Day16/Proofs/Paths.sw:46; `lastReverse`, `headReverse`, `reverseNil`, `lastDrop`, `consHeadDrop` 2020/Day20/Proofs/Orientations.sw:17-138; `containsCons`, `containsTakeMono` 2024/Day18/Proofs/Lemmas.sw:6,11; `countReplicate`, `countSum` 2021/Day06/Proofs/Proofs.sw:18,25; `allSomeMap` 2024/Day24/Proofs/Complete.sw:156; `allSomeOfEach`, `allSomeKeeps` 2020/Day07; `allTake` 2025/Day08/Proofs/Part1.sw:60; `countOne`, `countWithout`, `onlyOne` 2025/Day08/Proofs/Part2.sw:29-50 |
| SW-2172 | N2: Nat digits and bits | 6 names, 0 in std | `recombine`, `splitLeft`, `splitRight`, `digitsOfLeading` 2024/Day11/Proofs/Split.sw:14-109; `testBitZero`, `lowSumBit` 2024/Day24/Proofs/Sums.sw:20,23; `testBitSmall`, `testBitAbove` 2024/Day24/Proofs/Lemmas.sw:10,14 |
| SW-2173 | P: Parse and Text | 5 names, 0 in std | `runsAsValue` in 2020 days 4, 6, 7, 8, 13, 16, 19, 20 (8 copies, 5 lines each); `spaceNotDigit` 2020 days 16, 19 (also SW-3088); `stripDifferent` 2020 days 17, 20 (also SW-6071); `joinReadsSnoc`, `stepValuesSnoc` 2020/Day18/Proofs/Complete.sw:299,306 |
| SW-2174 | O: Option, Pair, Map, Set | 12 names, 0 in std | `somePairInjective` Common/Proofs/BitReader.sw:10 (11 uses); `pairExt` Common/Proofs/GridCells.sw:132; `mergeGetOr`, `mergeSides` 2024/Day22; `flatMapIntoSome` 2024/Day21/Proofs/Lemmas.sw:51; `notNone` 2021/Day08/Proofs/Proofs.sw:210; `someMember` 2020/Day20/Proofs/Monsters.sw:196; `sameKeyRefl` 2024/Day23/Proofs/Lemmas.sw:7; `lookupLastFound` 2024/Day24/Proofs/Complete.sw:109 |
| SW-2175 | F: folds and `Nat.iterate` | 3 names, 0 in std (`List.foldMaxGeStart` has landed) | `foldLeftRelate` 2020/Day12/Proofs/Parts.sw:13; `iterateCycles`, `iterateMod` Common/Proofs/Plane.sw:21,31; `iterateWrap` 2024/Day14/Proofs/Lemmas.sw:9 |
| SW-5672, SW-5371 | List.Pairwise from 2026 days 1 and 3 | 9 names, 0 in std | 2026/Day03/Proofs/Lists.sw (all 7), 2026/Day01/Proofs/Ranking.sw:19,30 |
| SW-1588 | transpose first and last row and column | not in std | 2020/Day20/Proofs/Orientations.sw:54-131 (`firstColumn`, `lastColumn`, `columnsFirst`, `columnsLast`, `columnsLastRow`) |
| SW-3430 | `countSplit`, median lemmas and others | not in std | `countSplit`, `countBelowSorted`, `countAboveSorted` 2021/Day10/Proofs/Middle.sw:11-58 |
| SW-5185 | `Map.groupByMulti` and its 4 lemmas | not in std | 2018/Day02/Proofs/Lemmas.sw:9-41 |

The line numbers in SW-2159's own tables are a month stale; the ones above
are today's. Lanes SW-2169 (L1) and SW-2171 (N1) have landed: 16 of the 17 of
their names I checked are in std (`List.distinctSnocIntro` is not, under that name).

## Table 1: new std candidates

Ranked by batch, most reuse first; within a batch, by uses. Std names
follow the neighbours in the target file (operation first, `Of` for a
premise, `Intro`/`Elim` for the two directions).

### Batch A: Array (`Array/Array.sw`), 5 lemmas, about 30 min

**Done (SW-6716, 24 Dec 2026):** all five are in `Array/Array.sw` under the
names below, `Array.getOrMap` in the general form. The day's copies are
still in `aoc/`.

Std has `Array.getPush` and `Array.getPushLast` on `get`, and `getOrSet`,
`getOrModify`, `getOrTabulate` on `getOr`, but nothing on `getOr` of
`push` or `map`, and no extensionality by `getOr`. 2026 day 4 proved them.

| Local name, file:line | Statement | Std name | Uses | Close std lemma | Size |
| --- | --- | --- | --- | --- | --- |
| `foldKeepsSize` 2026/Day04/Periodicity/Proofs/Transform.sw:443 | `(∀ array item, (step array item).size = array.size) → (items.foldLeft start step).size = start.size` | `Array.sizeFoldLeftKeeps` | 4 | `List.foldLeftKeeps` (List/Toolkit.sw:1400), general invariant form | 6 |
| `getOrPushBefore` Butterflies.sw:91 | `index < array.size → (array.push value).getOr index fallback = array.getOr index fallback` | `Array.getOrPush` | 1 | `Array.getPush` (Array.sw:327), on `get` | 6 |
| `getOrPushLast` Butterflies.sw:98 | `(array.push value).getOr array.size fallback = value` | `Array.getOrPushLast` | 1 | `Array.getPushLast` (Array.sw:331), on `get` | 2 |
| `arrayExtGetOr` Spectrum.sw:10 | same size and same `getOr index fallback` below it → `first = second` | `Array.extGetOr` | 1 | `Array.ext` (Array.sw:235), on `get`; `List.extGetOr` (List/Index.sw:105) | 5 |
| `scaledGetOr` Transform.sw:160 | `i < array.size → (array.map (v => v * c)).getOr i Mod.zero = array.getOr i Mod.zero * c` | `Array.getOrMap`, generalised to any `f`: `(array.map f).getOr i (f d) = f (array.getOr i d)` | 1 | `Vec.getOrMap` (Vec.sw:503) has exactly this shape; `Array.getMap` (Array.sw:377) on `get` | 6 |

### Batch B: Nat and Mod (`Nat/Bits.sw`, `Nat/Arith.sw`, `Mod/Ring.sw`, `Mod/Mod.sw`), 9 lemmas, about 45 min

**Done (SW-6716, 24 Dec 2026):** eight are in std. Changes from the table:
`Mod.mulLeftComm` isn't added, since `CommutativeRing.mulLeftComm` proves it
for `Mod n` as it stands; `powZeroSucc` is `Mod.zeroPowSucc`, beside
`Mod.onePow`; the `* k` form of `Mod.powModOrder` is `Mod.powModOrderMul`;
`Nat.modZeroOfModAddSame` needs no `0 < period`. The day's copies are still
in `aoc/`.

All from 2026 day 4's transform proofs. This batch touches `Nat/Bits.sw`,
as SW-2172 does, so the two run one after the other or as one lane.

| Local name, file:line | Statement | Std name | Uses | Close std lemma | Size |
| --- | --- | --- | --- | --- | --- |
| `divModOf` 2026/Day04/Periodicity/Proofs/Butterflies.sw:595 | `remainder < divisor → (remainder + quotient * divisor) / divisor = quotient ∧ (remainder + quotient * divisor) % divisor = remainder` | `Nat.divModAddMulSmall` | 8 | `Nat.divAddMul`, `Nat.modAddMul` (Nat/Arith.sw:381,365) give each half with `Nat.divSmall`/`modSmall`; `Nat.mulAddDivSmall` (Arith.sw:829) is the quotient half with the sum the other way round | 8 |
| `reverseEven` Butterflies.sw:605 | `Nat.reverseBits (width + 1) (2 * block) = Nat.reverseBits width block` | `Nat.reverseBitsDouble` | 2 | `Nat.reverseBitsSucc` (Nat/Bits.sw:181) | 4 |
| `reverseOdd` Butterflies.sw:610 | `Nat.reverseBits (width + 1) (2 * block + 1) = Nat.pow 2 width + Nat.reverseBits width block` | `Nat.reverseBitsDoubleSucc` | 2 | `Nat.reverseBitsSucc` | 5 |
| `powPeriodic` Transform.sw:330 | `Mod.pow root size = Mod.one → Mod.pow root (index % size * k) = Mod.pow root (index * k)` | `Mod.powModOrder`, stated without `k` first (`Mod.pow root (e % size) = Mod.pow root e`), the `* k` form as a corollary | 2 | `Mod.powAdd` (Mod/Ring.sw:99) | 14 |
| `log2Pow` Butterflies.sw:371 | `Nat.log2 (Nat.pow 2 k) = k` | `Nat.log2PowTwo` | 1 | `Nat.leLog2OfPowLe` (Nat/Bits.sw:360) is one direction | 5 |
| `sameColumnShift` Columns.sw:21 | `0 < period → (start + shift) % period = start % period → shift % period = 0` | `Nat.modZeroOfModAddSame` | 1 | `Nat.modAddOfModZero` (Nat/Divides.sw:90) is the converse | 20 |
| `mulSwapLeft` Butterflies.sw:527 | `x * (p * q) = p * (x * q)` in `Mod n` | `Mod.mulLeftComm` | 1 | `Nat.addLeftComm` (List/Count.sw:13) is the same shape for `+`; `Mod.mulComm`, `Mod.mulAssoc` | 4 |
| `zeroPowSucc` Transform.sw:74 | `Mod.pow Mod.zero (e + 1) = Mod.zero` | `Mod.powZeroSucc` | 1 | `Mod.powSucc`, `Mod.mulZero` | 2 |
| `valueBelow` Correct.sw:86 | `count < n → (Mod.ofNat count: Mod n).value = count` | `Mod.valueOfNatSmall` | 1 | `Mod.valueOfNat` (Mod/Mod.sw:47) with `Nat.modSmall` | 2 |

### Batch C: List, Option, Bag, Vec (`List/Membership.sw`, `List/Positions.sw`, `Option/Lemmas.sw`, `Bag/Bag.sw`, `Vec/Vec.sw`), 10 lemmas, about 45 min

**Done (SW-6716, 24 Dec 2026):** nine are in std. Changes from the table:
`memSnocElim` is the `↔`, `List.memSnoc`; `List.memTailOfNe` needs no
`DecEq`; `Vec.mapFailOk` is stated without `h` and `xs`
(`Fail.toResult (() => v.map f) = Ok (v.map k)`); `List.getOrBetweenSorted`
isn't added, being `List.sortedGetOrLe` twice. The days' copies are still in
`aoc/`.

This batch could ride with SW-2170 (same List files) and SW-2174.

| Local name, file:line | Statement | Std name | Uses | Close std lemma | Size |
| --- | --- | --- | --- | --- | --- |
| `memRestOfNe` Common/Proofs/Placement.sw:12 | `key ∈ [first, ..rest] → key ≠ first → key ∈ rest` | `List.memTailOfNe` | 6 | none found (`List.memCons*`, `memTail*`: no match) | 7 |
| `memSnoc` 2025/Day08/Proofs/Labels.sw:66 | from `(a, b) ∈ xs.append [e]`: either it is in `xs` or it is `e` (stated on `(Nat, Nat)`, as a two-continuation elimination) | `List.memSnocElim`, generalised to any `a`: `x ∈ xs ++ [e] → x ∈ xs ∨ x = e` | 4 | `List.memAppend` (List/Membership.sw:10) | 8 |
| `setInside` 2025/Day07/Proofs/Part1.sw:166 | `(v: Vec Bool w)`: `v.getOr i False = True → i < w` | `Vec.ltOfGetOrNe`, generalised: `v.getOr i d ≠ d → i < n` | 4 | `Vec.getOrPast` (Vec.sw:490) is the contrapositive | 3 |
| `axisEnds` 2025/Day09/Proofs/Compress.sw:175 | for sorted `xs: List Nat` and `u v ∈ xs`: `xs.getOr (Nat.min (xs.indexOf u) (xs.indexOf v)) 0 = Nat.min u v`, the same for `max`, and the larger index is below `xs.length` | `List.indexOfMonoSorted` (`u ≤ v → xs.indexOf u ≤ xs.indexOf v` for sorted `xs`), from which the day's three follow with `List.getOrIndexOf` | 2 | `List.getOrIndexOf`, `List.indexOfLt` (List/Positions.sw:10,23) | 22 |
| `axisInside` Compress.sw:197 | for sorted `xs`, an index between those of `u` and `v` holds a value between `min u v` and `max u v` | `List.getOrBetweenSorted` | 2 | `List.sortedLeLast` (SortLemmas.sw:1059) | 15 |
| `optionCases` Common/Proofs/Store.sw:260 | `o = None ∨ ∃ m, o = Some m` | `Option.noneOrSome` | 2 | `Option.isSomeReads` (Option.sw:48) | 3 |
| `countOfDistinct` Common/Proofs/Propagators.sw:346 | `List.Distinct xs → xs.toBag.count y = Bool.toNat (xs.contains y)` | `Bag.countFromListDistinct` | 2 | `Bag.countFromList` (Bag.sw:336) then `List.countEqDistinct` (List/Filter.sw:13): the local proof is those two | 4 |
| `vecMapFail` 2026/Day06/Proofs/Rows.sw:68 | if `v.toList = xs.map h` and `f (h x)` succeeds with `k x` for each `x ∈ xs`, then `v.map f` (with `Fail`) succeeds with a vector whose list is `xs.map k` | `Vec.mapFailOk` (read the statement first: `h` and `xs` can go, leaving "each element succeeds → the map succeeds, elementwise") | 2 | none found for `Vec.map` under `Fail` | 20 |
| `oneLong` 2026/Day06/Proofs/Part1.sw:254 | `xs.length = 1 → x ∈ xs → y ∈ xs → x = y` | `List.eqOfLengthOne` | 1 | `List.lengthZero` (List/Append.sw:288) is the length-0 neighbour | 2 |
| `memLast` 2025/Day08/Proofs/Labels.sw:62 | `e ∈ xs.append [e]` (stated on `(Nat, Nat)`) | `List.memSnocLast`, any `a` | 1 | `List.memAppendRight` (core/Finite.sw:16) applied to `[e]`; `List.lastSnoc` | 2 |

### Batch D: Parse (`Parse/RunsChars.sw`, `Parse/ReadsChars.sw`), 4 items, about 30 min; belongs with SW-2173

| Local name, file:line | Statement | Std name | Uses | Close std lemma | Size |
| --- | --- | --- | --- | --- | --- |
| `NumberWritten` 2020 Day09/Spec/Spec.sw:9, Day15:13, Day16:14, Day18:22, Day19 (5 identical defs) | `read ≠ [] ∧ read.all Parse.isDigit = True ∧ number = Parse.digitsValue read` | `Parse.NatWritten` (a def) | 35 | `Parse.digitsValue` (Parse/ReadsChars.sw:47) | 2 |
| `runsNumber` 2020 Day15/Proofs/Complete.sw:11, Day16:32, Day19/Proofs/ParseComplete.sw:31 (3 identical) | `NumberWritten read number → Parse.CannotStart Parse.isDigit after → Parse.Runs Parse.nat read after number` | `Parse.runsNatWritten` | 7 (with the next row) | `Parse.runsNatBefore`: the local proof is one `rewrite` then that lemma | 5 |
| `runsNumber` 2020 Day09/Proofs/ParseComplete.sw:11 | the same at the end of input (`after = []`) | `Parse.runsNatWrittenEnd`, or the row above at `[]` | (above) | `Parse.runsNat` (Parse/RunsChars.sw:32) | 3 |
| `LineBreakWritten` 2020 Day16/Spec/Spec.sw:39, Day19:41, Day21:36 (3 identical defs) | `(read: List Char) (u: ()) => Parse.LineBreak read` | no new name: std could give `Parse.SepBy` a separator form that takes `Parse.LineBreak` directly, or the days share one def in `Aoc.Common` | 5 | `Parse.LineBreak` | 1 |

## Table 2: local copies of what std has now (delete, no std edit)

One DeepSeek lane, about 30 min, in the style of SW-2167. Each swap
should be tried, not assumed: I compared statements only.

| Local name, file:line | Statement | Std lemma | Uses | Note |
| --- | --- | --- | --- | --- |
| `boolToNatLeOne` Common/Proofs/Propagators.sw:343 | `Bool.toNat b ≤ 1` | `Bool.toNatLeOne` (Bool/Bool.sw:110) | 1 | identical |
| `lastMemCons` 2020/Day20/Proofs/Orientations.sw:106 | `∃ last, List.last [first, ..rest] = Some last` | `List.lastSome` (List/Filter.sw:935) | 2 | identical |
| `sumByThree` Common/Proofs/Grid.sw:315 | `xs.sumBy (x => 3) = 3 * xs.length` | `List.sumByConstant` (List/Map.sw:23) | 2 | std says `length * c`; one `Nat.mulComm` |
| `stackSorted` 2025/Day05/Proofs/Part2.sw:103 | `List.Sorted … ranges.sort` | `List.sortSorted` (SortLemmas.sw:930) | 2 | the local proof is the std lemma applied |
| `getMapRange`, `getMapRangePast` 2021/Day13/Proofs/Picture.sw:11,19 | `List.get ((List.range 0 n).map f) i` is `Some (f i)` below `n`, `None` from `n` | `List.getMapRangeFrom` (List/Zip.sw:81) | 8 (7 Nov count) | std's is the `if` form at any start; SW-2170 lists these two as lemmas to add, which is no longer needed |
| `foldMinLe`, `foldMinLeMember` 2021/Day07/Proofs/Proofs.sw:101,111 | `xs.foldLeft start Nat.min ≤ start`, and `≤ x` for `x ∈ xs` | `List.foldMinLeStart`, `List.foldMinLeMember` (List/Membership.sw:830,841) | 7 (7 Nov count) | std's are on `Ord.min` and `<=`; SW-2167 left these, so the `Nat.min` to `Ord.min` bridge may still be missing. If it is, that bridge is the std lemma to add |
| `inchAtInside` 2018/Day03/Proofs/Fabric.sw:164 | `i < width * height → i / width < height ∧ i % width < width` | `Nat.divLtOfLtMul` (Nat/Arith.sw:834) and `Nat.modLt` (Arith.sw:262) | 1 | the local proof is the pair of them |
| `getOrBump` 2018/Day03/Proofs/Fabric.sw:20 | `(counts.modify j (+ 1)).getOr i 0 = counts.getOr i 0 + Bool.toNat (j == i)` inside the array | `Array.getOrModify` (Array.sw:346), added for this day by SW-5242 | 1 | the 18-line local proof predates the std lemma and doesn't use it |
| `containsFromList` 2020/Day06/Proofs/Parse.sw:27 | `(Set.fromList letters).contains q = letters.contains q` | `Set.containsFromListIff` (Set/Spec.sw:383); `Set.containsFromList` (Spec.sw:378) is the `List.any sameKey` form | 6 | 7 other files mention the name; a `Bool` form with `List.contains` on the right would be a fair std addition (`Set.containsFromListContains`) |
| `memDirections` 2024/Day12/Proofs/Steps.sw:69 | `side ∈ directions` | `Aoc.Common.Proofs.memDirections` (Common/Proofs/Grid.sw:26) | 2 | word-for-word copy of Common's |
| `someNotNone` rogue Proofs/Occupancy.sw:15 | `Some monster = None → Void` | `Option.someNotNone` (core/ListOptionPair.sw:75) | few | the local proof calls `Option.noneNotSome` |
| `pairEq` Common/Proofs/Problem.sw:191 | `a = c → b = e → (a, b) = (c, e)` | `rewrite first, second` (its own proof) | 5 | one-word proof; inline it |
| `lastIs` 2020/Day04/Proofs/Rules.sw:43 | a `Text.drop`/`Text.length` equation on `Text.fromList` | `Text.fromListEq` (its whole proof) | 8 | keep if the statement is needed to steer `rewrite`; otherwise inline |

`memSort` (2020/Day05/Proofs/Proofs.sw:100, `id ∈ ids.sort ↔ id ∈ ids`)
is not in this table: std has `NonEmptyList.memSort` but still no
`List.memSort`. The 7 Nov survey offered it to L2 as an option; SW-2170
should add it.

## Table 3: Aoc.Common candidates

Logic written in two or more days. Ranked by uses.

### Batch E: shared grid-of-symbols parse proofs (`Aoc/Common/Proofs/GridParse.sw`), about 60 min, Sonnet

| Local name, files | What repeats | Proposed Common name | Days | Uses | Size |
| --- | --- | --- | --- | --- | --- |
| `gridWritten` 2020/Day11/Proofs/Parse.sw:25, 2020/Day17/Proofs/Parse.sw:24, 2026/Day03/Proofs/Parse.sw:72 | from `Fail.toResult (() => parseGrid input cell) = Ok grid`, each input line is the grid row written with `symbol`; the three proofs open with the same two steps (`Fail.toResultThen` on `Parse.eachLine … checkGrid`, then `Result.flatMapEqOk`) | `parseGridWritten`: generic in `cell` and `symbol`, taking the per-cell fact; next to `parseGridRectangle` and `parseGridComplete`, which are already generic | 3 | 4 | about 20 each |
| `runsRow` 2020/Day03/Proofs/Complete.sw:45, 2020/Day11/Proofs/Complete.sw:54, 2026/Day09/Proofs/Parse.sw:67 (and the `CannotStart` variants in 2020 days 17, 20) | `line = row.map symbol → row ≠ [] → Parse.Runs (() => Parse.many1 cell \|> .toList) line [] row`, each proved by `Parse.runsMap` over `Parse.runsMany1Symbols` | `runsSymbolRow`, taking `cell`, `symbol` and the cell's `runs`/`declines` facts | 5 | 5 | about 15 each |
| `RowWritten` 2020/Day11/Spec/Spec.sw:109, 2020/Day17/Spec/Spec.sw:20 | `line = row.map symbol` | `RowWritten symbol` in Common's grid spec | 2 (day 20's is a different def) | 22 | 1 |

SW-1656 (a std lemma for symbol-per-part repetitions) overlaps `runsRow`:
if it lands first, `runsSymbolRow` is a use of it.

### Batch F: small shared defs (`Aoc/Common/Bits.sw`, `Grid.sw`, `GridGraph.sw`), about 45 min, Sonnet or DeepSeek

| Local name, files | What repeats | Proposed home | Days | Uses | Size |
| --- | --- | --- | --- | --- | --- |
| `bitSet`, `BitwiseXor` 2024/Day17/Spec/Spec.sw:24,28 and 2024/Day22/Spec/Spec.sw:10,14 | identical: `n / Nat.pow 2 i % 2 == 1`, and "each bit of `result` is the xor of the bits of `x` and `y`" | std, not Common: `bitSet` is `Nat.testBit` by `Nat.testBitDiv` (Nat/Bits.sw:377), and the spec is discharged by `Nat.testBitXor` (Bits.sw:420). Put `Nat.BitwiseXor` (the spec) in `Nat/Bits.sw` with `Nat.bitwiseXorXor: Nat.BitwiseXor x y (Nat.xor x y)`, or keep one copy in `Aoc.Common.Bits` | 2 | 22 | 2 defs, plus each day's bridge lemma |
| `threeLargestProduct` 2021/Day09/Spec/Spec.sw:54, 2025/Day08/Spec/Spec.sw:69 | the product of the three largest of a list; one sorts with `[ord := Ord.reverse]`, the other with `sortBy (a b => b.compare a)` | `Aoc.Common` (one def, and the lemma each day proves about it) | 2 | 7 | 1 |
| `unitSteps` 2021/Day09/Proofs/Part2.sw:91, 2024/Day18/Proofs/Steps.sw:34 | an edge of a grid graph has weight 1, each from `stepEdgeElim` | `Aoc/Common/Proofs/GridGraph.sw`, beside `unitPathCost` and `unitEnterCost`, stated for any `enter` whose costs are 1 | 2 | 4 | 5 to 10 |
| `topLeft` 2021/Day15/Spec/Spec.sw:21, 2024/Day18/Day18.sw:77 | `{ row = 0, column = 0 }` | `Position.origin` in `Aoc/Common/Grid.sw` | 2 | many (the name is common) | 1 |
| `gridWidth` 2025/Day06/Spec/Spec.sw:39, 2025/Day07/Day07.sw:80 | the longest line's length; one by `List.maxLength`, one by a fold of `Nat.max` | use `List.maxLength` (std, List/Grid.sw:81) in both; day 7's `widen` fold goes, or gets a lemma equating it | 2 | 34 | 1 |
| `acceptedOr` 2025/Day06/Proofs/Check.sw:13, 2025/Day07/Proofs/Check.sw:13 | a `Result` or a fallback | day 6's is `Result.getOrElse` (std, core/Result.sw:11); day 7's is `result.toOption` with `Option.orElse`. Use std in both | 2 | 4 | 3 |

### Batch G: uniqueness of an answer (`Aoc/Common/Proofs/`), about 30 min

| Local name, files | What repeats | Proposed home | Days | Uses | Size |
| --- | --- | --- | --- | --- | --- |
| `onlyAnswer` 2020/Day01/Proofs/Proofs.sw:173, 2020/Day05/Proofs/Proofs.sw:183 | a sound and complete `Option` result, over a list of answers with exactly one member, is `Some` that member. The two statements differ in how "exactly one" is said (`∀ other ∈ answers, other = answer` against `answers = [seat]`) | std, since nothing in it is AoC's: `Option.eqSomeOfUnique` in `Option/Lemmas.sw`, in the `∀ other` form; day 5's follows by a `rewrite` | 2 | 3 | about 10 |
| `writtenUnique` in 21 days of 2020 and 2021 | `Written chars a → Written chars b → a = b`, each proved as `Result.okInjective (Eq.trans (parseComplete … a).flipped (parseComplete … b))` | one generic lemma in Common (or std `Parse`): "a parser complete for `Written` reads back one value". Read three or four of the 21 before sizing: the `parseComplete` statements differ in shape (chars, `Text`, trimmed input) | 21 | 21 defs | 4 to 6 each |

## Module-sized candidates (noted, not sized)

- **2026 day 4's `Periodicity/Transform.sw`** (53 lines) is a
  number-theoretic transform over `Mod n` with nothing of the puzzle in it
  (`transform`, `inverseTransform`, `atRoots`, `correlate`), and its
  proofs (`Proofs/Transform.sw`, `Butterflies.sw`, `Indices.sw`: about
  1,300 lines) are about `Mod`, `Array` and `Nat` only. Std already took
  its prerequisites (`Mod.pow`, `Mod.inv`, `Nat.reverseBits`,
  `Mod.sumPowRootDivides`). Moving the transform itself into std (a
  `Mod/Transform.sw`) is a design question for Matt, not a lemma move:
  it adds std API. Batches A and B above are the parts worth moving
  whatever is decided.
- **`Aoc.Common.PrefixSums`** was noted on 7 Nov as a generic structure
  std could take whole. Still true, still unfiled as far as I can find.

## Looked at and left out

- **Per-record eta lemmas** (`colourEta`, `programEta`, `bagEta`,
  `instructionEta`, `dataEta` and 12 more: 17 in all, 16 proved by
  `byComputing`). They are per type, so not std. Seventeen one-line
  lemmas for one fact suggests the gap is in the language (a record
  rebuilt from its own fields should compute), not the library: a
  finding for the record-eta work, not a lemma move.
- **Arithmetic and `Bool` shapes closed by one tactic**: 2026/Day04's
  `Cost.sw` shapes (`colorsShape`, `possibleShape`, `squareBound`,
  `part2Shape`), `zeroPlus` (Scan.sw:90), 2026/Day03 `squareLogTotal`,
  rogue `sectionFits`, 2020/Day19 `scaleStep`, 2021/Day05 `absDiffPositive`
  and `stepsFixed*`. SW-2167's rule applies: the use site writes the
  tactic.
- **Field one-liners** `subMulOne`, `subMulZero`
  (Common/Proofs/LinearComplete.sw:153,155): each is one or two rewrites
  with `Mul.mulOne`, `Sub.subSelf`, `Sub.subZero`.
- **2026 day 4's `rootSumDivides`, `rootSumApart`, `lookupAtMost`
  (2026/Day03/Proofs/Cost.sw:21)**: already thin wrappers over std
  (`Mod.sumPowRootDivides`, `Set.containsTimeAtMost`) at the day's sizes.
- **`butterflyLow`, `butterfliesDistinct`**
  (2026/Day04/Periodicity/Proofs/Indices.sw:31,51) and `sumCombination`,
  `plusNegTurn`: pure `Nat` and `Mod` statements, but the shapes are the
  transform's own index arithmetic. They move with the module or not at
  all.
- **`notMemFrontAnd`** (2026/Day01/Proofs/FirstThree.sw:14): the
  orchestrator already ruled it too specific (SW-5371).
- **`Position.distance`** (2024/Day20/Day20.sw:102 and rogue
  Model.sw:22): the same Manhattan distance, but rogue is its own project
  and can't import `Aoc.Common`; `Aoc.Common.Plane` has `Coords.distance`
  for the signed plane. One AoC day only, so nothing to share yet.
- **Same name, different thing**: `diagonalSame`, `middle`, `addAll`,
  `quadrants`, `operatorOf`, `countStep`, `sumCounts`, `idsBelow`,
  `pairCounted`, `templatesDistinct`, `Joined` share a name across days
  and nothing else.

## Batches as lanes

| Batch | What | Target files | Lemmas | Model | Est. | Order |
| --- | --- | --- | --- | --- | --- | --- |
| (filed) SW-2173 + batch D | Parse and Text, with `Parse.NatWritten` | Parse/Runs.sw, Parse/RunsChars.sw, Text | about 8 + 4 | Sonnet | 45 min | first: 8 copies of `runsAsValue`, 5 of `NumberWritten` |
| (filed) SW-2170 + batch C's List rows | List last, reverse, counts, sums, `allSome`, ranges, membership | List/Filter.sw, Membership.sw, Positions.sw, Toolkit.sw | about 25 + 6; split in two | Sonnet | 2 × 45 min | second |
| (filed) SW-2174 + batch C's Option, Bag, Vec rows | Option, Pair, Map, Set | Option/Lemmas.sw, Map/Map.sw, Set/Spec.sw, Bag/Bag.sw, Vec/Vec.sw | about 15 + 4 | Sonnet | 45 min | any time |
| (filed) SW-2172 + batch B | Nat digits and bits, Mod | Nat/Digits.sw, Nat/Bits.sw, Nat/Arith.sw, Mod/Ring.sw | about 10 + 9 | Sonnet | 60 min | any time |
| A | Array `getOr` lemmas | Array/Array.sw | 5 | Sonnet or DeepSeek | 30 min | any time |
| Table 2 | deletions | none in std | 13 | DeepSeek | 30 min | any time; AoC only |
| E | grid-of-symbols parse proofs | Aoc/Common/Proofs/GridParse.sw | 3 | Sonnet | 60 min | after SW-1656 if that is scheduled |
| F | small shared defs | Aoc/Common/Bits.sw, Grid.sw, Proofs/GridGraph.sw; Nat/Bits.sw for `BitwiseXor` | 6 | Sonnet | 45 min | any time |
| G | `Option.eqSomeOfUnique`; `writtenUnique` survey | Option/Lemmas.sw, Aoc/Common/Proofs | 1 + a look at 21 | Sonnet | 30 min | any time |

The estimates are lane time, from the 7 Nov lanes that did run (SW-2169
and SW-2171, each briefed at 60 min) and the usual 0.3 ratio of actual to
estimate; they assume each lane also switches the days over, which is
most of the work.
