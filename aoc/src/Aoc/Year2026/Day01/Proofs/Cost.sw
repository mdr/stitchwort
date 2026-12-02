--| Day 1's time bounds (docs/proposals/aoc-2026-bounds.md): how long each
--| step takes, in the number of IDs `n`, the different IDs among them `d`
--| (at most `n`), and the input's length `m` (its characters). Counting is
--| O(n log d), each ranking a sort of the `d` counts, so both parts are
--| O(n log n), and the whole day O(m log m).

namespace Aoc.Year2026.Day01.Proofs
import Aoc.Year2026.Day01 (..)
import Std (Bag, Bool, Cost, Decidable, Effect, Fail, List, Nat, Pair, Text)
import Std.Cost (O)
import Std.Nat (log2)

--| `productOfFirstThree` takes at most `4 * d + 20` calls on a ranking of
--| `d` entries: the test for a tie walks the rest of the ranking, at 3 calls
--| an entry.
theorem productOfFirstThreeAtMost ∀ (ranked: List (ContainerId, Nat)):
    productOfFirstThree.time ranked ≤ 4 * ranked.length + 20 :=
  match ranked with
    | [] => byComputing
    | [(first, a)] => byComputing
    | [(first, a), (second, b)] => byComputing
    | [(first, a), (second, b), (third, count), ..rest] =>
      let any :=
        List.anyTimeAtMost rest
          (arg => (arg.snd.decEq count).holds)
          (arg => Pair.snd.time arg + (Nat.decEq.time arg.snd count + Decidable.holds.time (arg.snd.decEq count)))
          3
          (match
            | (id, n) => byComputing)
      match tie: rest.any (.snd == count) with
        | True | False => arithmetic [any]

--| Comparing two IDs, through `new Nat`'s `Ord`, takes at most 6 calls.
theorem idCompareAtMost ∀ (a b: ContainerId):
    ContainerId.value.time a + ContainerId.value.time b + (1 + Nat.compare.time a.value b.value) ≤ 6 :=
  match a, b with | ContainerId x, ContainerId y => arithmetic [Nat.compareTimeAtMost x y]

--| `idCounts` takes at most `275 * n * (n.log2 + 1) + 15` calls on `n` IDs.
--|
--| Proof idea: building the bag is O(n log d) ([`Bag.fromListTimeAtMost`]),
--| and `d ≤ n` makes each step's `3 * log2 (d + 1) + 3` at most `6 *
--| (n.log2 + 1)`; reading the entries back is O(d).
theorem idCountsAtMost ∀ (ids: List ContainerId): idCounts.time ids ≤ 275 * (ids.length * (ids.length.log2 + 1)) + 15 :=
  let n := ids.length
  let d := ids.toBag.entries.length
  let cmpT := (a b: ContainerId) =>
    ContainerId.value.time a + ContainerId.value.time b + (1 + Nat.compare.time a.value b.value)
  let fromList := Bag.fromListTimeAtMost ids cmpT 6 idCompareAtMost
  let entries := Bag.entriesTimeIs ids.toBag
  let few := Bag.lengthEntriesFromList ids
  let logs := Nat.log2Mono (d + 1) (n + 1) (arithmetic [few])
  let levels: 3 * Nat.log2 (d + 1) + 3 ≤ 6 * (n.log2 + 1) := arithmetic [logs, Nat.log2Succ n]
  let perItem := Nat.leMulRight (3 * Nat.log2 (d + 1) + 3) (6 * (n.log2 + 1)) 42 levels
  let all := Nat.leMulRight ((3 * Nat.log2 (d + 1) + 3) * 42 + 11) (6 * (n.log2 + 1) * 42 + 11) n (arithmetic [perItem])
  let regroup: (6 * (n.log2 + 1) * 42 + 11) * n = 252 * (n * (n.log2 + 1)) + 11 * n := algebra
  let linear: n * 1 ≤ n * (n.log2 + 1) := Cost.mulLe n 1 (n.log2 + 1) (arithmetic)
  calc idCounts.time ids
    _ = 1 + (1 + Bag.fromList.time ids cmpT + Bag.entries.time ids.toBag) := byComputing
    _ ≤ 275 * (n * (n.log2 + 1)) + 15 := arithmetic [fromList, entries, few, all, regroup, linear]

--| `solvePart1` takes at most `343 * n * (n.log2 + 1) + 41` calls on `n` IDs.
--|
--| Proof idea: counting ([`idCountsAtMost`]), then sorting the `d ≤ n`
--| counts with a key and a comparison of constant cost, which is O(d log d)
--| and so O(n log n) ([`Nat.mulLog2Mono`]), then a walk of the sorted
--| counts, which are as many as before.
theorem part1AtMost ∀ (ids: List ContainerId): solvePart1.time ids ≤ 343 * (ids.length * (ids.length.log2 + 1)) + 41 :=
  let n := ids.length
  let counts := idCounts ids
  let d := counts.length
  let few: d ≤ n := Bag.lengthEntriesFromList ids
  let sorted :=
    List.sortOnDescendingTimeAtMost counts Pair.snd
      (r => Pair.snd.time r)
      (a b => Nat.compare.time a b)
      1
      3
      (match | (id, count) => byComputing)
      Nat.compareTimeAtMost
  let regroup: 64 * d * (d.log2 + 1) = 64 * (d * (d.log2 + 1)) := algebra
  let smaller := Nat.mulLog2Mono d n few
  let same := List.permLength (counts.sortOnDescending Pair.snd) counts (List.sortOnDescendingPerm counts Pair.snd)
  let pick := productOfFirstThreeAtMost (counts.sortOnDescending Pair.snd)
  let linear: d * 1 ≤ d * (d.log2 + 1) := Cost.mulLe d 1 (d.log2 + 1) (arithmetic)
  calc solvePart1.time ids
    _ = 1
        + (idCounts.time ids
          + List.sortOnDescending.time counts Pair.snd (r => Pair.snd.time r) (a b => Nat.compare.time a b)
          + productOfFirstThree.time (counts.sortOnDescending Pair.snd)) := byComputing
    _ ≤ 343 * (n * (n.log2 + 1)) + 41 := arithmetic [idCountsAtMost ids, sorted, regroup, smaller, same, pick, linear]

--| `solvePart2` takes at most `343 * n * (n.log2 + 1) + 41` calls on `n`
--| IDs, as `solvePart1` does: the sort is ascending instead.
theorem part2AtMost ∀ (ids: List ContainerId): solvePart2.time ids ≤ 343 * (ids.length * (ids.length.log2 + 1)) + 41 :=
  let n := ids.length
  let counts := idCounts ids
  let d := counts.length
  let few: d ≤ n := Bag.lengthEntriesFromList ids
  let sorted :=
    List.sortOnTimeAtMost counts Pair.snd
      (r => Pair.snd.time r)
      (a b => Nat.compare.time a b)
      1
      3
      (match | (id, count) => byComputing)
      Nat.compareTimeAtMost
  let regroup: 64 * d * (d.log2 + 1) = 64 * (d * (d.log2 + 1)) := algebra
  let smaller := Nat.mulLog2Mono d n few
  let same := List.permLength (counts.sortOn Pair.snd) counts (List.sortOnPerm counts Pair.snd)
  let pick := productOfFirstThreeAtMost (counts.sortOn Pair.snd)
  let linear: d * 1 ≤ d * (d.log2 + 1) := Cost.mulLe d 1 (d.log2 + 1) (arithmetic)
  calc solvePart2.time ids
    _ = 1
        + (idCounts.time ids
          + List.sortOn.time counts Pair.snd (r => Pair.snd.time r) (a b => Nat.compare.time a b)
          + productOfFirstThree.time (counts.sortOn Pair.snd)) := byComputing
    _ ≤ 343 * (n * (n.log2 + 1)) + 41 := arithmetic [idCountsAtMost ids, sorted, regroup, smaller, same, pick, linear]

--| Counting the IDs is O(n log n).
theorem idCountsBound: idCounts.time ∈ O (n * log2 n) where n := ids.length :=
  Cost.ofLe _ _ 550 290 (ids => arithmetic [idCountsAtMost ids, Nat.mulLog2SuccLe ids.length])

--| Taking the first three of a ranking is linear in its length.
theorem productOfFirstThreeLinear: productOfFirstThree.time ∈ O (d) where d := ranked.length :=
  Cost.ofLe _ _ 4 20 (ranked => productOfFirstThreeAtMost ranked)

--| Part 1 is O(n log n) in the number of IDs.
theorem part1Bound: solvePart1.time ∈ O (n * log2 n) where n := ids.length :=
  Cost.ofLe _ _ 686 384 (ids => arithmetic [part1AtMost ids, Nat.mulLog2SuccLe ids.length])

--| Part 2 is O(n log n) in the number of IDs.
theorem part2Bound: solvePart2.time ∈ O (n * log2 n) where n := ids.length :=
  Cost.ofLe _ _ 686 384 (ids => arithmetic [part2AtMost ids, Nat.mulLog2SuccLe ids.length])

--| `parseIds` takes at most `73 * m + 66` calls on `m` characters, whether
--| it finishes or fails.
--|
--| Proof idea: splitting into lines is linear; each line costs at most
--| `12 * line.length + 50` (reading its digits, and the failure message,
--| built whether or not the line is a number); the lines have at most the
--| input's characters in all ([`Text.sumLengthLines`]), and are at most one
--| more than them ([`Text.lengthLines`]).
theorem parseIdsAtMost ∀ (input: Text): parseIds.time input ≤ 73 * input.length + 66 :=
  let lines := input.lines
  let linesTime := Text.linesFromTimeLe (Text.toList input) [] []
  let chars := Text.sumLengthLines input
  let count := Text.lengthLines input
  let total: ∀ (m: Nat) => parseIds.time input = 1 + (Text.lines.time input + m)
    → m ≤ 12 * lines.sumBy Text.length + 51 * lines.length + 1
    → parseIds.time input ≤ 73 * input.length + 66 :=
    m eq most => arithmetic [eq, most, linesTime, chars, count]
  let mapped: ∀ (lineTime: Text → Nat) (m: Nat) => m ≤ lines.sumBy lineTime + lines.length + 1
    → (∀ (line: Text) => lineTime line ≤ 12 * line.length + 50)
    → m ≤ 12 * lines.sumBy Text.length + 51 * lines.length + 1 :=
    lineTime m most each => arithmetic [most, List.sumByLinearAtMost lines lineTime Text.length 12 50 each]
  total _ byComputing
    (mapped _ _ (List.mapFailTimeLe lines _ _) (line =>
      let read := Text.toNatTimeAtMost line
      let quoted := List.appendTimeIs (Text.toText line).toList ['\'']
      let same: (Text.toText line).toList.length = line.toList.length := byComputing
      match parsed: line.toNat with
        | None => arithmetic [read, quoted, same]
        | Some v => arithmetic [read, quoted, same]))

--| The day's work without its printing (`main` reads and prints, so it has no
--| time function): parse the IDs, then both parts.
def solve (input: Text): {Fail} (Nat, Nat) :=
  let ids := parseIds input
  (solvePart1 ids, solvePart2 ids)

--| `solve` takes at most `2131 * m * (m.log2 + 1) + 1521` calls on `m`
--| characters (the factor is written last: `arithmetic` takes literal
--| factors on the left only up to 1000).
--|
--| Proof idea: parsing is linear ([`parseIdsAtMost`]); if it finishes, it
--| gives one ID a line ([`List.lengthMapFail`]), so at most `m + 1` IDs,
--| and each part is O(n log n) in them ([`part1AtMost`], [`part2AtMost`]);
--| `n log n` at `m + 1` is at most three times that at `m`, and 2
--| ([`Nat.mulLog2Succ`]).
theorem solveAtMost ∀ (input: Text): solve.time input ≤ input.length * (input.length.log2 + 1) * 2131 + 1521 :=
  let m := input.length
  let lines := input.lines
  let bound := (n: Nat) => 686 * (n * (n.log2 + 1)) + 82
  let grows: ∀ (i j: Nat) => i ≤ j → bound i ≤ bound j := i j le => arithmetic [Nat.mulLog2Mono i j le]
  let finish: ∀ (done: List ContainerId → Nat) (t p x l: Nat) => t
    = 1 + (p + Effect.foldComp done (o rest => 0) (parseIds input))
    → p ≤ 73 * m + 66
    → (∀ (ids: List ContainerId) => done ids ≤ bound (ids.length + 0))
    → bound lines.length ≤ 686 * l + 82
    → l ≤ 3 * x + 2
    → m * 1 ≤ x
    → t ≤ x * 2131 + 1521 :=
    done t p x l eq parsed most up succ linear =>
      let solved :=
        Effect.foldCompStopAtMostBy done
          (.length + 0)
          bound
          lines.length
          (parseIds input)
          grows
          most
          (List.lengthMapFail lines _ 0)
      arithmetic [eq, parsed, solved, up, succ, linear]
  finish _
    (solve.time input)
    (parseIds.time input)
    (m * (m.log2 + 1))
    ((m + 1) * (Nat.log2 (m + 1) + 1))
    byComputing
    (parseIdsAtMost input)
    (ids =>
      let second :=
        Effect.foldCompStopAtMost
          (x => solvePart2.time ids)
          (343 * (ids.length * (ids.length.log2 + 1)) + 41)
          (solvePart1 ids)
          (x => part2AtMost ids)
      arithmetic [part1AtMost ids, second])
    (grows lines.length (m + 1) (Text.lengthLines input))
    (Nat.mulLog2Succ m)
    (Cost.mulLe m 1 (m.log2 + 1) (arithmetic))

--| Parsing is linear in the input's length.
theorem parseIdsLinear: parseIds.time ∈ O (m) where m := input.length :=
  Cost.ofLe _ _ 73 66 (input => parseIdsAtMost input)

--| The whole day, parsing then both parts, is O(m log m) in the input's
--| length.
theorem dayBound: solve.time ∈ O (m * log2 m) where m := input.length :=
  Cost.unscale _ _ 5 (Cost.ofLe _ _ 853 3652 (input => arithmetic [solveAtMost input, Nat.mulLog2SuccLe input.length]))
