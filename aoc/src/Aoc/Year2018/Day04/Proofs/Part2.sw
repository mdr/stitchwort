--| Part 2 is correct: `solvePart2`'s answer meets strategy 2
--| (`part2Correct`), and it gives none exactly when nobody slept
--| (`part2None`).

namespace Aoc.Year2018.Day04.Proofs
import Aoc.Year2018.Day04 (..)
import Aoc.Year2018.Day04.Spec (..)
import Std (Eq, List, Map, Nat, Option)

--| The answer is a guard times a minute whose count in part 2's tally no
--| other pair beats, and those counts are `timesAsleep`.
theorem part2Correct ∀ (naps: List Nap) (answer: Nat) (solved: solvePart2 naps = Some answer): Strategy2 naps answer :=
  let pairs := [for nap in naps, asleepAt in nap.minutes => (nap.guard, asleepAt)]
  match found: Map.counts pairs |> .maxKeyBy (_ count => count) with
    | Some (guard, minute) =>
      let (count, there, atMost) := maxKeyByFacts (Map.counts pairs) (_ count => count) (guard, minute) found
      let counted: count = timesAsleep naps guard minute :=
        Eq.trans (countsGet pairs (guard, minute) count there) (pairsCount naps guard minute)
      let positive := Map.countsPositive pairs (guard, minute) count there
      let noMore: ∀ (other: GuardId) (otherMinute: Nat) => timesAsleep naps other otherMinute
        ≤ timesAsleep naps guard minute :=
        other otherMinute =>
          let times := pairsCount naps other otherMinute
          if occurs: 0 < pairs.count (== (other, otherMinute)) then
            let beaten := atMost (other, otherMinute) _ (countsPresent pairs (other, otherMinute) occurs)
            arithmetic
          else arithmetic
      (guard, minute, (Option.someInjective solved).flipped, noMore, arithmetic)

--| Part 2's tally has an entry just when some nap lasts a minute.
theorem part2None ∀ (naps: List Nap): solvePart2 naps = None ↔ NobodySlept naps :=
  let pairs := [for nap in naps, asleepAt in nap.minutes => (nap.guard, asleepAt)]
  {
    forward = solved =>
      match found: Map.counts pairs |> .maxKeyBy (_ count => count) with
        | None =>
          (each inNaps =>
            if short: each.awake ≤ each.asleep then short
            else
              let slept := sleptAtStart naps each inNaps arithmetic
              let times := pairsCount naps each.guard each.asleep
              let present := countsPresent pairs (each.guard, each.asleep) arithmetic
              (maxKeyByNone (Map.counts pairs) (_ count => count) _ _ present found).impossible),
    backward = nobody =>
      match found: Map.counts pairs |> .maxKeyBy (_ count => count) with
        | None => byComputing
        | Some (guard, minute) =>
          let (count, there, atMost) := maxKeyByFacts (Map.counts pairs) (_ count => count) (guard, minute) found
          let counted := Eq.trans (countsGet pairs (guard, minute) count there) (pairsCount naps guard minute)
          let positive := Map.countsPositive pairs (guard, minute) count there
          let none := nobodyAsleep naps nobody guard minute
          arithmetic
  }
