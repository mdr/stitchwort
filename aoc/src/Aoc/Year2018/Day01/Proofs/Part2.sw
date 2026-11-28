--| Part 2 is correct: when `solvePart2` gives a frequency, it is the first
--| frequency reached twice (`Spec.FirstRepeat`).

namespace Aoc.Year2018.Day01.Proofs
import Aoc.Year2018.Day01 (..)
import Aoc.Year2018.Day01.Spec (..)
import Std (Int, List, NonEmptyList, Option, Stream)

--| The stream `solvePart2` searches holds, at position `n`, the frequency
--| after the first `n` changes.
theorem frequencyAt ∀ (changes: NonEmptyList Int) (n: Nat):
    (Stream.cycle changes |> .scan 0 (+)).at n = frequencyAfter changes n :=
  rewrite Stream.scanAt, Stream.foldTake

--| A repeat the search finds among the first `bound` moments is the first
--| repeat: `Stream.findRepeatSome` says no two moments before it repeat, and
--| `frequencyAt` turns each fact about the searched stream into one about
--| `frequencyAfter`.
theorem foundIsFirst ∀ (changes: NonEmptyList Int) (bound: Nat) (r: Stream.Repeat Int)
    (searched: (Stream.cycle changes |> .scan 0 (+)).findRepeat bound = Some r):
    FirstRepeat changes r.value :=
  let frequencies := Stream.cycle changes |> .scan 0 (+)
  let repeat := Stream.findRepeatSome frequencies bound r searched
  let atAgain: frequencyAfter changes r.again = r.value := calc frequencyAfter changes r.again
    _ = frequencies.at r.again := (frequencyAt changes r.again).flipped
    _ = r.value := repeat.valueAtAgain.flipped
  let atFirst: frequencyAfter changes r.first = r.value := calc frequencyAfter changes r.first
    _ = frequencies.at r.first := (frequencyAt changes r.first).flipped
    _ = frequencies.at r.again := repeat.same
    _ = frequencyAfter changes r.again := frequencyAt changes r.again
    _ = r.value := atAgain
  (
    r.first,
    r.again,
    repeat.firstBefore,
    atFirst,
    atAgain,
    (i j order equal =>
      repeat.noEarlierRepeat i j order.left order.right
        (rewrite frequencyAt changes i, frequencyAt changes j then equal))
  )

--| When `solvePart2` gives `frequency`, it is the first frequency reached
--| twice: it is the repeat the search found (`foundIsFirst`).
theorem part2Some ∀ (changes: NonEmptyList Int) (frequency: Int)
    (found: solvePart2 changes = Some frequency):
    FirstRepeat changes frequency :=
  let bound := (Pass.ofChanges changes).passesToCheck * changes.length + 1
  match searched: (Stream.cycle changes |> .scan 0 (+)).findRepeat bound with
    | Some r => rewrite <- Option.someInjective found then foundIsFirst changes bound r searched

--| When `solvePart2` gives `None`, no frequency is ever reached twice.
--| Any collision pair that exists implies a collision that starts in the
--| first pass and ends within the bound, so you only have to check the
--| bound. To find it, slide both moments of the pair back along their
--| repeat lines (each moment's copies, one per pass, lie on a line, since
--| every pass adds the same net change) until the earlier one is in the
--| first pass (`repeatFromFirstPass`); the later one is then within the
--| bound (`repeatWithinBound`). With no net change, the first pass ends
--| back at 0, a collision already within the bound.
theorem part2None ∀ (changes: NonEmptyList Int) (none: solvePart2 changes = None): NeverRepeats changes :=
  let frequencies := Stream.cycle changes |> .scan 0 (+)
  let pass := Pass.ofChanges changes
  let bound := pass.passesToCheck * changes.length + 1
  match searched: frequencies.findRepeat bound with
    | None =>
      let distinct := Stream.findRepeatNone frequencies bound searched
      let apart: ∀ (x y: Nat) => x < y → y < bound → frequencyAfter changes x ≠ frequencyAfter changes y :=
        x y before below equal =>
          distinct x y before below (rewrite frequencyAt changes x, frequencyAt changes y then equal)
      i j before same =>
        if moving: pass.net = 0 then
          let ends: frequencyAfter changes 0 = frequencyAfter changes changes.length := calc frequencyAfter changes 0
            _ = 0 := frequencyZero changes
            _ = pass.net := moving.flipped
            _ = frequencyAfter changes changes.length := netIsFrequency changes
          apart 0 changes.length (NonEmptyList.lengthPos changes) (rewrite passesOne pass moving then arithmetic) ends
        else
          let (x, y, first, order, _, again) := repeatFromFirstPass changes i j before same
          apart x y order (repeatWithinBound changes x y first again moving) again

--| Part 2 is correct both ways: a frequency `solvePart2` gives is the first
--| reached twice, and when it gives none, none is ever reached twice.
theorem part2Correct ∀ (changes: NonEmptyList Int):
    (∀ (frequency: Int) => solvePart2 changes = Some frequency → FirstRepeat changes frequency)
      ∧ (solvePart2 changes = None → NeverRepeats changes) :=
  (part2Some changes, part2None changes)
