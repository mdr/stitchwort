--| Facts about the frequencies as the changes repeat: one more change adds
--| it, a whole pass adds the net change, and within the first pass the
--| frequencies are the running sums `Pass.ofChanges` takes the range of.

namespace Aoc.Year2018.Day01.Proofs
import Aoc.Year2018.Day01 (..)
import Aoc.Year2018.Day01.Spec (..)
import Std (Eq, Int, List, Nat, NonEmptyList, Option, Stream)

theorem frequencyZero ∀ (changes: NonEmptyList Int): frequencyAfter changes 0 = 0 := byComputing

--| `q` whole passes add `q` times the frequency after one pass.
theorem frequencyPasses ∀ (changes: NonEmptyList Int) (q r: Nat):
    frequencyAfter changes (q * changes.length + r)
      = q.toInt * frequencyAfter changes changes.length + frequencyAfter changes r :=
  rewrite <- sumIsFrequency changes then Stream.cycleSumPasses changes q r

--| Up to one pass, the frequency is the running sum of the changes.
theorem frequencyWithin ∀ (changes: NonEmptyList Int) (r: Nat)
    (within: r ≤ changes.length):
    frequencyAfter changes r = List.foldLeft (List.take changes.toList r) 0 (+) :=
  rewrite Stream.cycleTakeWithin changes r within

--| Part 1's answer is the frequency after one pass.
theorem sumIsFrequency ∀ (changes: NonEmptyList Int): changes.sum = frequencyAfter changes changes.length :=
  calc changes.sum
    _ = List.foldLeft (List.take changes.toList changes.length) 0 (+) :=
      rewrite List.takeAll changes.toList changes.length arithmetic
    _ = frequencyAfter changes changes.length := (frequencyWithin changes changes.length arithmetic).flipped

--| A pass's net change is the frequency after one pass.
theorem netIsFrequency ∀ (changes: NonEmptyList Int):
    (Pass.ofChanges changes).net = frequencyAfter changes changes.length :=
  calc (Pass.ofChanges changes).net
    _ = (List.scanLeft changes.toList 0 (+)).last := byComputing
    _ = List.foldLeft changes.toList 0 (+) := List.scanLeftLast _ _ _
    _ = frequencyAfter changes changes.length := sumIsFrequency changes

--| Within the first pass, counting its end, the frequency lies in the pass's range.
theorem inPassRange ∀ (changes: NonEmptyList Int) (r: Nat)
    (within: r ≤ changes.length):
    (Pass.ofChanges changes).lowest ≤ frequencyAfter changes r
      ∧ frequencyAfter changes r ≤ (Pass.ofChanges changes).highest :=
  let frequencies := changes.scanLeft 0 (+)
  let got: List.get frequencies.toList r = Some (frequencyAfter changes r) := calc List.get frequencies.toList r
    _ = Some (List.foldLeft (List.take changes.toList r) 0 (+)) := List.getScanLeft (+) changes.toList 0 r arithmetic
    _ = Some (frequencyAfter changes r) := rewrite frequencyWithin changes r within
  let mem := List.memOfGet frequencies.toList r (frequencyAfter changes r) got
  (
    NonEmptyList.minimumLe frequencies (frequencyAfter changes r) mem,
    NonEmptyList.maximumLe frequencies (frequencyAfter changes r) mem
  )

--| With no net change, one pass is checked.
theorem passesOne ∀ (pass: Pass) (zero: pass.net = 0): pass.passesToCheck = 1 := match pass with
  | { net, lowest, highest } => rewrite zero

--| The passes checked cover the first pass's range: that many passes' net change is wider than the range.
theorem passesCover ∀ (pass: Pass)
    (nonzero: pass.net ≠ 0)
    (ordered: pass.lowest ≤ pass.highest):
    pass.highest - pass.lowest < pass.passesToCheck.toInt * pass.net.abs :=
  match pass with
    | { net, lowest, highest } =>
      match net with
        | OfNat Zero => (nonzero byComputing).impossible
        | OfNat (Succ d) | NegSucc d =>
          let spread := highest - lowest
          let step: Int := OfNat (Succ d)
          let quotientNonneg: 0 ≤ spread / step + 0 := Int.divFloorNonneg d spread 0 arithmetic
          let back: (spread / step + 1).toNat.toInt = spread / step + 1 := Int.toIntToNat _ arithmetic
          rewrite back then Int.ltDivSuccMul spread step arithmetic

--| A repeat anywhere gives one whose earlier moment is in the first pass:
--| moving both back by the same whole passes takes the same off each.
theorem repeatFromFirstPass ∀ (changes: NonEmptyList Int) (i j: Nat)
    (before: i < j)
    (same: frequencyAfter changes i = frequencyAfter changes j):
    ∃ (x y: Nat) => x < changes.length ∧ x < y ∧ y ≤ j ∧ frequencyAfter changes x = frequencyAfter changes y :=
  let length := changes.length
  let laps := i / length
  let x := i % length
  let y := j - laps * length
  let splitI: i = laps * length + x := Nat.divModEq i length
  let first: x < length := Nat.modLess i length arithmetic
  let splitJ: j = laps * length + y := arithmetic [splitI]
  let atI: frequencyAfter changes i = laps.toInt * frequencyAfter changes length + frequencyAfter changes x :=
    calc frequencyAfter changes i
      _ = frequencyAfter changes (laps * length + x) := Eq.cong (frequencyAfter changes) splitI
      _ = laps.toInt * frequencyAfter changes length + frequencyAfter changes x := frequencyPasses changes laps x
  let atJ: frequencyAfter changes j = laps.toInt * frequencyAfter changes length + frequencyAfter changes y :=
    calc frequencyAfter changes j
      _ = frequencyAfter changes (laps * length + y) := Eq.cong (frequencyAfter changes) splitJ
      _ = laps.toInt * frequencyAfter changes length + frequencyAfter changes y := frequencyPasses changes laps y
  (x, y, first, arithmetic [splitI, splitJ], arithmetic, arithmetic [atI, atJ, same])

--| When the frequency moves each pass, a repeat whose earlier moment is in
--| the first pass has its later moment within the passes `solvePart2` checks.
--| The later moment is `q` passes and `r` changes in: its frequency is `q`
--| net changes from one in the first pass's range, which holds the earlier
--| frequency too, so `q` net changes fit in the range, and `passesCover`
--| says fewer than `passesToCheck` do.
theorem repeatWithinBound ∀ (changes: NonEmptyList Int) (x y: Nat)
    (first: x < changes.length)
    (same: frequencyAfter changes x = frequencyAfter changes y)
    (moving: (Pass.ofChanges changes).net ≠ 0):
    y < (Pass.ofChanges changes).passesToCheck * changes.length + 1 :=
  let pass := Pass.ofChanges changes
  let length := changes.length
  let q := y / length
  let r := y % length
  let splitY: y = q * length + r := Nat.divModEq y length
  let rBelow: r < length := Nat.modLess y length arithmetic
  let atY: frequencyAfter changes y = q.toInt * frequencyAfter changes length + frequencyAfter changes r :=
    calc frequencyAfter changes y
      _ = frequencyAfter changes (q * length + r) := Eq.cong (frequencyAfter changes) splitY
      _ = q.toInt * frequencyAfter changes length + frequencyAfter changes r := frequencyPasses changes q r
  let rangeX := inPassRange changes x arithmetic
  let rangeR := inPassRange changes r arithmetic
  let steps: q.toInt * pass.net = q.toInt * frequencyAfter changes length :=
    Eq.cong (net => q.toInt * net) (netIsFrequency changes)
  let within :=
    Int.mulAbsLeOfBounds pass.net
      (pass.highest - pass.lowest)
      q
      (arithmetic [steps, atY, same, rangeX, rangeR])
      (arithmetic [steps, atY, same, rangeX, rangeR])
  let cover := passesCover pass moving (arithmetic [rangeX])
  let positive: 0 < pass.net.abs := arithmetic [Int.absNatAbs pass.net]
  let fewer: q.toInt < pass.passesToCheck.toInt :=
    Int.ltOfMulLtMul q.toInt pass.passesToCheck.toInt pass.net.abs positive (arithmetic [within, cover])
  let more: Succ q * length ≤ pass.passesToCheck * length :=
    Nat.leMulRight (Succ q) pass.passesToCheck length (arithmetic [fewer])
  let lap: Succ q * length = length + q * length := byComputing
  arithmetic [splitY, rBelow, more, lap]
