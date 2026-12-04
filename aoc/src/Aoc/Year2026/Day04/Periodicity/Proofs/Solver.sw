--| The literature's solver is right: its transforms return every shift's true mismatch count
--| ([`mismatchesTrue`]), so it finds the fewest instructions ([`fewestInstructionsCorrect`]) and both parts'
--| answers ([`part1Correct`], [`part2Correct`]).

namespace Aoc.Year2026.Day04.Periodicity.Proofs
import Aoc.Year2026.Day04 (Barcode)
import Aoc.Year2026.Day04.Periodicity (
  IsPowerOfTwo,
  findTransformModulus,
  fewestInstructions,
  inverseTransform,
  nextPowerOfTwoIs,
  mismatches,
  shortestPeriod,
  solvePart1,
  solvePart2,
  stripeCode
)
import Aoc.Year2026.Day04.Proofs (fewestUnique)
import Aoc.Year2026.Day04.Spec (IsFewest)
import Std (Array, Eq, List, Mod, Nat)

--| An array that holds each shift's mismatch count, as a residue, reads back as the counts, when
--| every count is below the modulus.
theorem countsReadBack ∀ [n: Nat] (codes: List Nat)
    (transformed: Array (Mod n)) (size: Nat)
    (sized: transformed.size = size)
    (longEnough: codes.length ≤ size)
    (holds: ∀ (shift: Nat) => shift < codes.length
      → transformed.getOr shift Mod.zero = Mod.ofNat (mismatchCount codes shift))
    (fits: ∀ (shift: Nat) => mismatchCount codes shift < n):
    (transformed.toList.take codes.length).map .value = (0 ..< codes.length).map (mismatchCount codes) :=
  let length := codes.length
  let long: length ≤ transformed.toList.length := rewrite <- sized at longEnough then longEnough
  let taken: (transformed.toList.take length).length = length := List.lengthTake transformed.toList length long
  let found: ((transformed.toList.take length).map .value).length = length :=
    rewrite List.lengthMap (transformed.toList.take length) Mod.value then taken
  let expected: ((0 ..< length).map (mismatchCount codes)).length = length :=
    rewrite List.lengthMap (0 ..< length) (mismatchCount codes) then List.lengthRange 0 length
  let each := (shift: Nat) (below: shift < ((transformed.toList.take length).map .value).length) =>
    let inRange: shift < length := rewrite found at below then below
    calc ((transformed.toList.take length).map .value).getOr shift 0
      _ = ((transformed.toList.take length).getOr shift Mod.zero).value :=
        List.getOrMapLt (transformed.toList.take length) shift Mod.zero 0 (rewrite taken then inRange) Mod.value
      _ = (transformed.getOr shift Mod.zero).value :=
        Eq.cong Mod.value (List.getOrTake transformed.toList length shift Mod.zero inRange)
      _ = (Mod.ofNat (mismatchCount codes shift): Mod n).value := Eq.cong Mod.value (holds shift inRange)
      _ = mismatchCount codes shift := valueBelow (mismatchCount codes shift) (fits shift)
      _ = ((0 ..< length).map (mismatchCount codes)).getOr shift 0 :=
        (List.getOrMapRange (mismatchCount codes) 0 length 0 shift inRange).flipped
  List.extGetOr 0 _ _ (Eq.trans found expected.flipped) each

--| Read back from the spectrum, the first `codes.length` values are the mismatch counts, for any
--| prime modulus above every count, with a suitable root.
theorem countsFromSpectrum ∀ [n: Nat]
    (root: Mod n)
    (codes: List Nat) (size: Nat)
    (prime: Nat.Prime n)
    (powerOfTwo: IsPowerOfTwo size)
    (halfTurn: HalfTurn root size)
    (invertible: (Mod.inv (Mod.ofNat size: Mod n)).isSome = True)
    (wide: 2 * codes.length - 1 ≤ size)
    (fits: ∀ (shift: Nat) => mismatchCount codes shift < n):
    ((inverseTransform root (spectrum root size codes)).toList.take codes.length).map .value
      = (0 ..< codes.length).map (mismatchCount codes) :=
  let longEnough: codes.length ≤ size := arithmetic [wide]
  let sized: (inverseTransform root (spectrum root size codes)).size = size :=
    Eq.trans (inverseTransformSize root (spectrum root size codes)) (Array.sizeTabulate size _)
  let holds := (shift: Nat) (below: shift < codes.length) =>
    spectrumCounts root codes size prime powerOfTwo halfTurn invertible wide shift below
  countsReadBack codes (inverseTransform root (spectrum root size codes)) size sized longEnough holds fits

--| The transforms count each shift's mismatches exactly.
theorem mismatchesTrue ∀ (barcode: Barcode): mismatches (barcode.map stripeCode) = trueMismatches barcode :=
  match barcode with
    | [] => byComputing
    | [stripe, ..rest] =>
      let stripes := [stripe, ..rest]
      let codes := stripes.map stripeCode
      let length := codes.length
      let lengths: length = stripes.length := List.lengthMap stripes stripeCode
      let size := Nat.nextPowerOfTwo (2 * length - 1)
      let powerOfTwo := nextPowerOfTwoIs (2 * length - 1)
      let chosen := findTransformModulus size (192 * length) powerOfTwo
      let found := findTransformModulusSuits size (192 * length) powerOfTwo
      let reads := suitsReads chosen size (192 * length) found.left
      let fits := (shift: Nat) =>
        (arithmetic [mismatchCountAtMost stripes shift, lengths, reads.left]: mismatchCount codes shift
          < chosen.modulus)
      let counts :=
        countsFromSpectrum chosen.rootMod codes size found.right powerOfTwo reads.right.left reads.right.right
          (Nat.leNextPowerOfTwo (2 * length - 1))
          fits
      let unfolded: mismatches codes
        = ((inverseTransform chosen.rootMod (spectrum chosen.rootMod size codes)).toList.take length).map .value :=
        byComputing
      calc mismatches codes
        _ = ((inverseTransform chosen.rootMod (spectrum chosen.rootMod size codes)).toList.take length).map .value :=
          byComputing
        _ = (0 ..< length).map (mismatchCount codes) := counts
        _ = trueMismatches stripes := Eq.cong (end => (0 ..< end).map (mismatchCount codes)) lengths

theorem fewestInstructionsCorrect ∀ (barcode: Barcode): IsFewest barcode (fewestInstructions barcode) :=
  let same: fewestInstructions barcode = shortestPeriod barcode.length (trueMismatches barcode) :=
    Eq.cong (counts => shortestPeriod barcode.length counts) (mismatchesTrue barcode)
  let correct := shortestPeriodCorrect barcode
  rewrite <- same at correct then correct

theorem part1Correct ∀ (barcodes: List Barcode) (counts: Barcode → Nat)
    (fewest: ∀ (barcode ∈ barcodes) => IsFewest barcode (counts barcode)):
    solvePart1 barcodes = barcodes.sumBy counts :=
  List.sumByCongMem barcodes _ counts (barcode member =>
    fewestUnique (fewestInstructionsCorrect barcode) (fewest barcode member))

theorem part2Correct ∀ (barcodes: List Barcode): IsFewest barcodes.concat (solvePart2 barcodes) :=
  fewestInstructionsCorrect barcodes.concat
