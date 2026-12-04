--| The literature's solver is right: its transforms return every shift's true mismatch count
--| ([`mismatchesTrue`]), so it finds the fewest instructions ([`fewestInstructionsCorrect`]) and both parts'
--| answers ([`part1Correct`], [`part2Correct`]).

namespace Aoc.Year2026.Day04.Periodicity.Proofs
import Aoc.Year2026.Day04 (Barcode)
import Aoc.Year2026.Day04.Periodicity (
  fewestInstructions,
  mismatches,
  shortestPeriod,
  solvePart1,
  solvePart2,
  stripeCode
)
import Aoc.Year2026.Day04.Proofs (fewestUnique)
import Aoc.Year2026.Day04.Spec (IsFewest)
import Std (Eq, List)

--| The transforms count each shift's mismatches exactly.
theorem mismatchesTrue ∀ (barcode: Barcode): mismatches (barcode.map stripeCode) = trueMismatches barcode := ?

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
