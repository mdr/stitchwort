--| Day 4's answers are right: each barcode's fewest instructions are what
--| the spec asks for (`fewestCorrect`), so part 1 adds up the right numbers
--| and part 2 finds the right number for the barcodes joined
--| (`part1Correct`, `part2Correct`). The work is in the other files here:
--| Scan.sw (the merge finds a clash exactly when no painting of the columns
--| suits every stripe), Fewest.sw (a painting of the columns is a list of
--| instructions, and the search finds the shortest), Requirements.sw (a
--| requirement as the colours it allows).

namespace Aoc.Year2026.Day04.Proofs
import Aoc.Year2026.Day04 (..)
import Aoc.Year2026.Day04.Spec (..)
import Std (Nat, NonEmptyList)

--| The spec pins down one number for each barcode.
theorem fewestUnique ∀ [barcode: Barcode] [first second: Nat]
    (isFirst: IsFewest barcode first)
    (isSecond: IsFewest barcode second):
    first = second :=
  let ((firstInstructions, firstSized, firstCould), firstLeast) := isFirst
  let ((secondInstructions, secondSized, secondCould), secondLeast) := isSecond
  let atMost := firstLeast secondInstructions secondCould
  let atLeast := secondLeast firstInstructions firstCould
  arithmetic

--| Part 1's answer is the sum of each barcode's fewest instructions.
theorem part1Correct ∀ (barcodes: NonEmptyList Barcode) (counts: Barcode → Nat)
    (fewest: ∀ (barcode: Barcode) => NonEmptyList.Mem barcode barcodes → IsFewest barcode (counts barcode)):
    solvePart1 barcodes = barcodes.sumBy counts :=
  NonEmptyList.sumByCongMem barcodes _ counts (barcode member =>
    fewestUnique (fewestCorrect barcode) (fewest barcode member))

--| Part 2's answer is the fewest instructions for all the barcodes joined into one.
theorem part2Correct ∀ (barcodes: NonEmptyList Barcode): IsFewest (Barcode.join barcodes) (solvePart2 barcodes) :=
  fewestCorrect (Barcode.join barcodes)
