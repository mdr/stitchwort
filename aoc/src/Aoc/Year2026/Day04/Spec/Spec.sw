--| Day 4 as the puzzle states it: the printer repeats its list of instructions
--| along the barcode, each instruction painting one stripe its colour, and a
--| stripe either shows the colour painted there or can't be read. We want
--| the fewest instructions that could have printed a barcode.
--|
--| The proofs (Proofs/) show that `solvePart1` and `solvePart2` give those
--| numbers.

namespace Aoc.Year2026.Day04.Spec
import Aoc.Year2026.Day04 (..)
import Std (List, Nat, Option)

--| Stripe `index` is painted by instruction `index % instructions.length`,
--| so no instructions can paint any stripe.
def CouldPrint (instructions: List Color) (barcode: Barcode): Prop :=
  ∀ (index: Nat) (stripe: Stripe) => barcode.get index = Some stripe
    → ∃ (painted: Color) => instructions.get (index % instructions.length) = Some painted
      ∧ (stripe = Seen painted ∨ stripe = Unreadable)

--| `count` instructions could print the barcode, and no fewer could.
def IsFewest (barcode: Barcode) (count: Nat): Prop :=
  (∃ (instructions: List Color) => instructions.length = count ∧ CouldPrint instructions barcode)
    ∧ ∀ (instructions: List Color) => CouldPrint instructions barcode → count ≤ instructions.length
