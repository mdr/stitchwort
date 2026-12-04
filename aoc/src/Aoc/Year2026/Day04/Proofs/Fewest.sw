namespace Aoc.Year2026.Day04.Proofs
import Aoc.Year2026.Day04 (..)
import Aoc.Year2026.Day04.Spec (..)
import Std (List, Nat, Option)

--| A painting of the columns is a list of instructions: the instructions paint column `c`
--| with `paint c`, and back the other way column `c` gets instruction `c`.
theorem printableIff ∀ (barcode: Barcode) (length: Nat)
    (positive: 0 < length):
    printableIn (barcode.map .requirement) length = True
      ↔ ∃ (instructions: List Color) => instructions.length = length ∧ CouldPrint instructions barcode :=
  let columns := printableInTrue (barcode.map .requirement) length positive
  {
    forward = holds =>
      let (paint, fits) := columns.forward holds
      let instructions := (0 ..< length).map paint
      let sized: instructions.length = length :=
        rewrite List.lengthMap (0 ..< length) paint, List.lengthRange 0 length then arithmetic
      (
        instructions,
        sized,
        index stripe found =>
          let column := index % length
          let below: column < length := Nat.modLess index length (zero => arithmetic)
          let painted: instructions.get column = Some (paint column) :=
            rewrite List.getOfGetOr instructions column Red (rewrite sized then below),
                List.getOrMapRange paint Red length 0 column below
          let required: stripe.requirement.allows (paint column) = True :=
            fits index stripe.requirement (rewrite List.getMap barcode Stripe.requirement index, found)
          (paint column, rewrite sized then painted, (Stripe.requirementAllows stripe (paint column)).forward required)
      ),
    backward = (instructions, sized, could) =>
      columns.backward (
        column => instructions.getOr column Red,
        offset requirement found =>
          let mapped: Option.map (barcode.get offset) Stripe.requirement = Some requirement :=
            rewrite <- List.getMap barcode Stripe.requirement offset then found
          match seen: barcode.get offset with
            | Some stripe =>
              let same: stripe.requirement = requirement := Option.someInjective mapped
              let (painted, got, shows) := could offset stripe seen
              let atColumn: instructions.get (offset % length) = Some painted := rewrite <- sized then got
              rewrite <- same, List.getOrOfGet instructions (offset % length) Red painted atColumn then
                (Stripe.requirementAllows stripe painted).backward shows
      )
  }

theorem printsNothing ∀ (instructions: List Color) (barcode: Barcode)
    (could: CouldPrint instructions barcode)
    (none: instructions.length = 0):
    barcode.length = 0 :=
  match barcode with
    | [] => byComputing
    | [stripe, ..rest] =>
      let (painted, got, _) := could 0 stripe byComputing
      match instructions with
        | [first, ..others] => cases

def Stripe.anyPaint: Stripe → Color
  | Seen color => color
  | Unreadable => Red

theorem printsItself ∀ (barcode: Barcode): CouldPrint (barcode.map .anyPaint) barcode := index stripe found =>
  let below: index < barcode.length := List.getSomeLt barcode index stripe found
  let sameIndex: index % (barcode.map .anyPaint).length = index :=
    rewrite List.lengthMap barcode Stripe.anyPaint then Nat.modSmall index barcode.length below
  let shows: stripe = Seen stripe.anyPaint ∨ stripe = Unreadable := match stripe with
    | Seen color => Inl byComputing
    | Unreadable => Inr byComputing
  (stripe.anyPaint, (rewrite sameIndex, List.getMap barcode Stripe.anyPaint index, found), shows)

--| The search's first printable length is printable, and any shorter instructions would make an
--| earlier length printable; a barcode's own stripes, as instructions, always print it, so the
--| search finds nothing only for an empty barcode.
theorem fewestCorrect ∀ (barcode: Barcode): IsFewest barcode barcode.fewestInstructions :=
  let printable := printableIn (barcode.map .requirement)
  match found: (1 ..= barcode.length).find printable with
    | Some count =>
      let (passes, member) := List.findSome (1 ..= barcode.length) printable count found
      let (low, high) := (List.memRange count 1 (barcode.length + 1)).forward member
      (
        (printableIff barcode count arithmetic).forward passes,
        others otherCould =>
          if enough: count ≤ others.length then enough
          else if none: others.length = 0 then
            let empty := printsNothing others barcode otherCould none
            arithmetic
          else
            let otherPasses :=
              (printableIff barcode others.length arithmetic).backward (others, byComputing, otherCould)
            let fails :=
              List.findRangeFirst printable (barcode.length + 1 - 1) 1 count found others.length arithmetic arithmetic
            let clash: False = True := rewrite fails at otherPasses then otherPasses
            cases
      )
    | None =>
      match barcode with
        | [] => (([], byComputing, index stripe found => cases), others _ => arithmetic)
        | [stripe, ..rest] =>
          let whole := [stripe, ..rest]
          let passes := (printableIff whole whole.length arithmetic).backward (
            whole.map .anyPaint,
            List.lengthMap whole Stripe.anyPaint,
            printsItself whole
          )
          let member: whole.length ∈ (1 ..= whole.length) :=
            (List.memRange _ 1 (whole.length + 1)).backward (arithmetic, arithmetic)
          (List.findNoneNotMem (1 ..= whole.length) printable whole.length passes member found).impossible
