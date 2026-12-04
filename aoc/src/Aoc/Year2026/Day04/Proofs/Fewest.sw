namespace Aoc.Year2026.Day04.Proofs
import Aoc.Year2026.Day04 (..)
import Aoc.Year2026.Day04.Spec (..)
import Std (DecEq, Eq, Finite, List, Nat, NonEmptyList, Option)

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
            fits index stripe.requirement (rewrite NonEmptyList.getMap barcode Stripe.requirement index, found)
          (paint column, rewrite sized then painted, (Stripe.requirementAllows stripe (paint column)).forward required)
      ),
    backward = (instructions, sized, could) =>
      columns.backward (
        column => instructions.getOr column Red,
        offset requirement found =>
          let mapped: Option.map (barcode.get offset) Stripe.requirement = Some requirement :=
            rewrite <- NonEmptyList.getMap barcode Stripe.requirement offset then found
          match seen: barcode.get offset with
            | Some stripe =>
              let same: stripe.requirement = requirement := Option.someInjective mapped
              let (painted, got, shows) := could offset stripe seen
              let atColumn: instructions.get (offset % length) = Some painted := rewrite <- sized then got
              rewrite <- same, List.getOrOfGet instructions (offset % length) Red painted atColumn then
                (Stripe.requirementAllows stripe painted).backward shows
      )
  }

--| Printing a barcode takes at least one instruction.
theorem printsNeedInstructions ∀ (instructions: List Color) (barcode: Barcode)
    (could: CouldPrint instructions barcode):
    0 < instructions.length :=
  let (painted, got, _) := could 0 barcode.head byComputing
  match instructions with | [first, ..others] => arithmetic

def Stripe.anyPaint: Stripe → Color
  | Seen color => color
  | Unreadable => Red

theorem printsItself ∀ (barcode: Barcode): CouldPrint (barcode.map .anyPaint).toList barcode := index stripe found =>
  let below: index < barcode.length := NonEmptyList.getSomeLt barcode index stripe found
  let sameIndex: index % (barcode.map .anyPaint).length = index :=
    rewrite NonEmptyList.lengthMap barcode Stripe.anyPaint then Nat.modSmall index barcode.length below
  let shows: stripe = Seen stripe.anyPaint ∨ stripe = Unreadable := match stripe with
    | Seen color => Inl byComputing
    | Unreadable => Inr byComputing
  (stripe.anyPaint, (rewrite sameIndex, NonEmptyList.getMap barcode Stripe.anyPaint index, found), shows)

--| The instructions include each colour the barcode shows, and those colours are all different, so
--| there are at least as many instructions as colours.
theorem printsEveryColor ∀ (instructions: List Color) (barcode: Barcode)
    (could: CouldPrint instructions barcode):
    barcode.colors.length ≤ instructions.length :=
  List.distinctLength barcode.colors instructions
    (List.distinctFilter Finite.all barcode.shows ((List.isDistinctIff Finite.all).forward byComputing))
    (color member =>
      let (_, shown) := List.memFilter Finite.all barcode.shows member
      let (stripe, inBarcode, same) :=
        List.anyMember
          (stripe => stripe.shows color = True)
          barcode.toList
          ((List.anyIff barcode.toList (.shows color)).forward shown)
      let (index, found) := List.getOfMem barcode.toList stripe inBarcode
      let seen: stripe = Seen color := DecEq.sound (same: (stripe == Seen color) = True)
      let (painted, atColumn, paints) := could index stripe found
      let colorOf := (stripe: Stripe) =>
        match stripe with
          | Seen seenColor => seenColor
          | Unreadable => color
      let isPainted: color = painted := match rewrite seen at paints then paints with
        | Inl both => Eq.cong colorOf both
        | Inr clash =>
          let wrong: True = False :=
            Eq.cong
              (matches
                | Seen _)
              clash
          cases
      rewrite isPainted then List.memOfGet instructions _ painted atColumn)

--| Any instructions that print the barcode are at least as many as `fewestPossible`.
theorem printsAtLeastPossible ∀ (instructions: List Color) (barcode: Barcode)
    (could: CouldPrint instructions barcode):
    barcode.fewestPossible ≤ instructions.length :=
  Nat.maxLe 1 barcode.colors.length instructions.length
    (printsNeedInstructions instructions barcode could)
    (printsEveryColor instructions barcode could)

--| The search's first printable length is printable, and any shorter instructions would make an
--| earlier length printable, or be fewer than `fewestPossible`, which no instructions are. With no
--| shorter length printable, the barcode's own stripes, as instructions, print it.
theorem fewestCorrect ∀ (barcode: Barcode): IsFewest barcode barcode.fewestInstructions :=
  let printable := printableIn (barcode.map .requirement)
  let start := barcode.fewestPossible
  let startPositive: 1 ≤ start := Nat.leMaxLeft 1 barcode.colors.length
  let shorterPasses := (others: List Color) (otherCould: CouldPrint others barcode) =>
    (printableIff barcode others.length (printsNeedInstructions others barcode otherCould)).backward (
      others,
      byComputing,
      otherCould
    )
  match found: (start ..< barcode.length).find printable with
    | Some count =>
      let (passes, member) := List.findSome (start ..< barcode.length) printable count found
      let (low, high) := (List.memRange count start barcode.length).forward member
      (
        (printableIff barcode count arithmetic).forward passes,
        others otherCould =>
          if enough: count ≤ others.length then enough
          else
            let fails :=
              List.findRangeFirst printable _ start count found others.length
                (printsAtLeastPossible others barcode otherCould)
                arithmetic
            let otherPasses := shorterPasses others otherCould
            let clash: False = True := rewrite fails at otherPasses then otherPasses
            cases
      )
    | None => (
      ((barcode.map .anyPaint).toList, NonEmptyList.lengthMap barcode Stripe.anyPaint, printsItself barcode),
      others otherCould =>
        if enough: barcode.length ≤ others.length then enough
        else
          let member: others.length ∈ (start ..< barcode.length) := (List.memRange _ start barcode.length).backward (
            printsAtLeastPossible others barcode otherCould,
            arithmetic
          )
          (List.findNoneNotMem
            (start ..< barcode.length)
            printable
            others.length
            (shorterPasses others otherCould)
            member
            found).impossible
    )
