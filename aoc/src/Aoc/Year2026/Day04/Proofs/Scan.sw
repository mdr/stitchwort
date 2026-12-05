namespace Aoc.Year2026.Day04.Proofs
import Aoc.Year2026.Day04 (..)
import Std (Array, Bool, Eq, List, Nat, NonEmptyList, Option)

theorem keptAllows ∀ [old stripe kept: Requirement]
    (merged: old.merge stripe = kept) (painted: Color):
    kept.allows painted = (old.allows painted && stripe.allows painted) :=
  rewrite <- merged then Requirement.mergeAllows old stripe painted

--| `mergeFrom` finds no clash exactly when some painting of the columns suits both what is
--| already in each column and every stripe still to come: by induction on the stripes, where
--| each stripe's merge holds just the colours both it and its column allow.
theorem mergeFromTrue ∀ (length: Nat)
    (positive: 0 < length) (instructions: Array Requirement)
    (sized: instructions.size = length)
    (noClash: ∀ (column: Nat) => instructions.getOr column AnyColor ≠ Clash)
    (index: Nat) (stripes: List Requirement):
    printableIn.mergeFrom length instructions index stripes = True
      ↔ ∃ (paint: Nat → Color) => (∀ (column: Nat) => column < length
        → (instructions.getOr column AnyColor).allows (paint column) = True)
        ∧ ∀ (offset: Nat) (stripe: Requirement) => stripes.get offset = Some stripe
          → stripe.allows (paint ((index + offset) % length)) = True :=
  let nonzero: length ≠ 0 := zero => arithmetic
  let column := index % length
  let below: column < length := Nat.modLess index length nonzero
  match stripes with
    | [] => {
      forward = _ =>
        (
          other => (instructions.getOr other AnyColor).someAllowed,
          other _ => Requirement.allowsSomeAllowed _ (noClash other),
          offset stripe found => cases
        ),
      backward = _ => byComputing
    }
    | [stripe, ..rest] =>
      match merged: (instructions.getOr column AnyColor).merge stripe with
        | Clash => {
          forward = stuck => cases,
          backward = (paint, allowed, fits) =>
            let first: stripe.allows (paint column) = True := fits 0 stripe byComputing
            let both := keptAllows merged (paint column)
            let clashes: False = True := rewrite allowed column below, first at both then both
            cases
        }
        | kept =>
          let inRange: column < instructions.size := rewrite sized then below
          let stillSized: (instructions.set column kept).size = length :=
            rewrite Array.sizeSet instructions column kept then sized
          let stillNoClash: ∀ (other: Nat) => (instructions.set column kept).getOr other AnyColor ≠ Clash := other =>
            if same: other = column then
              rewrite same, Array.getOrSet instructions column kept AnyColor inRange then (clash => cases)
            else rewrite Array.getOrSetOther instructions column kept other AnyColor same then noClash other
          let later :=
            mergeFromTrue length positive (instructions.set column kept) stillSized stillNoClash (index + 1) rest
          {
            forward = holds =>
              let (paint, allowed, fits) := later.forward holds
              let atColumn: kept.allows (paint column) = True :=
                rewrite <- Array.getOrSet instructions column kept AnyColor inRange then allowed column below
              let (columnAllows, stripeAllows) :=
                Bool.andElim _ _ (Eq.trans (keptAllows merged (paint column)).flipped atColumn)
              (
                paint,
                other within =>
                  if same: other = column then rewrite same then columnAllows
                  else
                    rewrite <- Array.getOrSetOther instructions column kept other AnyColor same then
                      allowed other within,
                offset found =>
                  match offset with
                    | Zero => found => rewrite <- Option.someInjective found then stripeAllows
                    | Succ earlier => found => fits earlier _ found
              ),
            backward = (paint, allowed, fits) =>
              later.backward (
                paint,
                other within =>
                  if same: other = column then
                    rewrite same, Array.getOrSet instructions column kept AnyColor inRange then
                      Eq.trans
                        (keptAllows merged (paint column))
                        (Bool.andIntro (allowed column below) (fits 0 stripe byComputing))
                  else
                    rewrite Array.getOrSetOther instructions column kept other AnyColor same then allowed other within,
                earlier next found => fits (Succ earlier) next found
              )
          }

theorem zeroPlus ∀ (offset: Nat): 0 + offset = offset := arithmetic

theorem printableInTrue ∀ (requirements: NonEmptyList Requirement) (length: Nat)
    (positive: 0 < length):
    printableIn requirements length = True
      ↔ ∃ (paint: Nat → Color) => ∀ (offset: Nat) (requirement: Requirement) => requirements.get offset
        = Some requirement
        → requirement.allows (paint (offset % length)) = True :=
  let anything: ∀ (column: Nat) => (Array.replicate length AnyColor).getOr column AnyColor = AnyColor := column =>
    Array.getOrReplicate length AnyColor column
  let fromStart :=
    mergeFromTrue length positive
      (Array.replicate length AnyColor)
      (Array.sizeReplicate length AnyColor)
      (column => rewrite anything column then (clash => cases))
      0
      requirements.toList
  {
    forward = holds =>
      let (paint, _, fits) := fromStart.forward holds
      (
        paint,
        offset requirement found =>
          rewrite <- zeroPlus offset then
            fits offset requirement ((NonEmptyList.getToList requirements offset).flipped.trans found)
      ),
    backward = (paint, fits) =>
      fromStart.backward (
        paint,
        column _ => rewrite anything column then byComputing,
        offset requirement found =>
          rewrite zeroPlus offset then
            fits offset requirement ((NonEmptyList.getToList requirements offset).trans found)
      )
  }
