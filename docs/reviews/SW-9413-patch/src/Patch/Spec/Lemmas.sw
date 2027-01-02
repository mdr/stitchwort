-- The lemmas behind Spec.sw.
namespace Patch.Spec
import Patch (..)
import Std (DecEq, List, Nat, Option, Result)

-- The table and the plain recursion.

--| The row the table should hold: the plain recursion at each suffix of `new`.
def plainRow [auto eq: DecEq a] (old new: List a): Row a := match new with
  | [] => Last (plainScored old [])
  | [y, ..ys] => More (plainScored old [y, ..ys]) (plainRow old ys)

theorem plainRowFirst ∀ [auto eq: DecEq a] (old new: List a): (plainRow old new).first = plainScored old new :=
  match new with
    | [] => byComputing
    | [y, ..ys] => byComputing

theorem bottomRowPlain ∀ [auto eq: DecEq a] (new: List a): bottomRow new = plainRow [] new := match new with
  | [] => byComputing
  | [y, ..ys] => rewrite bottomRowPlain ys, plainRowFirst [] ys

theorem rowAbovePlain ∀ [auto eq: DecEq a] (x: a) (xs new: List a):
    rowAbove x new (plainRow xs new) = plainRow [x, ..xs] new :=
  match new with
    | [] => byComputing
    | [y, ..ys] => rewrite rowAbovePlain x xs ys, plainRowFirst xs ys, plainRowFirst [x, ..xs] ys

theorem tableIsPlain ∀ [auto eq: DecEq a] (old new: List a): table old new = plainRow old new := match old with
  | [] => bottomRowPlain new
  | [x, ..xs] => rewrite tableIsPlain xs new then rowAbovePlain x xs new

-- Both sides of the plain script.

theorem betterOf ∀ (p: Scored a → Prop) (first second: Scored a) (one: p first) (two: p second):
    p (first.better second) :=
  match second.kept <= first.kept with
    | True => one
    | False => two

theorem oldSidePlain ∀ [auto eq: DecEq a] (old new: List a): oldSide (plainDiff old new) = old :=
  match induct (plainScored old new) with
    | eq1 => byComputing
    | eq2 y ys ih => ih
    | eq3 x xs ih => rewrite ih
    | eq4IfTrue x xs y ys same ih => rewrite ih
    | eq4IfFalse x xs y ys differ ih1 ih2 =>
      betterOf
        (s => oldSide s.edits = [x, ..xs])
        ((plainScored xs [y, ..ys]).delete x)
        ((plainScored [x, ..xs] ys).insert y)
        (rewrite ih1)
        ih2

theorem newSidePlain ∀ [auto eq: DecEq a] (old new: List a): newSide (plainDiff old new) = new :=
  match induct (plainScored old new) with
    | eq1 => byComputing
    | eq2 y ys ih => rewrite ih
    | eq3 x xs ih => ih
    | eq4IfTrue x xs y ys same ih => rewrite ih, same.read
    | eq4IfFalse x xs y ys differ ih1 ih2 =>
      betterOf
        (s => newSide s.edits = [y, ..ys])
        ((plainScored xs [y, ..ys]).delete x)
        ((plainScored [x, ..xs] ys).insert y)
        ih1
        (rewrite ih2)

-- Running a script over its own old side.

theorem runOwnSide ∀ [auto eq: DecEq a] (at: Nat) (edits: List (Edit a)) (rest: List a):
    runEdits at edits (oldSide edits ++ rest) = Ok (newSide edits, rest) :=
  match edits with
    | [] => byComputing
    | [Insert x, ..more] => rewrite runOwnSide (at) more rest
    | [Keep x, ..more] => rewrite runOwnSide (at + 1) more rest, DecEq.refl x
    | [Delete x, ..more] => rewrite runOwnSide (at + 1) more rest, DecEq.refl x

theorem applyOwnSide ∀ [auto eq: DecEq a] (edits: List (Edit a)):
    applyEdits edits (oldSide edits) = Some (newSide edits) :=
  let run := runOwnSide 1 edits []
  rewrite List.appendNil at run then rewrite run

theorem oldSideReverse ∀ (edits: List (Edit a)): oldSide (reverseEdits edits) = newSide edits := match edits with
  | [] => byComputing
  | [Keep x, ..more] | [Insert x, ..more] => rewrite oldSideReverse more
  | [Delete x, ..more] => oldSideReverse more

theorem newSideReverse ∀ (edits: List (Edit a)): newSide (reverseEdits edits) = oldSide edits := match edits with
  | [] => byComputing
  | [Keep x, ..more] | [Delete x, ..more] => rewrite newSideReverse more
  | [Insert x, ..more] => newSideReverse more

theorem keptInOld ∀ (edits: List (Edit a)): Subsequence a (keptItems edits) (oldSide edits) := match edits with
  | [] => Nothing
  | [Keep x, ..more] => Take x _ _ (keptInOld more)
  | [Delete x, ..more] => Skip x _ _ (keptInOld more)
  | [Insert x, ..more] => keptInOld more

theorem keptInNew ∀ (edits: List (Edit a)): Subsequence a (keptItems edits) (newSide edits) := match edits with
  | [] => Nothing
  | [Keep x, ..more] => Take x _ _ (keptInNew more)
  | [Insert x, ..more] => Skip x _ _ (keptInNew more)
  | [Delete x, ..more] => keptInNew more
