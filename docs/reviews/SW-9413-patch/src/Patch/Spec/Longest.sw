-- No common subsequence beats the plain recursion.
namespace Patch.Spec
import Patch (..)
import Std (DecEq, List, Nat)

theorem keptCounted ∀ [auto eq: DecEq a] (old new: List a):
    (plainScored old new).kept = (keptItems (plainDiff old new)).length :=
  match induct (plainScored old new) with
    | eq1 => byComputing
    | eq2 y ys ih => ih
    | eq3 x xs ih => ih
    | eq4IfTrue x xs y ys same ih => arithmetic
    | eq4IfFalse x xs y ys differ ih1 ih2 =>
      betterOf
        (s => s.kept = (keptItems s.edits).length)
        ((plainScored xs [y, ..ys]).delete x)
        ((plainScored [x, ..xs] ys).insert y)
        ih1
        ih2

theorem withoutHead ∀ [z: a] [small large: List a] (sub: Subsequence a [z, ..small] large): Subsequence a small large :=
  match sub with
    | Skip y _ rest inner => Skip y _ _ (withoutHead inner)
    | Take y _ rest inner => Skip y _ _ inner

theorem withoutHeads ∀ [z x: a] [small large: List a]
    (sub: Subsequence a [z, ..small] [x, ..large]):
    Subsequence a small large :=
  match sub with
    | Skip _ _ _ inner => withoutHead inner
    | Take _ _ _ inner => inner

theorem betterKeeps ∀ (first second: Scored a):
    first.kept ≤ (first.better second).kept ∧ second.kept ≤ (first.better second).kept :=
  cases

theorem plainKeepsAll ∀ [auto eq: DecEq a] (old new: List a):
    ∀ (common: List a) => Subsequence a common old
      → Subsequence a common new
      → common.length ≤ (plainScored old new).kept :=
  match induct (plainScored old new) with
    | eq1 => common inOld _ => (match inOld with | Nothing => byComputing)
    | eq2 y ys ih => common inOld _ => (match inOld with | Nothing => arithmetic)
    | eq3 x xs ih => common _ inNew => (match inNew with | Nothing => arithmetic)
    | eq4IfTrue x xs y ys same ih => common inOld inNew =>
      (match common with
        | [] => arithmetic
        | [z, ..rest] => ih rest (withoutHeads inOld) (withoutHeads inNew))
    | eq4IfFalse x xs y ys differ ih1 ih2 =>
      let (first, second) := betterKeeps ((plainScored xs [y, ..ys]).delete x) ((plainScored [x, ..xs] ys).insert y)
      common inOld inNew =>
        match inOld with
          | Skip _ _ _ inXs => Nat.leTrans _ _ _ (ih1 common inXs inNew) first
          | Take _ small _ inXs =>
            match inNew with
              | Skip _ _ _ inYs => Nat.leTrans _ _ _ (ih2 [x, ..small] (Take x small xs inXs) inYs) second
              | Take _ _ _ _ => (differ.read byComputing).impossible

theorem plainKeepsTheMost ∀ [auto eq: DecEq a] (old new common: List a)
    (inOld: Subsequence a common old)
    (inNew: Subsequence a common new):
    common.length ≤ (plainScored old new).kept :=
  plainKeepsAll old new common inOld inNew
