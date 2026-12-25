-- A function whose test is SW-8391's `once`: does `match induct` still split on it?
import Std (Bool, Decidable, Eq, List, Nat, Set)

def once [a: Type] (t: Bool) (yes: t = True → a) (no: ¬(t = True) → a): a := Decidable.elim (Bool.decTrue t) yes no

def keep (s: Set Nat): List Nat → List Nat
  | [] => []
  | [x, ..rest] => once (s.contains x) (h => keep s rest) (h => [x, ..keep s rest])

theorem split ∀ (s: Set Nat) (xs: List Nat): (keep s xs).length ≤ xs.length := match induct (keep s xs) with
  | eq1 => byComputing
  | eq2IfTrue x rest h ih => arithmetic
  | eq2IfFalse x rest h ih => arithmetic

theorem whole ∀ (s: Set Nat) (xs: List Nat): (keep s xs).length ≤ xs.length := match induct (keep s xs) with
  | eq1 => byComputing
  | eq2 x rest ih => cases then arithmetic
