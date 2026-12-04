-- A repeat's later occurrences are hidden variables, shown as the name
-- with a dagger, `a✝`, then `a✝¹` for a third occurrence; the arm's fact is
-- the equations, and the arms below know they fail
-- (docs/proposals/equality-patterns.md §2.6).
import Std (Bool, Nat)

def allSame: (Nat, Nat, Nat) → Bool
  | (a, a, a) => True
  | _ => False

theorem pairs ∀ (p: Nat → Nat → Prop) (x y: Nat): p x y := match x, y with
  | a, a => ?
  | a, b => ?

theorem triples ∀ (p: (Nat, Nat, Nat) → Prop) (t: (Nat, Nat, Nat)): p t := match t with
  | (a, a, a) => ?
  | _ => ?
