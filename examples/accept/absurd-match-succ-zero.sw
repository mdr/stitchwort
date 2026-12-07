-- `()` closes an argument that equates different constructors, numbers
-- included: `Succ n = 0` has no proofs, as `False = True` has none (SW-3567;
-- the cases of an equation of numbers are SW-5506's).
import Std (False, Nat)

theorem succNotZero ∀ (n: Nat) (h: Succ n = 0): False := match h with | ()

theorem zeroNotSucc ∀ (n: Nat) (h: 0 = Succ n): False := match h with | ()

theorem succNotZeroAfter ∀ (n: Nat) (h: n + 1 = 0): False := match h with | ()
