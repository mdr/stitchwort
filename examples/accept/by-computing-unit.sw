-- `byComputing` proves the proposition `Unit`, and any goal that computes
-- to it, as it proves an equation whose sides compute to the same value
-- (SW-6847). The proof is `Unit`'s one value, as `()` gives.
import Std (List, Nat)

theorem unitHolds: Unit := byComputing

def AllSmall: List Nat → Prop
  | [] => Unit
  | [x, ..rest] => x < 10 ∧ AllSmall rest

theorem emptySmall: AllSmall [] := byComputing

def Good: Nat → Prop
  | 0 => Unit
  | _ => Void

theorem goodZero: Good (2 - 2) := byComputing

-- One closer for every arm, whether the arm's goal is an equation or `Unit`.
def Holds: Nat → Prop
  | 0 => Unit
  | n => n = n

theorem holdsAll ∀ (n: Nat): Holds n := match n with
  | 0 => byComputing
  | m => byComputing

-- A `rewrite` closes the goal it leaves with `byComputing`, so this too.
theorem goodAfterRewrite ∀ (n: Nat) (h: n = 0): Good n := rewrite h
