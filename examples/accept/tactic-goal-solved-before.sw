-- A tactic's goal may name an unknown that an earlier argument solved:
-- `pickBoth`'s `b` is what `byComputing` makes it, `True`, and only then
-- does `pick b x` compute to `x`. The tactic after it reads the goal with
-- that known.
import Std (Bool, Nat)

def pick (b: Bool): Nat → Nat := match b with
  | True => n => n
  | False => n => 0

def both (b: Bool): Bool → Bool := match b with
  | True =>
    (match
      | True => True
      | False => False)
  | False => c => False

theorem pickBoth ∀ [b: Bool] (x: Nat) (p: b = True ∧ pick b x = x): pick b x = x := p.right

theorem bothBoth ∀ [b: Bool] (c: Bool) (p: b = True ∧ both b c = c): both b c = c := p.right

theorem byAlgebra ∀ (x: Nat): pick True x = x := pickBoth x (Both byComputing algebra)

theorem byCases ∀ (c: Bool): both True c = c := bothBoth c (Both byComputing cases)
