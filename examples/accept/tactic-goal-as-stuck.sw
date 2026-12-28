-- A rule about a stuck call is found in a goal made before the unknown the
-- call waits for was solved: `pick b x`, with `b` since known to be `True`,
-- is still written so there, though it now computes to `x`.
import Std (Bool, Nat)

def pick (b: Bool): Nat → Nat := match b with
  | True => n => n
  | False => n => 0

theorem pickBoth ∀ [b: Bool] (x y: Nat) (p: b = True ∧ pick b x = y): pick b x = y := p.right

theorem pickIs ∀ (b: Bool) (x: Nat) (h: b = True): pick b x = x := cases b

theorem byRule ∀ (x y: Nat) (e: x = y): pick True x = y :=
  pickBoth x y (Both byComputing (rewrite pickIs _ _ byComputing then e))
