-- expect-error: E-PATTERN-REPEAT
-- A repeat in an arm whose condition is named is refused for now: the name
-- would cover only the user's part of the condition the repeat adds to
-- (docs/proposals/equality-patterns.md §2.8). Write the equation into the
-- named condition by hand.
import Std (Bool, Nat)

def positivePair: (Nat, Nat) → Bool
  | (a, a) if h: 0 < a => True
  | _ => False
