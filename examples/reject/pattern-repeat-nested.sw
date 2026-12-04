-- expect-error: E-PATTERN-REPEAT
-- Depth doesn't matter: `a` three times inside one tuple, and a repeat
-- inside a constructor's argument, are repeats of one arm.
import Std (Bool, Nat, Option)

def allSame: (Nat, Nat, Nat) → Bool
  | (a, a, a) => True
  | _ => False

def sameInside: Option (Nat, Nat) → Bool
  | Some (x, x) => True
  | _ => False
