-- expect-error: E-NO-EQUATION
-- Definitions that call each other have no `induct`, and the error for the name
-- says so (SW-9123).
import Std (Bool, Nat)

def isEven: Nat → Bool
  | 0 => True
  | Succ n => isOdd n
def isOdd: Nat → Bool
  | 0 => False
  | Succ n => isEven n

theorem evenOrNot ∀ (n: Nat): isEven n = isEven n := isEven.induct
