-- expect-error: E-RESOURCE
-- A proof by computation on a large literal: `isEven 3000000` recurses
-- three million calls deep, each waiting for the one inside it to say
-- `True` or `False` before `flip` can take it apart, past the checker's
-- limit however it computes. The error names the theorem and the
-- definition it was unfolding.
import Std (Eq, Nat)

def flip: Bool → Bool
  | True => False
  | False => True

def isEven: Nat → Bool
  | Zero => True
  | Succ n => flip (isEven n)

theorem evenBig: isEven 3000000 = True := byComputing
