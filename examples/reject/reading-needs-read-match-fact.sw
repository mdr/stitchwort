-- expect-error: E-TYPE-MISMATCH
-- The fact `match h: n = 5` gives is the test's, `n == 5`: the note says that
-- `h.read` is `n = 5`, and nothing else, since that is all it takes.
import Std (Nat)

def five (n: Nat) (h: n = 5): Nat := n

def orNone (n: Nat): Nat := match h: n = 5 with
  | True => five n h
  | False => 0
