-- expect-error: E-AUTO-STUCK
-- A catch-all arm's facts reach a `match` inside the arm
-- (docs/proposals/catch-all-facts-in-helpers.md), but only those facts:
-- after `| 3 => …`, `n ≠ 4` is still unproved.
import Std (Bool, Nat, auto)

def wrongFact (c: Bool) (n: Nat): Nat := match n with
  | 3 => 0
  | _ =>
    1
      + (match c with
        | True => (let p: n ≠ 4 := auto; 1)
        | False => 2)
