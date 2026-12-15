-- expect-error: E-TYPE-MISMATCH
-- A named `match` used for its equation `h` doesn't need to find its
-- expression in the goal, so when an arm that writes `h` fails, the error
-- is about the arm, and the not-found warning would only distract (SW-1614).
import Std (Nat)

def double (n: Nat): Nat := n + n

theorem bad (n: Nat): double n = n + n :=
  match h: n * 2 with
    | Zero => byComputing
    | Succ k => h
