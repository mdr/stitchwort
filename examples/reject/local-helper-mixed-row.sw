-- expect-error: E-ABILITY
-- A helper that performs `Ask` as well as calling something in `e` has the
-- row `{Ask | e}`, so it can't be called where only `{e}` is allowed
-- (SW-7883).
import Std (Nat)

ability Ask where
  ask: () → {Ask} Nat

def quiet (say: Nat → {e} ()) (n: Nat): {e} Nat :=
  let helper := (k: Nat) =>
    say k
    k + Ask.ask ()
  helper n
