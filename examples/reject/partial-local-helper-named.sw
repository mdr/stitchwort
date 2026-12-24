-- expect-error: E-PARTIAL
-- A local helper that runs a partial function is partial, so a function whose
-- type doesn't say `Partial` can't call it. The message names the helper
-- (SW-7863).
import Std (Nat)

def spin (n: Nat): {Partial} Nat := spin (n + 1)

def viaHelper (say: Nat → {e} ()) (n: Nat): {e} Nat :=
  let helper := (k: Nat) => spin k
  say n
  helper n
