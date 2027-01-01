-- expect-error: E-PARTIAL-CALLBACK
-- A callback whose row is fixed and has no `Partial`: the note adds it, to the
-- callback's row and to the helper's.
import Std (Fail)

def useF (k: Nat → {Fail} Nat) (n: Nat): {Fail} Nat := k n

def loop (n: Nat): {Partial, Fail} Nat := useF loop n
