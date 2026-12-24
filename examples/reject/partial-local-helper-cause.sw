-- expect-error: E-PARTIAL
-- A helper that turns out partial can't be called from total code. The message
-- is where it is called, and also points at what in it is partial (SW-7886).
import Std (Nat)

def spin (n: Nat): {Partial} Nat := spin (n + 1)

def total (n: Nat): Nat :=
  let helper := (k: Nat) =>
    let double := k * 2
    spin double
  helper n

def withCallback (say: Nat → {e} Nat) (n: Nat): {e} Nat :=
  let helper := (k: Nat) => spin k + say k
  helper n

def withCallbackFirst (say: Nat → {e} Nat) (n: Nat): {e} Nat :=
  let helper := (k: Nat) => say k + spin k
  helper n

type Never: Type

def never (n: Nat): {Partial} Never := never (n + 1)

theorem contradiction: Void :=
  let helper := (k: Nat) => never k
  noNever (helper 0)

def noNever: Never → Void
  | ()
