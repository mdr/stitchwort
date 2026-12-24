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

-- A lambda inside the helper doesn't hide what the helper runs: `inner` is
-- never called, and isn't what makes `helper` partial.
def other (n: Nat): {Partial} Nat := other (n + 2)

def withInner (n: Nat): Nat :=
  let helper := (k: Nat) =>
    let top := spin k
    let inner := (j: Nat) => other j
    top + 1
  helper n

def withInnerBesideCallback (say: Nat → {e} Nat) (n: Nat): {e} Nat :=
  let helper := (k: Nat) =>
    let top := spin k
    let inner := (j: Nat) => other j
    top + 1
  helper n

def withTotalInner (say: Nat → {e} Nat) (n: Nat): {e} Nat :=
  let helper := (k: Nat) =>
    let top := spin k
    let inner := (j: Nat) => j + 1
    top + inner 1
  helper n

type Never: Type

def never (n: Nat): {Partial} Never := never (n + 1)

theorem contradiction: Void :=
  let helper := (k: Nat) => never k
  noNever (helper 0)

def noNever: Never → Void
  | ()
