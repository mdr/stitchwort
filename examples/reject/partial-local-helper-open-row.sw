-- expect-error: E-ABILITY
-- In a definition with a row variable, a partial helper's row is left open for
-- the uses that need it wider. Called in a `match` arm, or when it takes two
-- parameters, it needs its type written, and the message says so (SW-7883).
import Std (Nat)

def spin (n: Nat): {Partial} Nat := spin (n + 1)

def inArm (say: Nat → {e} Nat) (n: Nat): {e} Nat :=
  let helper := (k: Nat) => spin k
  let later := () =>
    match n with
      | 0 => helper 1
      | _ => 2
  say n

def twoParameters (say: Nat → {e} Nat) (n: Nat): {e} Nat :=
  let helper := (j k: Nat) => spin (j + k)
  let later := () => helper 1 2
  say n

-- Accepted, with the type written.
def written (say: Nat → {e} Nat) (n: Nat): {e} Nat :=
  let helper: Nat → {Partial} Nat := k => spin k
  let later: () → {Partial} Nat := () =>
    match n with
      | 0 => helper 1
      | _ => 2
  say n

def writtenApart (say: Nat → {e} Nat) (n: Nat): {e} Nat :=
  let helper: Nat → Nat → {Partial} Nat := j k => spin (j + k)
  let later: () → {Partial} Nat := () => helper 1 2
  say n
