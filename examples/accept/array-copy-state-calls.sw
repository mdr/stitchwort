-- expect-warning: W-ARRAY-COPY
-- A state that a function reads and hands back is held as one read here is, and
-- a change made several calls away copies as one made here does: each is told of
-- at the call written here (docs/codes/W-ARRAY-COPY.md, SW-9256).
import Std (Array, Nat, State)

def now (): {State (Array Nat)} Array Nat := State.get()

def next (i: Nat): {State (Array Nat)} () := State.modify (.set i 1)

def nextOf (i: Nat): {State (Array Nat)} () := match i with
  | Zero => next 0
  | Succ k => nextOf k

def viaRead (): {State (Array Nat)} Nat :=
  let old := now()
  next 2
  old.getOr 0 0

def viaChange (): {State (Array Nat)} Nat :=
  let old := State.get()
  nextOf 2
  old.getOr 0 0

-- Read first: nothing is held at the change.
def inPlace (): {State (Array Nat)} Nat :=
  let first := now().getOr 0 0
  nextOf 2
  first
