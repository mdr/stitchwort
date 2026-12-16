-- expect-warning: W-ARRAY-COPY
-- A definition that changes the array inside its `Option` parameter
-- (`Some a`) does it in place, and a caller passing an `Option` it uses
-- again pays the copy at the call: `size + 1` of the array inside a
-- `Some`, nothing for a `None`, which holds no array.
import Std (Array, Nat, Option)

def hundred: Array Nat := Array.replicate (count := 100) 0

def pushInto (state: Option (Array Nat)) (i: Nat): Option (Array Nat) := match state with
  | Some a => Some (a.push i)
  | None => None

def sizeOf (state: Option (Array Nat)): Nat := match state with
  | Some a => a.size
  | None => 0

theorem pushIntoInPlace ∀ (a: Array Nat) (i: Nat): pushInto.time (Some a) i = 2 := byComputing

def keepAndPush (state: Option (Array Nat)): Nat := sizeOf (pushInto state 0) + sizeOf state

theorem keepAndPushCopies: keepAndPush.time (Some hundred) = 109 := byComputing

theorem keepAndPushNone: keepAndPush.time None = 5 := byComputing

def pushFresh (count: Nat): Nat := sizeOf (pushInto (Some (Array.replicate count 0)) 0)

theorem pushFreshInPlace ∀ (count: Nat): pushFresh.time count = count + 6 := byComputing
