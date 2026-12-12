-- `memo-applied` fires only where the library's memoising functions get
-- every argument at once: a memoised function that is bound, passed on or
-- partly applied, and a user's own `memoiseBelow`, are left alone.
import Std (Function, List, Nat)

def square: Nat → Nat := Function.memoiseBelow 100 (k => k * k)

def useBound (xs: List Nat): List Nat := xs.map square

def letBound (xs: List Nat): List Nat :=
  let table := Function.memoiseBelow 100 (k => k * k)
  xs.map table

def passed (xs: List Nat): List Nat := xs.map (Function.memoiseBelow 100 (k => k * k))

def piped (xs: List Nat): List Nat := xs |> .map (Function.memoiseBelow 100 (k => k * k))

def Own.memoiseBelow (n: Nat) (f: Nat → Nat) (x: Nat): Nat := f (n + x)

def ownCall (x: Nat): Nat := Own.memoiseBelow 100 (k => k * k) x

@[allow "memo-applied"]
def allowed (n: Nat): Nat := Function.memoiseBelow 100 (k => k * k) n

-- A theorem states the form, it doesn't run it.
theorem squareIs ∀ (n: Nat): Function.memoiseBelow 100 (k => k * k) n = n * n :=
  Function.memoiseBelowIs 100 (k => k * k) n
