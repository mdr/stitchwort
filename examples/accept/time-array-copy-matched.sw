-- expect-warning: W-ARRAY-COPY
-- An array matched out of data (a `match` field) or bound by a `let`, passed
-- to a definition that changes it and used again: the copy is charged at the
-- call, and the time function names the variable's type from the binder's:
-- the constructor's field type at the scrutinee's parameters, or the
-- `let`'s annotation.
import Std (Array, Nat, Option)

def hundred: Array Nat := Array.replicate (count := 100) 0

def bump (array: Array Nat): Nat := (array.push 1).size

def onSome (o: Option (Array Nat)): Nat := match o with
  | Some a => bump a + a.size
  | None => 0

-- The copy is 101 (`size + 1`, as the counter charges it; the run copies
-- once, 100 elements), and the calls and reads 6.
theorem onSomeCopies: onSome.time (Some hundred) = 107 := byComputing

theorem onSomeSmaller: onSome.time (Some (Array.replicate (count := 50) 0)) = 57 := byComputing

def onLet (a: Array Nat): Nat :=
  let b: Array Nat := a.push 2
  bump b + b.size

theorem onLetCopies: onLet.time hundred = 109 := byComputing

def onPair (p: (Array Nat, Nat)): Nat := match p with | (a, n) => bump a + a.size + n

theorem onPairCopies: onPair.time (hundred, 0) = 108 := byComputing
