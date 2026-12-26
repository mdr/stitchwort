-- With a type on the `let`, the call inside its value is run there; without
-- one it is kept (examples/reject/let-keeps-computation.sw).
import Std (List, Nat, Option)

ability Ask where
  ask: () → {Ask} Nat

type Source = { run: () → {Ask} Nat, spare: () → {Ask} Nat, size: Nat }

def wants (o: Option Nat): Nat := o.getOr 0

def total (xs: List Nat): Nat := xs.sum

def inSome (r: Source): {Ask} Nat :=
  let x: Option Nat := Some ((if r.size == 1 then r.run else r.spare) ())
  wants x

def inList (r: Source): {Ask} Nat :=
  let answers: List Nat := [(if r.size == 1 then r.run else r.spare) ()]
  total answers
