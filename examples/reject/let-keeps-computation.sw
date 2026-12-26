-- expect-error: E-TYPE-MISMATCH
-- An untyped `let` keeps the computation that its value makes inside `Some`
-- or a list: the message says so, and to write the type
-- (examples/accept/let-type-runs-computation.sw).
import Std (List, Nat, Option)

ability Ask where
  ask: () → {Ask} Nat

type Source = { run: () → {Ask} Nat, spare: () → {Ask} Nat, size: Nat }

def wants (o: Option Nat): Nat := o.getOr 0

def total (xs: List Nat): Nat := xs.sum

def inSome (r: Source): {Ask} Nat :=
  let x := Some ((if r.size == 1 then r.run else r.spare) ())
  wants x

def inList (r: Source): {Ask} Nat :=
  let answers := [(if r.size == 1 then r.run else r.spare) ()]
  total answers
