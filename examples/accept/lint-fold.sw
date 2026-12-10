-- expect-warning: L-FOLD
-- A recursive definition over a list that only threads an accumulator
-- through a tail call is `List.foldLeft`, and one that applies a step to
-- each element and the rest's result is `List.foldRight`: the lint `fold`
-- (a hint) says so. It has no fix, since the definition would become
-- another term and proofs using its equations would need restating.
import Std (List, Nat)

def score (total point: Nat): Nat := total * 5 + point

-- A left fold by arms, the accumulator in the header.
def completionTotal (total: Nat): List Nat → Nat
  | [] => total
  | [point, ..rest] => completionTotal (score total point) rest

-- A left fold whose step is written out, the list first.
def lastFrom (from: Nat): List Nat → Nat
  | [] => from
  | [key, ..rest] => lastFrom key rest

-- A left fold with the list in the first column and another parameter
-- passed on.
def sumScaled: (xs: List Nat) → (factor: Nat) → (acc: Nat) → Nat
  | [], _factor, acc => acc
  | [x, ..xs], factor, acc => sumScaled xs factor (acc + factor * x)

-- A left fold by a `match` on the parameter.
def countFrom (seen: Nat) (xs: List Nat): Nat := match xs with
  | [] => seen
  | [_, ..rest] => countFrom (seen + 1) rest

-- A right fold.
def total: List Nat → Nat
  | [] => 0
  | [x, ..rest] => Nat.add x (total rest)

-- A right fold whose step is written out.
def doubled: List Nat → List Nat
  | [] => []
  | [x, ..rest] => [x * 2, ..doubled rest]
