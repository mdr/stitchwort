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

-- A right fold that is a `map`: the hint says so.
def doubled: List Nat → List Nat
  | [] => []
  | [x, ..rest] => [x * 2, ..doubled rest]

-- A right fold a simpler function says: the hint names that function
-- (`map`, `flatMap`, `sumBy`, `length`) instead of `foldRight`.
def doubledAgain: List Nat → List Nat
  | [] => []
  | [x, ..rest] => [x * 2 + 1, ..doubledAgain rest]

def repeated: List Nat → List Nat
  | [] => []
  | [x, ..rest] => List.replicate x x ++ repeated rest

def weighted: List Nat → Nat
  | [] => 0
  | [x, ..rest] => x * 3 + weighted rest

def howMany: List Nat → Nat
  | [] => 0
  | [_, ..rest] => 1 + howMany rest

def howManyAgain: List Nat → Nat
  | [] => 0
  | [_, ..rest] => Succ (howManyAgain rest)

-- A parameter the `[]` arm ignores (`_`, as `L-UNUSED-PATTERN` asks) is
-- still the one the step passes on: a right fold.
def joinMap: (xs: List Nat) → (f: Nat → List Nat) → List Nat
  | [], _ => []
  | [x, ..xs], f => List.append (f x) (joinMap xs f)
