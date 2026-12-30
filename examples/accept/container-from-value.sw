-- A container `f` that only the value given says: a type of one argument is
-- `f` of that argument (SW-5313).
import Std (Nat, Option)

type Joiner (f: Type → Type) = | MkJoiner (flatten: f (f Nat) → f Nat)

def optionJoiner: Joiner Option :=
  MkJoiner (match
    | Some y => y
    | None => None)

def join [f: Type → Type] (x: f (f Nat)) (m: Joiner f): f Nat := match m with | MkJoiner flatten => flatten x

test "f from the value" := join (Some (Some 3)) optionJoiner == Some 3

def levels [f: Type → Type] [a: Type] (x: f (f a)): Nat := 2

test "by the value alone" := levels (Some (Some 3)) == 2

test "lists" := levels [[3]] == 2
