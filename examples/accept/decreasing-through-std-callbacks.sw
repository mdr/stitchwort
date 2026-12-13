-- `decreasing` sees a recursive call made inside a function passed to a
-- std function that has a `…Cong` lemma beside it (`List.count`,
-- `List.takeWhile`, `Result.traverse`, `Either.mapLeft`, `Option.filter`;
-- SW-6780), as it does inside `List.map`.
import Std (Either, List, Nat, Option, Result, Text)

def countBelow (fuel: Nat) (xs: List Nat): Nat
    decreasing fuel
:=
  if smaller: fuel - 1 < fuel then xs.count (x => countBelow (fuel - 1) [] < x) else 0

def prefixBelow (fuel: Nat) (xs: List Nat): List Nat
    decreasing fuel
:=
  if smaller: fuel - 1 < fuel then xs.takeWhile (x => (prefixBelow (fuel - 1) []).length < x) else []

def checkAll (fuel: Nat) (xs: List Nat): Result (List Nat) Text
    decreasing fuel
:=
  if smaller: fuel - 1 < fuel then Result.traverse xs (x => if (checkAll (fuel - 1) []).isOk then Ok x else Err "no")
  else Ok []

def relabel (fuel: Nat) (e: Either Nat Nat): Either Nat Nat
    decreasing fuel
:=
  if smaller: fuel - 1 < fuel then
    Either.mapLeft e (x => x + (match relabel (fuel - 1) (Left 0) with | Left n | Right n => n))
  else e

def keepBig (fuel: Nat) (o: Option Nat): Option Nat
    decreasing fuel
:=
  if smaller: fuel - 1 < fuel then o.filter (x => (keepBig (fuel - 1) None).isSome || x > 1) else o

test "countBelow" := countBelow 3 [1, 2, 3] == 3
test "prefixBelow" := prefixBelow 2 [1, 2] == [1, 2]
test "checkAll" := checkAll 2 [1, 2] == Ok [1, 2]
test "relabel" := relabel 2 (Left 1) == Left 1
test "keepBig" := keepBig 2 (Some 2) == Some 2
