-- `let x <- e` takes the value out of an `Option`, and the rest of the
-- block uses it. If `e` is `None`, so is the whole block: no nesting, and no
-- `match … | None => None` at every step. The last line says what the block
-- gives, `Some (…)`.
import Std (List, Map, Option)

def ages: Map Text Nat := Map.fromList [("ada", 36), ("alan", 41)]

def ageGap (a b: Text): Option Nat :=
  let first <- ages.get a
  let second <- ages.get b
  Some (if first > second then first - second else second - first)

test "both known" := ageGap "ada" "alan" == Some 5
test "one unknown" := ageGap "ada" "grace" == None

-- A pattern takes the value apart, and `Result` works the same way: the
-- first `Err` is the block's result.
def parseDigit (c: Char): Result Nat Text := c.digitValue.toResult "not a digit: ${c}"

def coordinate (text: Text): Result (Nat, Nat) Text := match text.toList with
  | [x, ',', y] =>
    let column <- parseDigit x
    let row <- parseDigit y
    Ok (column, row)
  | _ => Err "expected two digits and a comma"

test "parsed" := coordinate "3,4" == Ok (3, 4)
test "the first error" := coordinate "3,y" == Err "not a digit: y"

-- It is only a shorter way to write `flatMap` and `map`: `ageGap` is the
-- same term as the nest of calls, so the `Option` lemmas apply to it.
theorem ageGapIsFlatMap ∀ (a b: Text):
    ageGap a b
      = (ages.get a).flatMap (first =>
        (ages.get b).map (second => if first > second then first - second else second - first)) :=
  byComputing
