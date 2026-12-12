-- `Fail` is an ability for giving up with a message. `need` turns an
-- `Option` into a value or a failure, `fail` stops with a message, and the
-- type says so: `{Fail}`.
import Std (Fail)
import Std.Fail (fail, need, toResult)

type Move = | Left (steps: Nat) | Right (steps: Nat)

def Move.read (line: Text): {Fail} Move :=
  let (direction, rest) := need line.trim.uncons "expected a move, got nothing"
  let steps := rest.toNatOrFail
  if direction == 'L' then Left steps
  else if direction == 'R' then Right steps
  else fail "expected L or R, got '${line}'"

-- `map` takes a function that may fail, too; the first failure wins.
-- `toResult` is a handler: it turns the failure into an `Err`.
def parse (lines: List Text): Result (List Move) Text := toResult (() => lines.map Move.read)

test "all good" := parse ["L5", " R3"] == Ok [Left 5, Right 3]
test "bad direction" := parse ["L5", "X3"] == Err "expected L or R, got 'X3'"
test "bad number" := parse ["Lx"] == Err "expected a whole number, got 'x'"

-- An `if` with no `else`, on a line of its own, does its branch and carries
-- on. When the branch fails it can't carry on, so the line leaves the
-- function, and the lines below know the check passed: here that the column
-- is in range, which `getLt` needs as a proof.
def Row.at (tiles: List Char) (column: Nat): {Fail} Char :=
  if column >= tiles.length then fail "column ${column} is off the row"
  tiles.getLt column

test "in the row" := toResult (() => Row.at ['a', 'b'] 1) == Ok 'b'
test "off the row" := toResult (() => Row.at ['a', 'b'] 2) == Err "column 2 is off the row"

-- `let … else` takes a value apart with a pattern that may not match, and
-- says after `else` what happens when it doesn't: here, fail.
def Row.first (tiles: List Char): {Fail} Char :=
  let [tile, .._] := tiles else fail "the row is empty"
  tile

test "a first tile" := toResult (() => Row.first ['a', 'b']) == Ok 'a'
test "an empty row" := toResult (() => Row.first []) == Err "the row is empty"
