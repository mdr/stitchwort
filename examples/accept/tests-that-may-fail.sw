-- A test may call code that fails or gives up (D4044, D4045), with no
-- wrapper: if it fails, the test fails and shows the message. A test that
-- expects a failure compares `Fail.toResult` with `Err` (D4046).
import Std (Abort, Fail, List)

type Move = { steps: Nat, left: Bool }

def Move.parse (t: Text): {Fail} Move :=
  let (c, rest) := Fail.need t.uncons "expected a move like L3, got '${t}'"
  Fail.ensure (c == 'L' || c == 'R') "expected L or R, got '${t}'"
  { steps = rest.toNatOrFail, left = c == 'L' }

def Move.position (m: Move): Int := if m.left then -m.steps.toInt else m.steps.toInt

def first (moves: List Nat): {Abort} Nat := Abort.need moves.head

def countDown: Nat → {Partial} Nat
  | 0 => 0
  | n => 1 + countDown (n - 1)

test "a move parses" := (Move.parse "L3").position == -3
test "several moves" := ["L3", "R5"].map Move.parse |>.map .position == [-3, 5]
test "giving up is allowed too" := first [4, 2] == 4
test "with partial code" := countDown (Move.parse "R4").steps == 4
test "expecting a failure" := Fail.toResult (() => Move.parse "X3") == Err "expected L or R, got 'X3'"
