-- `Fail.require`: a check that fails with a message and leaves the lines
-- after it the proof that it passed. `countdown`'s recursive call is on a
-- smaller measure because the check's proof, of `rounds != 0`, is in scope.

import Std (Fail, Nat)

def countdown (rounds acc: Nat): {Fail} Nat
    decreasing rounds
:=
  let { proof = _positive } := Fail.require (rounds != 0) "ran out of rounds"
  match rounds with
    | 1 => acc
    | _ => countdown (rounds - 1) (acc + 1)

test "counts down" := Fail.toResult (() => countdown (rounds := 3) (acc := 0)) == Ok 2
test "no rounds" := Fail.toResult (() => countdown (rounds := 0) (acc := 0)) == Err "ran out of rounds"
