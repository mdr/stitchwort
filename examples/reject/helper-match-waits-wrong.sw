-- expect-error: E-TYPE-MISMATCH
-- A call of a local helper that waits for the type of what the helper gives
-- (`examples/accept/helper-match-waits.sw`) is still refused where that
-- can't be the type expected (SW-7914).
import Std (Fail, Nat, Result, Text)

ability Ask where
  ask: () → {Ask} Nat

def wrong (): {Ask} Text :=
  let helper := (k: Nat) =>
    let r := Fail.toResult (() => if Ask.ask () > k then Fail.fail "more" else 3)
    match r with
      | Ok v => v
      | Err _ => 0
  helper 1
