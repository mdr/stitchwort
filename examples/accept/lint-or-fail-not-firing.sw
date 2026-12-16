-- The lint `or-fail` stays quiet where the `match` is not what `.orFail`
-- does: another value arm, another failing arm, a guard, a `Result` that
-- fails with a message of its own (`Result.orFail` fails with the error), a
-- `Fail.fail` that is not the library's, or the arms the same in the other
-- order but different.
import Std (Fail, Nat, Option, Result, Text)

def plusOne (o: Option Nat): {Fail} Nat := match o with
  | Some n => n + 1
  | None => Fail.fail "missing"

def fallback (o: Option Nat): Nat := match o with
  | Some n => n
  | None => 0

def logged (o: Option Nat): {Fail} Nat := match o with
  | Some n => n
  | None => Fail.fail "missing" + 1

def guarded (o: Option Nat): {Fail} Nat := match o with
  | Some n if n > 2 => n
  | _ => Fail.fail "too small"

def anyArm (o: Option Nat): {Fail} Nat := match o with
  | Some n => n
  | _ => Fail.fail "missing"

def ownMessage (r: Result Nat Text): {Fail} Nat := match r with
  | Ok n => n
  | Err _ => Fail.fail "bad"

def prefixed (r: Result Nat Text): {Fail} Nat := match r with
  | Ok n => n
  | Err e => Fail.fail ("bad: " ++ e)

def wrongWay (o: Option Nat): {Fail} Nat := match o with
  | Some _ => 7
  | None => Fail.fail "missing"

def two (a b: Option Nat): {Fail} Nat := match a, b with
  | Some n, _ => n
  | None, _ => Fail.fail "missing"

-- A definition whose whole body is the `match` is left alone, though
-- `.orFail` would say it: that rewrite drops the definition's equations
-- (`firstBig.eq.true`, …), which proofs rewrite with. After a `let`, the
-- same `match` is reported (`lint-or-fail.sw`).
def firstBig (xs: List Nat): {Fail} Nat := match xs |> .find (n => n > 9) with
  | Some big => big
  | None => Fail.fail "no big number"

def passOn (r: Result Nat Text): {Fail} Nat := match r with
  | Ok n => n
  | Err e => Fail.fail e
