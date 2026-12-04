-- expect-warning: L-OR-FAIL
-- A `match` whose value arm returns what it binds and whose other arm only
-- fails is `.orFail` (the lint `or-fail`, a hint): `Some x => x` with `None
-- => Fail.fail msg` on an `Option`, and `Ok x => x` with `Err e => Fail.fail
-- e` on a `Result` (`Result.orFail` fails with the error itself). The fix
-- writes the call after the subject, piped where the subject is a call.
import Std (Fail, List, Nat, Option, Result, Text)

def firstBig (xs: List Nat): {Fail} Nat := match xs |> .find (n => n > 9) with
  | Some big => big
  | None => Fail.fail "no big number"

def named (o: Option Nat) (name: Text): {Fail} Nat := match o with
  | None => Fail.fail "missing ${name}"
  | Some n => n

def head (xs: List Nat): {Fail} Nat := match xs.head with
  | Some n => n
  | None => Fail.fail ("empty " ++ "list")

def passOn (r: Result Nat Text): {Fail} Nat := match r with
  | Ok n => n
  | Err e => Fail.fail e

def flipped (r: Result Nat Text): {Fail} Nat := match r with
  | Err message => Fail.fail message
  | Ok n => n
