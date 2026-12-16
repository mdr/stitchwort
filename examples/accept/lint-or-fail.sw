-- expect-warning: L-OR-FAIL
-- A `match` whose value arm returns what it binds and whose other arm only
-- fails is `.orFail` (the lint `or-fail`, a hint): `Some x => x` with `None
-- => Fail.fail msg` on an `Option`, and `Ok x => x` with `Err e => Fail.fail
-- e` on a `Result` (`Result.orFail` fails with the error itself). The fix
-- writes the call after the subject, piped where the subject is a call. A
-- definition whose whole body is the `match` is left alone (see
-- `lint-or-fail-not-firing.sw`), so each one here follows a `let`.
import Std (Fail, List, Nat, Option, Result, Text)

def firstBig (xs: List Nat): {Fail} Nat :=
  let limit := 9
  match xs |> .find (n => n > limit) with
    | Some big => big
    | None => Fail.fail "no big number"

def named (o: Option Nat) (name: Text): {Fail} Nat :=
  let label := "missing ${name}"
  match o with
    | None => Fail.fail label
    | Some n => n

def head (xs: List Nat): {Fail} Nat :=
  let what := "empty " ++ "list"
  match xs.head with
    | Some n => n
    | None => Fail.fail what

def passOn (r: Result Nat Text): {Fail} Nat :=
  let rr := r
  match rr with
    | Ok n => n
    | Err e => Fail.fail e

def flipped (r: Result Nat Text): {Fail} Nat :=
  let rr := r
  match rr with
    | Err message => Fail.fail message
    | Ok n => n
