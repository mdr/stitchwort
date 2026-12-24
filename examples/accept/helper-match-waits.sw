-- A local helper with no written type gives a number whose type nothing has
-- said yet (`v`, which is the literal `3`). A call of it waits for that type
-- where the helper performs, as where it doesn't, and so does a sum with a
-- name bound to the call (SW-7914).
namespace Probe
import Std (Fail, Nat, Option, Result)

ability Ask where
  ask: () → {Ask} Nat

def once (): {Ask} Nat :=
  let helper := (k: Nat) =>
    let r := Fail.toResult (() => if Ask.ask () > k then Fail.fail "more" else 3)
    match r with
      | Ok v => v
      | Err _ => 0
  helper 1

def named (): {Ask} Nat :=
  let helper := (k: Nat) =>
    let r := Fail.toResult (() => if Ask.ask () > k then Fail.fail "more" else 3)
    match r with
      | Ok v => v
      | Err _ => 0
  let got := helper 5
  got + helper (Ask.ask ())

def plain (): Nat :=
  let helper := (k: Nat) =>
    let r := Fail.toResult (() => if 2 > k then Fail.fail "more" else 3)
    match r with
      | Ok v => v
      | Err _ => 0
  let got := helper 1
  got + 1

def two (body: () → {Ask, e} a): {e} a :=
  handle body () with
    | return x => x
    | ask (), k => k 2

test "waits" := two once == 0 ∧ two named == 6 ∧ plain () == 1
