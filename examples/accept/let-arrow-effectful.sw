-- `let p <- e` in a block that performs an ability: the rest of the block is
-- the function passed to `Option.flatMap` (or `map`, or `Result`'s), and
-- those take a function in any row, as `List.flatMap` does, so the rest may
-- perform what the block may. Here a tie is a `Fail`, while a missing value
-- stays a `None` (or an `Err`).

import Std (Option, Fail)

type Nap = { guard: Nat, minute: Nat }

-- The one element of a list, `None` for none, or a failure for a tie.
def theOnly (xs: List a) (message: Text): {Fail} Option a := match xs with
  | [] => None
  | [x] => Some x
  | _ => Fail.fail message

def guardsOf (naps: List Nap): List Nat := naps.map .guard

def minutesOf (naps: List Nap) (guard: Nat): List Nat := naps.filter (.guard == guard) |> .map .minute

-- Each step may fail, and the continuation after each arrow performs `Fail`.
def solve (naps: List Nap): {Fail} Option Nat :=
  let guard <- guardsOf naps |> .unique |> theOnly "guards tie"
  let minute <- minutesOf naps guard |> theOnly "minutes tie"
  Some (guard * minute)

-- The same with a `Result`, the error passing on.
def lookup (naps: List Nap) (guard: Nat): Result Nap Text := (naps.find (.guard == guard)).toResult "no guard ${guard}"

def checkedMinute (nap: Nap): {Fail} Result Nat Text :=
  if nap.minute < 60 then Ok nap.minute else Fail.fail "minute out of range"

def solveResult (naps: List Nap) (guard: Nat): {Fail} Result Nat Text :=
  let nap <- lookup naps guard
  let minute <- checkedMinute nap
  Ok (guard * minute)

-- The combinators called by hand take an effectful function too.
def doubledOrFail (x: Option Nat): {Fail} Option Nat := x.map (n => if n < 100 then n * 2 else Fail.fail "too big")

test "solve" := Fail.toResult (() => solve [{ guard = 10, minute = 24 }]) == Ok (Some 240)
test "solve, no naps" := Fail.toResult (() => solve []) == Ok None
test "solve, a tie fails" :=
  Fail.toResult (() => solve [{ guard = 10, minute = 24 }, { guard = 99, minute = 45 }]) == Err "guards tie"
test "solve, a later tie fails" :=
  Fail.toResult (() => solve [{ guard = 10, minute = 24 }, { guard = 10, minute = 25 }]) == Err "minutes tie"
test "solveResult" := Fail.toResult (() => solveResult [{ guard = 10, minute = 24 }] 10) == Ok (Ok 240)
test "solveResult, the error passes on" :=
  Fail.toResult (() => solveResult [{ guard = 10, minute = 24 }] 7) == Ok (Err "no guard 7")
test "solveResult, the continuation fails" :=
  Fail.toResult (() => solveResult [{ guard = 10, minute = 64 }] 10) == Err "minute out of range"
test "doubledOrFail" :=
  Fail.toResult (() => doubledOrFail (Some 4)) == Ok (Some 8)
    ∧ Fail.toResult (() => doubledOrFail (Some 400)) == Err "too big"
    ∧ Fail.toResult (() => doubledOrFail None) == Ok None
