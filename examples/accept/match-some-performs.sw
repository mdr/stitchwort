-- `match some` and `matches` whose arms perform, in a definition with
-- abilities (SW-7914): the result that should be an `Option` or a `Bool` is
-- the computation's, `{Fail} Option Nat`.
namespace Probe
import Std (Bool, Fail, Nat, Option, Text)

def checked (n: Nat): {Fail} Nat := if n == 4 then Fail.fail "four" else n

def kept (found: Option Nat): {Fail} Option Nat := found |> match some | Some n => checked n

def small (found: Option Nat): {Fail} Bool := found |> matches | Some n => checked n < 3

test "kept" :=
  Fail.toResult (() => kept (Some 2)) == Ok (Some 2)
    ∧ Fail.toResult (() => kept (Some 4)) == Err "four"
    ∧ Fail.toResult (() => kept None) == Ok None

test "small" :=
  Fail.toResult (() => small (Some 2)) == Ok True
    ∧ Fail.toResult (() => small (Some 4)) == Err "four"
    ∧ Fail.toResult (() => small None) == Ok False
