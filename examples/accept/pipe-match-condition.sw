-- A comparison in an arm of a piped `match` that is a condition, or a `Bool`
-- otherwise, is the `Bool` test in a definition with abilities as in one
-- without (SW-7914).
namespace Probe
import Std (Bool, Fail, Nat, Option, Text)

def plain (found: Option Nat): Nat :=
  if (found
    |> match
      | Some n => n < 3
      | None => 2 < 1) then
    1
  else 2

def performing (found: Option Nat): {Fail} Nat :=
  if (found
    |> match
      | Some n => n < 3
      | None => Fail.fail "none") then
    1
  else 2

def small (found: Option Nat): {Fail} Bool :=
  found
    |> match
      | Some n => n < 3
      | None => Fail.fail "none"

def named (found: Option Nat): {Fail} Nat :=
  if (found |> (n => (if n == None then Fail.fail "none" else 2 < 3))) then 1 else 2

test "a condition" :=
  plain (Some 2) == 1
    ∧ Fail.toResult (() => performing (Some 2)) == Ok 1
    ∧ Fail.toResult (() => performing (Some 5)) == Ok 2
    ∧ Fail.toResult (() => performing None) == Err "none"

test "a Bool" := Fail.toResult (() => small (Some 5)) == Ok False
