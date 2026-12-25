-- expect-error: E-PARSE
-- A `)` left off an import over several lines is one error, which shows
-- where the list opened. The abilities it would have brought aren't told
-- as unknown, in a row or a handler: what uses them waits for the import.
-- A mistake that has nothing to do with it is still told.
import Std (
  Fail,
  List,
  State

def first (xs: List Text): {Fail} Text := Fail.fail "none"

def second (xs: List Text): {State Nat, Fail} Text := first xs

def third (): Text :=
  handle first [] with
    | Fail.fail why, k => why

def fourth (n: Nat): Text := n
