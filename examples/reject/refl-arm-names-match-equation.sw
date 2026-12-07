-- expect-error: E-REFL
-- In the `False` arm the goal still holds `spare n`: `kept` computes only
-- once the `match` has replaced the test in `drop`, so the copy inside `kept`
-- appears after the replacement and is left as written. The error says the
-- `match`'s equation `isSpare` is what says what it is there (SW-3755).
import Std (Bool, Nat, Option)

def spare (n: Nat): Bool := 10 < n

def drop (n: Nat): Option Nat := if spare n then None else Some n

def kept (x: Option Nat): Bool := match x with
  | Some n => not (spare n)
  | None => True

theorem keptWrong ∀ (n: Nat): kept (drop n) = False := match isSpare: spare n with
  | True => byComputing
  | False => byComputing
