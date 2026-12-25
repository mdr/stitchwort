-- A `_` in what a named `match` is on is what the goal has there: the one
-- call of the goal that fits says what it stands for.
import Std (Nat, Option, List)

--| The first of `rows` that is `n`, looked for from one end or the other.
def look (rows: List Nat) (fromLeft: Bool) (n: Nat): Option Nat :=
  if fromLeft then rows.find (row => row == n) else rows.reverse.find (row => row == n)

def pick (rows: List Nat) (n: Nat): Nat := match look rows True n with
  | None => 0
  | Some row =>
    match look rows False row with
      | None => 0
      | Some _ => 0

theorem pickIsZero ∀ (rows: List Nat) (n: Nat): pick rows n = 0 := match first: look rows _ n with
  | None => byComputing
  | Some row =>
    match second: look rows _ row with
      | None => byComputing
      | Some _ => byComputing

-- The equation is about the call, with the `_` filled in.
theorem equation ∀ (rows: List Nat) (n: Nat): (look rows True n).isSome = True ∨ look rows True n = None :=
  match found: look rows _ n with
    | None => Inr byComputing
    | Some _ => Inl byComputing

-- More than one `_`, with no variable beside them.
theorem several ∀ (rows: List Nat) (n: Nat): pick rows (n + 1) = 0 := match first: look _ True _ with
  | None => byComputing
  | Some row =>
    match second: look _ _ row with
      | None => byComputing
      | Some _ => byComputing

-- The same call twice is one call.
theorem twice ∀ (rows: List Nat) (n: Nat): (look rows False n).isSome = (look rows False n).isSome :=
  match found: look rows _ n with
    | None => byComputing
    | Some _ => byComputing
