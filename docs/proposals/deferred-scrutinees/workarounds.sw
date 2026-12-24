-- What an author can write today for two decisions the program makes one
-- after the other, besides nesting.
import Std (Nat, Option)

def half (n: Nat): Option Nat := if n % 2 == 0 then Some (n / 2) else None

def small (n: Nat): Option Nat := if n < 10 then Some n else None

def sum (a b: Nat): Option Nat :=
  let Some x := half a else None
  let Some y := small b else None
  Some (x + y)

theorem positive ∀ (a b total: Nat) (got: sum a b = Some total): 0 < total + 1 := cases

-- One `match`, both named: every case is written, and the second equation
-- is rewritten into `got` by hand.
theorem atOnceNamed ∀ (a b total: Nat) (got: sum a b = Some total): 0 < total + 1 := match h: half a, s: small b with
  | Some x, Some y => arithmetic
  | Some x, None => rewrite s at got then cases
  | None, _ => cases

-- The second expression first: it is the one not found.
theorem reversed ∀ (a b total: Nat) (got: sum a b = Some total): 0 < total + 1 := match small b, half a with
  | Some y, Some x => arithmetic

-- `cases then`: the splits are `cases`' own, the arm's proof is the author's.
theorem bounded ∀ (a b total: Nat) (got: sum a b = Some total): total < a + 10 := cases then arithmetic
