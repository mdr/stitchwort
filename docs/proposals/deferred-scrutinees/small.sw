-- The two decisions of `sum`, small: `small b` is tested only once `half a`
-- is `Some`.
import Std (Nat, Option)

def half (n: Nat): Option Nat := if n % 2 == 0 then Some (n / 2) else None

def small (n: Nat): Option Nat := if n < 10 then Some n else None

def sum (a b: Nat): Option Nat :=
  let Some x := half a else None
  let Some y := small b else None
  Some (x + y)

theorem byCases ∀ (a b total: Nat) (got: sum a b = Some total): total < a + 10 := cases

theorem byCasesWrong ∀ (a b total: Nat) (got: sum a b = Some total): total < a + 9 := cases

theorem namedNested ∀ (a b total: Nat) (got: sum a b = Some total): total < a + 10 := match h: half a with
  | Some x =>
    match s: small b with
      | Some y => ?

theorem namedAtOnce ∀ (a b total: Nat) (got: sum a b = Some total): total < a + 10 := match h: half a, s: small b with
  | Some x, Some y => ?
  | Some x, None => ?
  | None, _ => ?
