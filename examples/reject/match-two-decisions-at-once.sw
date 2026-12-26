-- expect-error: E-NONEXHAUSTIVE
-- expect-warning: W-MATCH-NOT-FOUND
-- A `match` on several expressions looks for all of them before deciding
-- any. `small b` is in `got` only once `half a` is known to be `Some`: until
-- then it is inside an arm of `sum`'s first decision, where the search
-- doesn't look. So the one `match` refines `got` for `half a` only, and the
-- warning says to nest the two, as `nested` does (SW-7751). A `match` that
-- names them in the order they are decided is made nested by itself (SW-8587,
-- examples/accept/match-found-once-earlier-known.sw); this one doesn't.
import Std (Nat, Option)

def half (n: Nat): Option Nat := if n % 2 == 0 then Some (n / 2) else None

def small (n: Nat): Option Nat := if n < 10 then Some n else None

def sum (a b: Nat): Option Nat :=
  let Some x := half a else None
  let Some y := small b else None
  Some (x + y)

theorem nested ∀ (a b total: Nat) (got: sum a b = Some total): 0 < total + 1 := match h: half a with
  | Some x =>
    match s: small b with
      | Some y => arithmetic

theorem byCases ∀ (a b total: Nat) (got: sum a b = Some total): 0 < total + 1 := cases

-- The missing `None, Some _` is a case `got` rules out, once `small b` is
-- found: the error says so, and doesn't offer to add it (SW-7839).
theorem atOnce ∀ (a b total: Nat) (got: sum a b = Some total): 0 < total + 1 := match small b, half a with
  | Some y, Some x => arithmetic

-- Both expressions are in the goal, and the cases are really missing: the
-- error is the plain one, with the arms to add.
theorem allFound ∀ (a b: Nat): (half a, small b) = (half a, small b) := match half a, small b with
  | Some x, Some y => byComputing
