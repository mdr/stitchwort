-- expect-warning: W-UNREACHABLE
-- An arm whose case an equation of numbers rules out warns too: with
-- `h: xs.length = n`, `h` is `Succ (List.length rest) = 0` in the case
-- `Zero, [_, ..rest]` and `0 = Succ (List.length rest)` in `Succ _, []`, so
-- both arms can be deleted (`impossible-cases-numbers.sw` leaves them out).

import Std (List, Nat, Void)

theorem lengthFirst ∀ (n: Nat) (xs: List Nat) (h: xs.length = n): List.length xs = n := match n, xs with
  | Zero, [] => byComputing
  | Zero, [_, .._] => (Nat.succNotZero _ h).impossible
  | Succ _, [] => (Nat.zeroNotSucc _ h).impossible
  | Succ _, [_, .._] => h

-- One scrutinee, against a number literal.
theorem emptyOfLengthZero ∀ (xs: List Nat) (h: xs.length = 0): xs = [] := match xs with
  | [] => byComputing
  | [_, .._] => (Nat.succNotZero _ h).impossible

-- `()` already says the case can't happen: no warning.
theorem emptyOfLengthZeroAbsurd ∀ (xs: List Nat) (h: xs.length = 0): xs = [] := match xs, h with
  | [], _ => byComputing
  | [_, .._], ()

-- Equal constructors on both sides are taken apart (`Succ a = Succ b` is
-- `a = b`) until two differ: `[_]` has length `1`, so `h` is `1 = 3`, which
-- is `0 = 2` once a `Succ` is peeled from each, and so on; the last arm's
-- `h` is `Succ (Succ (Succ (Succ (List.length rest)))) = 3`. All three arms
-- can be deleted, as `[]`'s was.
theorem lengthThreeArm ∀ (xs: List Nat) (h: xs.length = 3): List.length xs = 3 := match xs with
  | [a, b, c] => h
  | [] | [_] | [_, _] | [_, _, _, _, .._] => Void.impossible (arithmetic [h])
