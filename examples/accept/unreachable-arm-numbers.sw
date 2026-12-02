-- expect-warning: W-UNREACHABLE
-- An arm whose case an equation of numbers rules out warns too: with
-- `h: xs.length = n`, `h` is `Succ (List.length rest) = 0` in the case
-- `Zero, [_, ..rest]` and `0 = Succ (List.length rest)` in `Succ _, []`, so
-- both arms can be deleted (`impossible-cases-numbers.sw` leaves them out).

import Std (List, Nat)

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
