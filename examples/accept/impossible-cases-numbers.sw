-- A case no arm covers is fine when a hypothesis equates a number that is
-- `Zero` with one that is `Succ`, once the scrutinees are known: here
-- `xs.length` computes to `Succ (List.length rest)` for `[_, ..rest]`, so
-- `h` is `Succ … = 0` in `Zero, [_, .._]` and `0 = Succ …` in `Succ _, []`.
-- Either side of the equation, and either scrutinee first (SW-5506).

import Std (List)

theorem lengthFirst ∀ (n: Nat) (xs: List Nat) (h: xs.length = n): List.length xs = n := match n, xs with
  | Zero, [] => byComputing
  | Succ _, [_, .._] => h

theorem countFirst ∀ (n: Nat) (xs: List Nat) (h: n = xs.length): List.length xs = n := match n, xs with
  | Zero, [] => byComputing
  | Succ _, [_, .._] => h.flipped

theorem listFirst ∀ (n: Nat) (xs: List Nat) (h: xs.length = n): List.length xs = n := match xs, n with
  | [], Zero => byComputing
  | [_, .._], Succ _ => h

-- One scrutinee, against a number literal.
theorem emptyOfLengthZero ∀ (xs: List Nat) (h: xs.length = 0): xs = [] := match xs with | [] => byComputing

-- The function needn't be recursive.
def size: List Nat -> Nat
  | [] => 0
  | [_, .._] => 1

theorem emptyOfSizeZero ∀ (xs: List Nat) (h: size xs = 0): xs = [] := match xs with | [] => byComputing

-- A program as well as a proof.
def first (xs: List Nat) (n: Nat) (h: xs.length = Succ n): Nat := match xs with | [x, .._] => x
