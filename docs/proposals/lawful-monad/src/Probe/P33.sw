namespace Probe.P33

import Std (List, Option)
import Probe.Monad (Monad, optionMonad, listMonad)

--| A generic traverse over a list, in any monad: recursion outside the callback.
def traverse [f: Type → Type] [a b: Type] (m: Monad f) (g: a → f b): List a → f (List b)
  | [] => m.pure []
  | [x, ..rest] => m.flatMap (g x) (y => m.flatMap (traverse m g rest) (ys => m.pure [y, ..ys]))

def half (n: Nat): Option Nat := if n % 2 == 0 then Some (n / 2) else None

test "traverse option" := traverse optionMonad half [2, 4, 6] == Some [1, 2, 3]
test "traverse option none" := traverse optionMonad half [2, 5, 6] == None
test "traverse list" := traverse listMonad (n => [n, n + 10]) [1, 2] == [[1, 2], [1, 12], [11, 2], [11, 12]]

--| Recursion inside the callback (the continuation calls back into the function).
def countdown [f: Type → Type] (m: Monad f) (step: Nat → f Nat): Nat → f Nat
  | 0 => m.pure 0
  | Succ n => m.flatMap (step n) (k => countdown m step n)

--| A dictionary is in `Type 1`, so it can't be stored in a list or an Option.
def dictionaries: List (Monad (a => Option a)) := [optionMonad]
