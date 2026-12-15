-- SW-6997: splitting `xs` refines `hp`'s type to `p [i, ..r]`, which
-- mentions `i`, bound after `hp`. `cases` takes `h` apart into
-- `Succ k = i` and puts `Succ k` in place of `i` in every hypothesis that
-- mentions it, `hp` among them although it's bound before `i`; its copy,
-- `p [Succ k, ..r]`, is the goal.
import Std (List, Nat, Option)

def first (xs: List Nat): Option Nat := match xs with
  | [] => None
  | [i, .._] => Some i

def rest (xs: List Nat): List Nat := match xs with
  | [] => []
  | [_, ..r] => r

theorem refinedBefore ∀ (k: Nat) (xs: List Nat) (p: List Nat → Prop) (hp: p xs)
    (h: Some (k + 1) = first xs):
    p [k + 1, ..rest xs] :=
  match xs with | [i, ..r] => cases
