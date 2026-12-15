-- SW-6995: splitting `xs` rewrites `hp`'s type to `p [z, ..rest]`, which
-- mentions `z`, bound after `hp`. `byFacts` may put `n` in place of `z`
-- only if nothing but facts depends on `z`; `hp` does, and the goal
-- mentions `hp`, so it puts `z` in place of `n` instead and `hq` closes the
-- goal. Before, only hypotheses bound after `z` were looked at, so `z` was
-- replaced and the goal became ill-typed (`E-TYPE-MISMATCH` on `byFacts`).
import Std (List, Nat)

def first (xs: List Nat): Nat := match xs with
  | [] => 0
  | [x, .._] => x

theorem refinedFact ∀ (p: List Nat → Prop) (pr: ∀ (ys: List Nat) => p ys → Nat → Prop)
    (hq: ∀ (n: Nat) (ys: List Nat) (h: p [n, ..ys]) => pr [n, ..ys] h n) (xs: List Nat) (hp: p xs)
    (k: xs ≠ []):
    pr xs hp (first xs) :=
  match xs with
    | [] => cases
    | [z, ..rest] =>
      let f: ∀ (n: Nat) (e: n = z) => pr [z, ..rest] hp n := byFacts
      f z byComputing
