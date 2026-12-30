-- Rewriting with a `decreasing` definition's `unfold` leaves its generated step
-- applied to the definition: the goal, a hypothesis and a fact show its body,
-- which can be pasted back (SW-4276).
import Std (Nat)

def half (n: Nat): Nat
    decreasing n
:=
  if h: n < 2 then 0 else half (n - 2) + 1

theorem inGoal ∀ (n: Nat): half n = 0 := rewrite half.unfold n then ?

theorem inHypothesis ∀ (n: Nat) (h: half n = 5): n = 0 := rewrite half.unfold n at h then ?

theorem inFact ∀ (n: Nat): half n + 1 = 0 :=
  let e := half.unfold n
  ?

def shrink (a b: Nat): Nat
    decreasing b
:=
  match b with
    | 0 => a
    | Succ k => shrink (a + k) (k / 2)

-- A body that starts with a `match` can't be shown before it is split; the
-- step stays, and what the goal computes to says the arm.
theorem beforeSplit ∀ (a b: Nat): shrink a b = 0 := rewrite shrink.unfold a b then ?

theorem inArm ∀ (a k: Nat): shrink a (Succ k) = 0 := rewrite shrink.unfold a (Succ k) then ?
