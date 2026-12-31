-- A message's comparisons don't count for what a `rewrite`'s second try may take:
-- the two theorems take the same steps, and only the second's goal is one that the
-- first try's error has to compute (SW-8416).
import Std (List, Nat)

def burn (n: Nat): Nat := match n with
  | 0 => 0
  | Succ k => burn k

theorem burnZero ∀ (n: Nat): burn n = 0 := match n with
  | 0 => byComputing
  | Succ k => burnZero k

theorem lift ∀ (n a b: Nat) (same: a = b): burn n + a = b := rewrite burnZero n then arithmetic

-- The second try alone comes to `more`.
theorem easyGoal ∀ (x y: Nat) (xs ys: List Nat)
    (given: [x, ..xs].sum + y = [y, ..ys].sum + x):
    burn 0 + xs.sum = ys.sum :=
  rewrite List.sumCons, List.sumCons at given then
    let step: x + xs.sum + y = y + ys.sum + x := given
    let more: burn 20000 = 0 := byComputing
    let same: xs.sum = ys.sum := arithmetic
    lift 0 _ _ same

theorem computedGoal ∀ (x y: Nat) (xs ys: List Nat)
    (given: [x, ..xs].sum + y = [y, ..ys].sum + x):
    burn 20000 + xs.sum = ys.sum :=
  rewrite List.sumCons, List.sumCons at given then
    let step: x + xs.sum + y = y + ys.sum + x := given
    let more: burn 20000 = 0 := byComputing
    let same: xs.sum = ys.sum := arithmetic
    lift 20000 _ _ same
