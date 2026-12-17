-- expect-error: E-REWRITE-NOTHING
-- In the `Succ` arm the goal is `pred2 (acc + Succ steps) 0 = x`, which
-- computes to `acc + steps = x`: the rule's left side, `acc + Succ steps`
-- (`Succ (acc + steps)`), is in the goal as shown but not in the goal as it
-- computes. The note says so and suggests a `calc` or `Eq.trans` chain.
import Std (Nat)

def pred2 (n m: Nat): Nat := match n + m with
  | 0 => 0
  | Succ k => k

def walk (steps: Nat): Nat → Nat → Nat
  | 0, acc => acc + steps
  | Succ _, acc => pred2 (acc + Succ steps) 0

theorem shifted ∀ (a b: Nat): a + Succ b = Succ a + b := byComputing

theorem viaWalk ∀ (f steps acc x: Nat) (h: acc + steps = x): walk steps f acc = x := match f with
  | 0 => h
  | Succ g => rewrite shifted acc steps, h
