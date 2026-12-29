-- SW-8955: `rewrite p, q` where the goal shows `p`'s left side nowhere, only
-- inside calls, one of which `q` is about: `p` is made after `q`, as in
-- `rewrite q, p`.

import Std (Nat)

def twice (n: Nat): Nat := n + n

def four (n: Nat): Nat := twice n * 2

def also (n: Nat): Nat := twice n + 3

theorem onlyInCalls ∀ (a b: Nat) (p: twice a = b) (q: four a = b + 1): four a + also a = b + 1 + (b + 3) := rewrite p, q

theorem threeRules ∀ (a b c: Nat)
    (p: twice a = b)
    (r: c = 1)
    (q: four a = b + 1):
    four a + also a + c = b + 1 + (b + 3) + 1 :=
  rewrite p, r, q

theorem inHypothesis ∀ (a b: Nat) (p: twice a = b) (q: four a = b + 1) (h: four a + also a = 7): b + 1 + (b + 3) = 7 :=
  rewrite p, q at h
