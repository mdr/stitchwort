-- expect-error: E-REFL
-- SW-5243: `q` is about `four a`, which the goal shows and `p` would open. It
-- is found, so the error is about the goal the rules leave, not about `q`.
def twice (n: Nat): Nat := n + n

def four (n: Nat): Nat := twice n * 2

theorem wrong ∀ (a b: Nat) (p: twice a = b) (q: four a = b + 1): twice a + four a = b + b := rewrite p, q
