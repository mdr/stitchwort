type W (a: Type) = | MkW (x: a)
theorem bad ∀ (p q: W (0 = 0)): p = q := byComputing
