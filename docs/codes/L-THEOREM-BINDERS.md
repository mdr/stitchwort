# L-THEOREM-BINDERS: A theorem's `∀` variables written after the colon

A warning: a theorem's leading `∀` variables belong before the colon, `theorem t ∀ (n: Nat): P`, not `theorem t: ∀ (n: Nat) => P`. `lint --fix=theorem-binders` moves them there; the statement is unchanged, so a definition's hash without proofs stays the same.

```sw broken
import Std (Nat)

theorem addZero: ∀ (n: Nat) => n + 0 = n
  | Zero => byComputing
  | Succ k => byComputing
```

```sw fixed
import Std (Nat)

theorem addZero ∀ (n: Nat): n + 0 = n := match n with
  | Zero => byComputing
  | Succ k => byComputing
```
