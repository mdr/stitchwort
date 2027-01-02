# E-REWRITE-PREMISE: A rule that matched but whose premise nothing proves

A rule may have premises: `Nat.addSubCancel` needs `x ≤ n`. A premise written as `_`, or left off the end, is proved by a hypothesis in scope of exactly its type, or else by `arithmetic` or by computing it (`[x, ..xs] ≠ []`); when none of them does, the rule can't be used even though its left side matched. The message names the premise and the facts in scope, which inside a function argument are only what the congruence lemma gives about the variable. Prove the premise and write it in the rule, or state the step another way.

```sw broken
import Std (Nat)

theorem bad (n: Nat) (m: Nat): n + (m - n) = m :=
  rewrite Nat.addSubCancel
```

```sw fixed
import Std (Nat)

theorem good (n: Nat) (m: Nat) (h: n ≤ m): n + (m - n) = m :=
  rewrite Nat.addSubCancel
```
