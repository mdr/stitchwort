# L-PROOF-CHAIN: An equality chained by nested `trans`

A hint: an equality proved by nesting `trans` steps reads better as a `calc` block, where each step's reason has its own line. There is no fix: how to group the steps is the author's choice.

```sw broken
import Std (Eq)

theorem nested ∀ (a b c d: Nat) (ab: a = b) (bc: b = c) (cd: c = d): a = d := Eq.trans ab (Eq.trans bc cd)
```

```sw fixed
import Std (Eq)

theorem nested ∀ (a b c d: Nat) (ab: a = b) (bc: b = c) (cd: c = d): a = d := calc a
  _ = b := ab
  _ = c := bc
  _ = d := cd
```
