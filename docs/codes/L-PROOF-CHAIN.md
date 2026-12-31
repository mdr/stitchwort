# L-PROOF-CHAIN: An equality chained by nested `trans`

A hint: an equality proved by nesting `trans` steps reads better as a `calc` block, where each step's reason has its own line. The editor's quick fix, and `stitchwort lint --fix=proof-chain`, write the `calc`: the terms between the steps are the ones the checker found. It isn't offered where no proof says one of them (two `byComputing` in a row), or where a comment stands between the proofs.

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
