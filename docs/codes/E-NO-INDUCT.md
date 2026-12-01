# E-NO-INDUCT: `match induct` on a function with no `induct`

`match induct (f …)` needs `f.induct`, which is made only for a recursive definition whose equations can be stated and proved. A function that doesn't call itself, or whose body has no `if` or `match` at the top, has none, and the note gives the reason. Prove the goal by hand, as the definition recurses.

```sw broken
import Std (Nat)

def double (n: Nat): Nat := n + n

theorem doubleGe (n: Nat): double n ≥ n :=
  match induct (double n) with
    | eq1 n => arithmetic
```

```sw fixed
import Std (Nat)

def double (n: Nat): Nat := n + n

theorem doubleGe (n: Nat): double n ≥ n := arithmetic
```
