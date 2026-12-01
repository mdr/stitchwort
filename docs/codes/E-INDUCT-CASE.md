# E-INDUCT-CASE: An alternative that isn't one of the function's `induct` cases

`match induct (f …)` needs one alternative for each case of `f.induct`, named for the case. This error says an alternative's name is no case of the function (the note lists the cases), or that one case has two alternatives. Name the alternatives after the cases the function's equations generate.

```sw broken
import Std (Nat)

def down: Nat → Nat
  | Zero => Zero
  | Succ m => down m

theorem downLe (n: Nat): down n ≤ n :=
  match induct (down n) with
    | eq1 => arithmetic
    | eq3 => arithmetic
```

```sw fixed
import Std (Nat)

def down: Nat → Nat
  | Zero => Zero
  | Succ m => down m

theorem downLe (n: Nat): down n ≤ n :=
  match induct (down n) with
    | eq1 => arithmetic
    | eq2 m ih => arithmetic
```
