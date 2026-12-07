# W-REWRITE-NO-RULES: A listed function that gave no rules

A function in `rewrite repeatedly`'s list gives no rules, because every arm is an unguarded constructor pattern, so a call on a constructor already computes and an arm equation would only be matched against that result. The warning comes only when other listed rules did give some; a list that gives none at all is `E-REWRITE-NO-RULES`. Take the function out and close with `byComputing`, or list one of its arm equations, `f.eq1`.

```sw broken
import Std (List, Nat)

def len (xs: List Nat): Nat := match xs with
  | [] => 0
  | [_, ..rest] => len rest + 1

theorem a ∀ (xs: List Nat): xs ++ [] = xs := rewrite repeatedly [len, List.appendNil]
```

```sw fixed
import Std (List, Nat)

def len (xs: List Nat): Nat := match xs with
  | [] => 0
  | [_, ..rest] => len rest + 1

theorem a ∀ (xs: List Nat): xs ++ [] = xs := rewrite repeatedly [List.appendNil]
```
