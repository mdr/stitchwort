# W-REDUNDANT: An arm that is never chosen

A warning: an earlier arm already matches every value this one matches, so it can never run. Remove it or put it before the arm that hides it. The `else` of a `let p := e else x` whose pattern matches every value is the same: it can never happen, so remove `else x`.

```sw broken
def f: Nat → Nat
  | _ => 1
  | 0 => 2
```

```sw fixed
def f: Nat → Nat
  | 0 => 2
  | _ => 1
```
