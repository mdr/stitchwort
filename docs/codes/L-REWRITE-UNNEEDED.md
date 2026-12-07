# L-REWRITE-UNNEEDED: A `rewrite` step that does nothing

A warning: a `rewrite` step whose guard is already refined by the goal leaves the goal as it was, so the step can be dropped. `lint --fix=rewrite-unneeded` removes it; the statement is unchanged.

```sw broken
def clamp (limit n: Nat): Nat := match n with
  | n if n <= limit => n
  | _ => limit

theorem clampLe ∀ (limit n: Nat): clamp limit n <= limit := match n with
  | n if g: n <= limit => rewrite clamp.eq1 limit n g then arithmetic
  | n => rewrite clamp.eq2 limit n _ then arithmetic
```

```sw fixed
def clamp (limit n: Nat): Nat := match n with
  | n if n <= limit => n
  | _ => limit

theorem clampLe ∀ (limit n: Nat): clamp limit n <= limit := match n with
  | n if g: n <= limit => arithmetic
  | n => arithmetic
```
