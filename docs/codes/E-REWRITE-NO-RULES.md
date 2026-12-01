# E-REWRITE-NO-RULES: Nothing for `rewrite repeatedly` to rewrite with

`rewrite repeatedly [f]` asks for the equations a definition's name stands for, `f.eq1`, `f.eq2`, …. A definition whose every arm is an unguarded constructor pattern computes at once on a constructor, so no arm equations are generated, and asking for it alone is reported at its name rather than left as an empty rule list. Leave it out of the list: a call on a constructor is already its value.

```sw broken
def f (n: Nat): Nat := match n with
  | Zero => 0
  | Succ m => m

theorem bad ∀ (n: Nat): f n = f n := rewrite repeatedly [f]
```

```sw fixed
def f (n: Nat): Nat := match n with
  | Zero => 0
  | Succ m => m

theorem good ∀ (n: Nat): f n = f n := byComputing
```
