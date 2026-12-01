# E-DEF-EQUALS: `=` where a definition's body needs `:=`

A definition's body follows `:=`, and `=` is equality, so `def f (x: Nat): Nat = x` either has its body unread or has its type read as an equation. Write `:=` to start the body.

```sw broken
def double (n: Nat): Nat = n + n
```

```sw fixed
def double (n: Nat): Nat := n + n
```
