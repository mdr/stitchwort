# L-SHADOW: A binder that hides a local of the same definition

A hint: a lambda parameter, a `match` or pattern binder, a comprehension variable or a `let` that hides another local of the same definition, `let n := n + 1` included, reads as one name for two things. Give the inner one its own name. A lambda parameter in a theorem's proof is exempt: it restates a program's function or a statement's variables, named as those are (D3815).

```sw broken
import Std (List, Nat)

def parameter (n: Nat): List Nat := [1, 2].map (n => n + 1)
```

```sw fixed
import Std (List, Nat)

def parameter (n: Nat): List Nat := [1, 2].map (k => k + 1)
```
