# L-SHADOW: A binder that hides a local of the same definition

A hint: a lambda parameter, a `match` or pattern binder, a comprehension variable or a `let` that hides another local of the same definition, `let n := n + 1` included, reads as one name for two things. Give the inner one its own name. A lambda parameter in a theorem's proof is exempt: it restates a program's function or a statement's variables, named as those are (D3815). So is a pattern's name that the matched expression uses, `match parse rest with | Some (x, rest) => …`: the new `rest` is what is left of the old. So is a name that is given back to what is made of its old value: by a bind whose value uses it, `let host <- checked host`, or by a parameter of a function given to a call whose receiver or earlier argument uses it, `(checked host).flatMap (host => …)`. A plain `let` is not exempt.

```sw broken
import Std (List, Nat)

def parameter (n: Nat): List Nat := [1, 2].map (n => n + 1)
```

```sw fixed
import Std (List, Nat)

def parameter (n: Nat): List Nat := [1, 2].map (k => k + 1)
```
