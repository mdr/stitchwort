# L-CONDITIONAL-ITEM: A list item appended conditionally

A hint: `..(if c then [x] else [])` as an item of a list literal, and `xs ++ (if c then [x] else [])` where `xs` is not itself a literal, are the guarded item `if c => x`, as in `[a, if c => x, b]`. The two spellings lower to the same term, so `lint --fix=conditional-item` keeps every hash; the exception is a `++` that is the left side of another `++`, where the list literal is elaborated without the list type: that fix is convertible, and a proof that rewrites with the `++` form is refused by the fix's trial. It leaves alone an `else` that isn't `[]`, a `then` of other than one item, an `if h: P` binder, and a `++` next to a list literal.

```sw broken
import Std (Bool, List, Nat)

def add (c: Bool) (xs: List Nat) (n: Nat): List Nat := xs ++ (if c then [n] else [])
```

```sw fixed
import Std (Bool, List, Nat)

def add (c: Bool) (xs: List Nat) (n: Nat): List Nat := [..xs, if c => n]
```
