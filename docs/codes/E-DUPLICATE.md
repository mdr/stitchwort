# E-DUPLICATE: Name defined twice

Two declarations in one namespace have the same name, or a name the language defines itself is defined again. Rename one of them.

A handler with two clauses for one operation gets this too. One clause takes every argument the operation is given; to treat them differently, `match` inside it: `| ask x, k => match x with | 0 => k 1 | n => k n`.

```sw broken
def x: Nat := 1

def x: Nat := 2
```

```sw fixed
def x: Nat := 1

def y: Nat := 2
```
