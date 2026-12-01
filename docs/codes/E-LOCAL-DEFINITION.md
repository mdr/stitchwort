# E-LOCAL-DEFINITION: A local definition that can't be used here

Local definitions live inside a definition's, theorem's or test's body. They can't be used outside one, can't have a qualified name, can't take a name the compiler generates for the enclosing definition's equations (such as `eq2`), and can't be recursive and partial, which only a top-level definition may be. Define it at top level instead.

```sw broken
def collatz (n: Nat): {Partial} Nat :=
  def go: Nat → {Partial} Nat
    | Zero => 0
    | Succ k => go (Succ (Succ k))
  go n
```

```sw fixed
def go: Nat → {Partial} Nat
  | Zero => 0
  | Succ k => go (Succ (Succ k))

def collatz (n: Nat): {Partial} Nat := go n
```
