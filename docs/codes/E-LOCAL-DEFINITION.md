# E-LOCAL-DEFINITION: A local definition that can't be used here

Local definitions live inside a definition's, theorem's or test's body. They can't be used outside one, can't take a name the compiler generates for the enclosing definition's equations (such as `eq2`), and can't be recursive and partial, which only a top-level definition may be. Define it at top level instead.

"The local definition … is needed before it is finished": the type of a `match` with a name (`match found: …`) mentions it, and that type can only mention finished definitions. Write the local definition at top level, with what it uses of the code around it as parameters.

A qualified local name, `def Shape.fitsHere …`, is a local method, found by dot notation on a `Shape` in the lines below it; its qualifier must name a type (`def Geometry.big` with no type `Geometry` is this error). For a plain helper, give it a short name.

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
