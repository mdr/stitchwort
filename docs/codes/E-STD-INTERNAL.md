# E-STD-INTERNAL: A name internal to the standard library

The constructors of `Effect.Effects` and the definitions that take a row apart (`Effect.rowOp`, `Effect.CompIn`, `Effect.doneIn`, …) can be named only in the library, so that a program can treat an effect-row parameter as opaque and can't build, inspect, compare or branch on one. A program may name the type `Effect.Effects` and pass a row parameter on, but not take it apart. Write the code so the row stays a parameter.

```sw broken
import Std (Effect)

def operationsOf [e: Effect.Effects] (f: Nat → {e} Nat): Type := Effect.rowOp e
```

```sw fixed
import Std (Effect)

def operationsOf [e: Effect.Effects] (f: Nat → {e} Nat): Nat → {e} Nat := f
```
