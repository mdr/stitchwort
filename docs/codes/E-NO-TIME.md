# E-NO-TIME: A time function that isn't derived

`f.time` is made on demand for a pure definition `f`: it takes `f`'s parameters and gives the number of calls `f` makes on them. It isn't made for a definition, or for one it calls, that takes a function as a parameter, builds a function, returns one, or performs abilities: the cost of a function depends on where it's called, and an effect's on its handler. Naming `f.time` for one is this error, and the label says which definition and why. Write a time function by hand for it, or keep the higher-order part out of the definition you measure.

```sw broken
import Std (Nat)

def twice (f: Nat → Nat) (n: Nat): Nat := f (f n)

theorem twiceTime: twice.time (k => k) 3 = 1 := byComputing
```

```sw fixed
import Std (Nat)

def double (n: Nat): Nat := n + n

theorem doubleTime: double.time 3 = 2 := byComputing
```
