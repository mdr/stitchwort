# E-NO-TIME: A time function that isn't derived

`f.time` is made on demand for a pure definition `f`, or one whose abilities can only fail (`{Fail}`, `{Abort}`, timed up to the first failure): it takes `f`'s parameters and gives the number of calls `f` makes on them. A function parameter `g` gets a cost parameter, `gTime`, for what a call of `g` costs. It isn't made for a definition, or for one it calls, that performs an ability that may resume (`{IO}`, `{State s}`), returns a function it builds, or calls a function it wasn't given as a parameter (one taken from data): the cost of a returned function depends on where it's called, and an effect's on its handler. Naming `f.time` for one is this error, and the label says which definition and why. Write a time function by hand for it, or keep that part out of the definition you measure.

```sw broken
import Std (List, Nat)

def applyAll: List (Nat → Nat) → Nat → Nat
  | [], n => n
  | [f, ..rest], n => f (applyAll rest n)

theorem applyAllTime: applyAll.time [] 3 = 1 := byComputing
```

```sw fixed
import Std (Nat)

def double (n: Nat): Nat := n + n

theorem doubleTime: double.time 3 = 2 := byComputing
```
