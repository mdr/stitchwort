# E-NO-TIME: A time function that isn't derived

`f.time` is made on demand for a pure definition `f`, or one whose abilities can only fail (`{Fail}`, `{Abort}`, timed up to the first failure): it takes `f`'s parameters and gives the number of calls `f` makes on them. A function parameter `g` gets a cost parameter, `gTime`, for what a call of `g` costs. It isn't made for a definition, or for one it calls, that performs an ability that may resume (`{IO}`, `{State s}`), returns a function that takes a function, or calls a function it wasn't given as a parameter (one taken from data): the cost of such a function depends on where it's called, and an effect's on its handler. A definition whose body is a function (`def f: A → B := g ∘ h`) has `f.time` on the function's arguments too. Naming `f.time` for one is this error, and the label says which definition and why. Write a time function by hand for it, or keep that part out of the definition you measure.

`M.cost`, what an interface's method costs at an instance (`Ord.compare.cost`), is this error too where the instance is a parameter (`[auto ord: Ord k]`): its cost isn't known there. Take the cost as a parameter, `(compareTime: k → k → Nat)`, as std's lemmas do. It is also this error for an instance whose method's cost isn't a term the kernel can check.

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
