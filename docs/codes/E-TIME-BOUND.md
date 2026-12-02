# E-TIME-BOUND: A declared time without the statement that proves it

`@[time "f"]` on a theorem `∀ … => T ≤ g …` makes `g` the time function of `f`, `f.time`, for a definition whose time can't be derived because it computes with a quotient (a `Map`'s operations: the runtime holds one of the map's trees, and which one isn't a function of the map). The theorem must state exactly that `T`, the time derived from `f`'s body, is at most `g` on `f`'s parameters and cost parameters; for a body that lifts a function over a quotient, `T` is that function's time on a representative `r`, under `same: q = Quot.mk r`, for every `r`. The label shows the statement wanted. It is also this error if `f` has a time already, or the theorem isn't where `f` is declared (its namespace, or its file in the library), so the time is in scope wherever `f` is.

```sw broken
import Std (Nat)

def double (n: Nat): Nat := n + n

def doubleTime (n: Nat): Nat := n + n + 2

@[time "double"]
theorem doubleBound ∀ (n: Nat): double n ≤ doubleTime n := arithmetic
```

```sw fixed
import Std (Nat)

def double (n: Nat): Nat := n + n

def doubleTime (n: Nat): Nat := n + n + 2

@[time "double"]
theorem doubleBound ∀ (n: Nat): 1 + 1 ≤ doubleTime n := arithmetic
```
