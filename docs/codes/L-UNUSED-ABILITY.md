# L-UNUSED-ABILITY: An ability the row declares and the body never performs

A hint: a function's row names an ability that nothing in its body performs, neither an operation of it nor a call whose row has it, by the ability checker's own record of the body. A function the body returns performs its abilities where it is called, not here: `def f (n: Nat): {Fail} (Nat → {Fail} Nat) := x => Fail.fail "no"` gets the hint for the first `{Fail}`. Callers then have to handle an effect that never happens. `lint --fix=unused-ability` drops it from the row. Callers and proofs may need the row changed too, where they read an ability's type off it (`Throw ApiError`). A row ending in a variable, `main`, an instance's methods and `Partial` are left alone. So is a function whose body only runs a computation it was given, `def withClock (c: () → {Fail} Nat) (): {Fail, Clock} Nat := c ()`: the wider row is what it is for.

```sw broken
import Std (Fail, Nat)

def next (n: Nat): {Fail} Nat := n + 1
```

```sw fixed
import Std (Fail, Nat)

def next (n: Nat): Nat := n + 1
```
