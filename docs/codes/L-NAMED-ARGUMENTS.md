# L-NAMED-ARGUMENTS: A call passing several literals by position

A hint: a call passing two or more `Nat`, `Int` or `Bool` literals by position reads better with the callee's parameter names written, `Parse.repeat (atLeast := 1) (atMost := 3) p`. Calls of a helper whose body only builds a value from its parameters, such as `at 3 4` for a position, are left alone. `lint --fix=named-arguments` names each literal argument; the term is the same.  It stays quiet on the rows of a table: three or more calls of the same function as the arms of one `match` or the items of one list. A table is read by its columns, and a name on every cell of every row would bury them (SW-6839).

It also stays quiet when every literal goes to a parameter with a single-letter name and all of them have the same type (`Nat.xor 29 7`, `Nat.max 29 7`, `Nat.gcd 12 18`): such arguments are interchangeable and have no role to name (SW-5229, D4098). This holds for three or more such parameters too (`f 1 2 3` with `(a b c: Nat)`). It does not apply when one flagged parameter has a longer name (`(a: Nat) (high: Nat)`) or the types differ (`(a: Nat) (b: Int)`): those calls still get the hint.

```sw broken
import Std (Nat)

def crop (start finish: Nat): Nat := finish - start

def width: Nat := crop 1 3
```

```sw fixed
import Std (Nat)

def crop (start finish: Nat): Nat := finish - start

def width: Nat := crop (start := 1) (finish := 3)
```
