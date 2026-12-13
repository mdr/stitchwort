# L-NAMED-ARGUMENTS: A call passing several literals by position

A hint: a call passing two or more `Nat`, `Int` or `Bool` literals by position reads better with the callee's parameter names written, `Parse.repeat (atLeast := 1) (atMost := 3) p`. Calls of a helper whose body only builds a value from its parameters, such as `at 3 4` for a position, are left alone. `lint --fix=named-arguments` names each literal argument; the term is the same.  It stays quiet on the rows of a table: three or more calls of the same function as the arms of one `match` or the items of one list. A table is read by its columns, and a name on every cell of every row would bury them (SW-6839).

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
