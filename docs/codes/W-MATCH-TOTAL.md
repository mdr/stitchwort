# W-MATCH-TOTAL: A `match some` whose added arm is never reached

The arms of a `match some` or `matches` cover every value, so the `None` (or `False`) arm the parser adds for the rest never matches anything. Leave out `some` and write a `match`, or `map` where the `match some` turned a total function into one returning an `Option`.

```sw broken
import Std (List, Nat)

type Scan = | Corrupted (illegal: Nat) | Incomplete (missing: Nat)

def values (scans: List Scan): List Nat := scans.filterMap (match some
  | Corrupted n => n
  | Incomplete n => n)
```

```sw fixed
import Std (List, Nat)

type Scan = | Corrupted (illegal: Nat) | Incomplete (missing: Nat)

def values (scans: List Scan): List Nat := scans.map (match
  | Corrupted n => n
  | Incomplete n => n)
```
