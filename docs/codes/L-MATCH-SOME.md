# L-MATCH-SOME: A lambda that is `match some`

A warning: a lambda that only matches on its parameters, whose matching results are `Some e` and whose last alternative is `_ => None`, is `match some | p => e`. The same goes for a definition's own arms of that shape, and for a body that is only such a `match` on a parameter. `lint --fix=match-some` writes the clause form, which is the same term, so no hash moves.

```sw broken
import Std (List, Nat, Option)

type Scan = | Corrupted (illegal: Nat) | Fine

def illegals (scans: List Scan): List Nat := scans.filterMap (scan =>
  match scan with
    | Corrupted illegal => Some illegal
    | _ => None)
```

```sw fixed
import Std (List, Nat, Option)

type Scan = | Corrupted (illegal: Nat) | Fine

def illegals (scans: List Scan): List Nat := scans.filterMap (match some | Corrupted illegal => illegal)
```
