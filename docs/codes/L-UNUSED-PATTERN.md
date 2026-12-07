# L-UNUSED-PATTERN: A name a pattern binds that nothing uses

A hint: a name a pattern binds, in a match arm, a lambda, a `let`, a comprehension generator or a record pattern, that the arm's guard or body never mentions is written `_`. `lint --fix=unused-pattern` writes it; a tuple pattern without the unused projection is a different term, so hashes may move through the edited declaration. Names starting with `_`, constructors, plain parameters and anything in a theorem's proof are left alone.

```sw broken
import Std (Nat, Option)

def arm (o: Option Nat): Nat := match o with
  | Some x => 0
  | None => 1
```

```sw fixed
import Std (Nat, Option)

def arm (o: Option Nat): Nat := match o with
  | Some _ => 0
  | None => 1
```
