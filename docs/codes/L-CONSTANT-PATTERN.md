# L-CONSTANT-PATTERN: A pattern's variable with the name of a constant

A hint: a lowercase name in a pattern always binds a new variable, also where a constant of that name is in scope. So `| Some limit =>` takes any value and calls it `limit`. To match only the constant's value, bind another name and compare. If any value is meant, give the variable its own name.

It is given in programs and tests, not in a theorem's proof, and only for a constant that is a value: not a function, a type or a proof. A record's field, `| { limit, .. } =>`, and a `let`'s or a lambda's pattern name the parts of a value, so they aren't reported. There is no fix: the comparison is another program.

```sw broken
import Std (Bool, Nat, Option)

def limit: Nat := 100

def atLimit (n: Option Nat): Bool := match n with
  | Some limit => True
  | _ => False
```

```sw fixed
import Std (Bool, Nat, Option)

def limit: Nat := 100

def atLimit (n: Option Nat): Bool := match n with
  | Some m if m == limit => True
  | _ => False
```
