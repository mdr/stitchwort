# L-METHOD-SECTION: A lambda that only calls methods on its parameter

A hint: a lambda `x => x.f.g args`, written as a lambda (not the one a list comprehension lowers to), whose `x` is used nowhere else, has no written type, and whose body starts with a dot chain on it, is the method section `.f.g args`. The elaborator makes this the function itself, so the two are convertible and hashes may move through the edited declarations. `lint --fix=method-section` writes the section, bracketed where it takes arguments or an operator and is itself an argument.

Not where `x.f` performs less than the code around it. In a program of `{Sql Shop, Fail}`, with a `view` that is `{Fail}`, `rows.map .view` is a loop in `{Fail}` that is moved into the program's row as a whole, and `rows.map (row => row.view)` is a loop in the program's row, which the laws about loops fit (`Sql.Steps.map`). Both give the same answers, but they are different terms, and a proof about one doesn't fit the other.

```sw broken
import Std (List, Nat, Text)

type Person = { name: Text, age: Nat }

def names (people: List Person): List Text := people.map (p => p.name)
```

```sw fixed
import Std (List, Nat, Text)

type Person = { name: Text, age: Nat }

def names (people: List Person): List Text := people.map .name
```
