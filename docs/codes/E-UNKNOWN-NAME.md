# E-UNKNOWN-NAME: Name not in scope

A name was used that isn't defined, imported or bound by a pattern or parameter at that point. Check the spelling, define the name, or import it (`check --fix` adds a missing `import` when the name is in the library). For a dotted name whose first part is known, such as `List.lenght`, the error is [E-UNKNOWN-FIELD](E-UNKNOWN-FIELD.md).

```sw broken
def x: Nat := y
```

```sw fixed
def y: Nat := 1

def x: Nat := y
```
