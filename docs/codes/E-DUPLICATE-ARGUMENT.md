# E-DUPLICATE-ARGUMENT: A parameter given twice

Arguments fill parameters in the order they are written, a positional one taking the first free parameter, so a name that comes again has already been filled by position or by an earlier name. Give each parameter once, and pass the rest by position.

```sw broken
def place (x: Nat) (y: Nat): Nat := x * 10 + y

def twice: Nat := place 1 (x := 2)
```

```sw fixed
def place (x: Nat) (y: Nat): Nat := x * 10 + y

def twice: Nat := place 1 2
```
