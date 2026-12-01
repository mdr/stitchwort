# E-DEFAULT-POSITIONAL: A positional argument after a parameter with a default was left out

A parameter with a default is given by name only, so a positional argument after all of the parameters, in a call that leaves such a parameter out, could mean either the default or the result applied to it. Give the parameter by name, `(factor := 2)`, or bracket the call to apply its result: `(scaler 5) 3`.

```sw broken
def scaler (base: Nat) (factor: Nat := 1): Nat → Nat := x => base * factor + x

def scaled: Nat := scaler 5 3
```

```sw fixed
def scaler (base: Nat) (factor: Nat := 1): Nat → Nat := x => base * factor + x

def scaled: Nat := (scaler 5) 3
```
