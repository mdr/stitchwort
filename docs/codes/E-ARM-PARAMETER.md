# E-ARM-PARAMETER: An arm matches a parameter named before the colon

A definition's arms match only the arguments after the colon, and this arm has a pattern where one of the parameters the header names should be. Move that parameter after the colon so an arm can match it, or leave the parameter named and match on it inside the body with `match`.

```sw broken
def pick (w: Nat): Nat → Nat
  | Zero, y => y
  | Succ _, y => w
```

```sw fixed
def pick: Nat → Nat → Nat
  | Zero, y => y
  | Succ n, y => n + y
```
