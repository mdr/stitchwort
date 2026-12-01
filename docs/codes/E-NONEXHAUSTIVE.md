# E-NONEXHAUSTIVE: Missing pattern-match case

A `match` or a definition by cases doesn't cover every constructor. The message lists the missing cases as arms you can paste, and `check --fix` adds them with `?` as the body.

```sw broken
type Shape = | Circle (radius: Nat) | Rect (width: Nat) (height: Nat) | Dot

def Shape.area: Shape → Nat
  | Circle radius => 3 * radius * radius
  | Rect width height => width * height
```

```sw fixed
type Shape = | Circle (radius: Nat) | Rect (width: Nat) (height: Nat) | Dot

def Shape.area: Shape → Nat
  | Circle radius => 3 * radius * radius
  | Rect width height => width * height
  | Dot => 0
```
