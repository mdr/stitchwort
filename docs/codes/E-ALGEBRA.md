# E-ALGEBRA: `algebra` couldn't prove the goal

`algebra` proves an equation between `Nat`s or `Int`s by checking that both sides are the same polynomial, so its goal has to be such an equation. The goal is refused when it is an inequality or of another type, when a hypothesis in brackets isn't an equation of the goal's type, and when part of the goal's arithmetic is still unknown. Write the claim as `a = b`, give each hypothesis as an equation, and put a coefficient before its hypothesis, `algebra [2 * h]`.

```sw broken
theorem le (a: Nat) (b: Nat): a ≤ a + b := algebra
```

```sw fixed
theorem expand (a: Nat) (b: Nat): a * (b + 1) = a * b + a := algebra
```
