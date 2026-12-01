# E-REFL: byComputing sides don't compute to the same value

`byComputing` proves an equation by evaluating both sides. The two sides evaluate to different values here, so the statement is false, or needs a real proof.

```sw broken
theorem t: 1 + 1 = 3 := byComputing
```

```sw fixed
theorem t: 1 + 1 = 2 := byComputing
```
