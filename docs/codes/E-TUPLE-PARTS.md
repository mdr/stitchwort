# E-TUPLE-PARTS: A tuple with more parts than the goal takes

A tuple proves a chain of `∃` and `∧` one part at a time, from the outside in, so the number of parts must be the length of the chain the goal takes. A three-part tuple against `p ∧ q` is refused, and the message lists the parts the goal has. Write as many parts as the goal takes, closing each one.

```sw broken
theorem t (p: Prop) (q: Prop) (r: Prop) (hp: p) (hq: q) (hr: r): p ∧ q := (hp, hq, hr)
```

```sw fixed
theorem t (p: Prop) (q: Prop) (hp: p) (hq: q): p ∧ q := (hp, hq)
```
