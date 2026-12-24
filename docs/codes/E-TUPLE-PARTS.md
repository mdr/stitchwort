# E-TUPLE-PARTS: A tuple with more or fewer parts than the goal takes

A tuple proves a chain of `∃` and `∧` one part at a time, from the outside in, so the number of parts must be the length of the chain the goal takes. A three-part tuple against `p ∧ q` is refused, and the message lists the parts the goal has. Write as many parts as the goal takes, closing each one.

Fewer parts are refused where the tuple ends with `()` and the goal says something of each item of a list, as `List.All p [a, b]` does: it takes a proof for each item, then the `()`. So a proof that was left out is reported as a count, not as the wrong type of a later part. Elsewhere the last part of a shorter tuple stands for the rest of the chain.

```sw broken
theorem t (p: Prop) (q: Prop) (r: Prop) (hp: p) (hq: q) (hr: r): p ∧ q := (hp, hq, hr)
```

```sw fixed
theorem t (p: Prop) (q: Prop) (hp: p) (hq: q): p ∧ q := (hp, hq)
```
