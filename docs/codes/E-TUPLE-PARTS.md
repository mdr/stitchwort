# E-TUPLE-PARTS: A tuple with the wrong number of parts

A tuple proves a chain of `∃` and `∧` one part at a time, from the outside in, so the number of parts must be the length of the chain the goal takes. A three-part tuple against `p ∧ q` is refused, and the message lists the parts the goal has. Write as many parts as the goal takes, closing each one.

A fact about every item of a list takes one proof for each item, in order, then `()`. There a tuple with too few proofs is refused too, and the message says how many there are and lists what each is to prove. Where those statements are long, `…` stands for what they all share.

```sw broken
theorem t (p: Prop) (q: Prop) (r: Prop) (hp: p) (hq: q) (hr: r): p ∧ q := (hp, hq, hr)
```

```sw fixed
theorem t (p: Prop) (q: Prop) (hp: p) (hq: q): p ∧ q := (hp, hq)
```
