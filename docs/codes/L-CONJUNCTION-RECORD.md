# L-CONJUNCTION-RECORD: A theorem that joins or takes apart many facts

A hint: a theorem concluding four or more facts joined by `∧`, or a proof taking such a conjunction apart three or more fields deep (`found.right.right.left`), is better as a proposition record with a name for each fact. Then each part is named where it is proved and where it is used. There is no fix: the record, its type and its field names are the author's (docs/proving-guide.md, "Writing statements").  When the chain is taken from a parameter whose type is a named definition, or from a call of a theorem, a second note names that definition: it is the one to make a proposition record, since the place that takes the facts apart can't change what they are (SW-6839).

```sw broken
theorem four ∀ (a b c d: Prop) (ha: a) (hb: b) (hc: c) (hd: d): a ∧ b ∧ c ∧ d := (ha, hb, hc, hd)
```

```sw fixed
type FourFacts (a b c d: Prop): Prop = { first: a, second: b, third: c, fourth: d }

theorem four ∀ (a b c d: Prop) (ha: a) (hb: b) (hc: c) (hd: d): FourFacts a b c d :=
  { first = ha, second = hb, third = hc, fourth = hd }
```
