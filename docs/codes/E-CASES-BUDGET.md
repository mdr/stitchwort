# E-CASES-BUDGET: `cases` went over its budget

`cases` makes a case for each constructor of each value it splits, and stops at 64 cases (256 on its second try), at a step limit, or when a case is too large to write out. Split fewer values at once, split in pieces with `match`, or add the facts that let it close cases without splitting.

```sw broken
type Digit = | D0 | D1 | D2 | D3 | D4 | D5 | D6 | D7 | D8 | D9

def first (a b: Digit): Digit := a

theorem firstIgnores ∀ (a b: Digit): first a b = first b a := cases a, b then byComputing
```

```sw fixed
type Digit = | D0 | D1 | D2 | D3 | D4 | D5 | D6 | D7 | D8 | D9

def first (a b: Digit): Digit := a

theorem firstOfOne ∀ (a: Digit): first a a = a := cases a then byComputing
```
