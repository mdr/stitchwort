# E-CASES-BUDGET: `cases` went over its budget

`cases` makes a case for each constructor of each value it splits, and stops at 64 cases (256 on its second try), at a step limit, or when a case is too large to write out. Split fewer values at once, split in pieces with `match`, or add the facts that let it close cases without splitting.

Where the steps ran out, the error says what most of them went on (the term after `then`, the splits, or reading the goal and the facts) and in which case they ran out. For `cases then t` with a `cases` inside `t`, it first shows the part that one left open. That part is often one that can't be proved, and then no larger budget would help.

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
