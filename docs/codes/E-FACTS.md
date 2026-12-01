# E-FACTS: `byFacts` left part of the goal open

`byFacts` closes the goal from the facts in scope and the terms listed in brackets, and here a part of it stays open; the error shows that part and the facts whose conclusions come nearest. It is also refused where nothing says what it should prove, or where the goal isn't a proposition. Pass the fact that gives the open part, as `byFacts [f]`, or prove that part another way.

```sw broken
theorem missing ∀ (a b c: Prop) (f: a → c) (y: b): c ∧ b := byFacts
```

```sw fixed
theorem found ∀ (a c: Prop) (f: a → c) (y: a): c := byFacts
```
