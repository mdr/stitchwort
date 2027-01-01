# W-PATTERN-PROOF-WORD: `byComputing` is a variable in a pattern

In a pattern, a name that isn't a constructor's is a new variable, and matches anything. `byComputing` is no exception: `match same with | byComputing => …` doesn't take the equation `same` apart, it gives it a second name. So the arm has nothing that it didn't have before the `match`. The warning doesn't stop the program from being accepted.

To use an equation between two values built by constructors, such as `(a, b) = (c, d)`, leave it in scope and write `cases`, which knows that the parts are equal then. To put one side of an equation for the other, write `rewrite same`. Where a variable is meant, give it another name, or write `_`.

```sw broken
import Std (Nat)

theorem firstSame ∀ (a b c d: Nat) (same: (a, b) = (c, d)): a = c :=
  match same with
    | byComputing => cases
```

```sw fixed
import Std (Nat)

theorem firstSame ∀ (a b c d: Nat) (same: (a, b) = (c, d)): a = c := cases
```
