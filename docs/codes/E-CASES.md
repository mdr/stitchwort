# E-CASES: `cases` couldn't close every case

`cases` splits what it can split and asks the term after `then` to close each case; here a case is left open, and the error names the splits that reached it and that case's own hypotheses. Add the argument or hypothesis that closes it, state a claim that holds in every case, or write `(cases: P)` so it knows what to prove.

```sw broken
import Std (Bool, Nat)

theorem atMostTwo (a: Bool) (n: Nat) (h: (a ∧ Nat.leq n 3) = True): n <= 2 := cases
```

```sw fixed
import Std (Bool, Nat)

theorem atMostThree (a: Bool) (n: Nat) (h: (a ∧ Nat.leq n 3) = True): n <= 3 := cases
```

## Notes under the error

Beside the hypotheses and the goal, the error says what `cases` left unused, one note each:

- **A fact that waits for a value `cases` doesn't split**: "`sorted: Sorted xs` waits for `xs`, a `List`, which `cases` doesn't split here: split it with `match xs with …`". `cases` splits what a goal or fact is stuck on, but not a list (that would be induction).
- **A rule**: "`step: ∀ (n: Nat) => …` is a rule `cases` doesn't apply: `cases then byFacts`". `cases` uses a hypothesis `P → Q` once its premise holds in a case, but doesn't instantiate a `∀` or chain implications; `byFacts` does.
- **An `∃` goal**: "the goal is an `∃`, and `cases` doesn't choose a witness: give it as `(witness, cases)`".
- **An `↔` goal**: `cases` proves each direction as an implication, and the error names the direction that failed ("this is in proving the → direction of the goal …") and shows its premise as "the premise of the → direction".
- **A fact `cases` took from another** is shown with where it came from: `held.right` for the right side of the `∧` `held`, and `held (opened; its witness is `m✝`)` for an `∃` hypothesis opened, whose witness `cases` names `m✝`.

```sw broken
import Std (Nat)

theorem hasFive (n: Nat) (h: n = 5): ∃ (m: Nat) => m = 5 := cases
```

```sw fixed
import Std (Nat)

theorem hasFive (n: Nat) (h: n = 5): ∃ (m: Nat) => m = 5 := (5, cases)
```
