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
