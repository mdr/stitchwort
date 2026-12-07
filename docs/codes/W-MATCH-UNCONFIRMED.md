# W-MATCH-UNCONFIRMED: A `match` refined a term too large to compute

The goal or a hypothesis that holds the `match`'s expression is too large to read back once its calls compute, so the usual search couldn't run. The `match` refined the goal and hypotheses as they are written, without checking for copies of its expression hidden inside calls; the proof itself is checked in full, and a copy would show up as an error in an arm. Make the large argument a variable and state a lemma for any value of it, so the term stays neutral and the full search can run.

```sw broken
import Std (Nat, Option)

def step (n k: Nat): Nat := n * k + 1

def settle (x k: Nat): (rounds: Nat) → Option Nat
  | Zero => None
  | Succ more =>
    let next := step x k
    if next == x then Some x else settle next k more

def limit: Nat := 1000

theorem matchAtLimit ∀ (x k: Nat)
    (solved: (settle x k limit |> .map (n => n + 1)) = (settle x k limit |> .map (n => n + 1))):
    x = x :=
  match found: settle x k limit with
    | None => byComputing
    | Some y => byComputing
```

```sw fixed
import Std (Nat, Option)

def step (n k: Nat): Nat := n * k + 1

def settle (x k: Nat): (rounds: Nat) → Option Nat
  | Zero => None
  | Succ more =>
    let next := step x k
    if next == x then Some x else settle next k more

theorem matchAtLimit ∀ (x k rounds: Nat)
    (solved: (settle x k rounds |> .map (n => n + 1)) = (settle x k rounds |> .map (n => n + 1))):
    x = x :=
  match found: settle x k rounds with
    | None => byComputing
    | Some y => byComputing
```
