# W-MATCH-UNCONFIRMED: A `match` refined a term too large to compute

The goal or a hypothesis that holds the `match`'s expression is too large to read back once its calls compute, so the usual search couldn't run. The `match` refined the goal and hypotheses as they are written, without checking for copies of its expression hidden inside calls; the proof itself is checked in full, and a copy would show up as an error in an arm. A `match` whose expression isn't shown gives the same warning, and leaves every arm the goal unchanged. There is no warning where no copy can be left, as beside a call that is about other variables than the expression is. Make the large argument a variable and state a lemma for any value of it, so the term stays neutral and the full search can run.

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

A `match` whose expression the goal doesn't show warns where something too large to compute might hide a copy: `digest token` is about `token`, as `isBig token` is. Every arm has the goal unchanged. Such a `match` does nothing for the goal, so leave it out, or bind the large call's value first.

```sw broken
import Std (Bool, List, Nat)

def mixing: (rounds: Nat) → (n: Nat) → Nat
  | Zero, n => n
  | Succ rounds, n => mixing rounds ((n * 31 + n / 7) % 65536)

def digest (token: Nat): Nat := mixing 64 token

def isBig (n: Nat): Bool := 100 < n

theorem maybeHidden ∀ (token: Nat) (rows: List Nat) (small: ∀ (b: Bool) => (if b then 1 else 0) < 2):
    (if rows.contains (digest token) then 1 else 0) < 2 :=
  match isBig token with
    | True => small (rows.contains (digest token))
    | False => small (rows.contains (digest token))
```

```sw fixed
import Std (Bool, List, Nat)

def mixing: (rounds: Nat) → (n: Nat) → Nat
  | Zero, n => n
  | Succ rounds, n => mixing rounds ((n * 31 + n / 7) % 65536)

def digest (token: Nat): Nat := mixing 64 token

theorem maybeHidden ∀ (token: Nat) (rows: List Nat) (small: ∀ (b: Bool) => (if b then 1 else 0) < 2):
    (if rows.contains (digest token) then 1 else 0) < 2 :=
  small (rows.contains (digest token))
```
