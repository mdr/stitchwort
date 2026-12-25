# W-REWRITE-UNCONFIRMED: A `rewrite` over a goal too large to compute

The goal is too large to read back once its calls compute, so the usual search couldn't check for copies of the rule's left side hidden inside calls. The `rewrite` rewrote where the rule's left side is shown, and the proof is checked in full; a copy left inside a call, or an unknown of the rule solved differently, shows up as an error in a later step. A left side that isn't shown is looked for inside the calls on the way to it, with the same warning, unless nothing with its head can be left. Make the large argument a variable and state a lemma for any value of it, so the full search can run. When the term after `then` fails, the warning isn't reported; the error carries this text as a note instead, since the unchecked copy may be the reason.

```sw broken
import Std (Nat, Option)

def step (n k: Nat): Nat := n * k + 1

def settle (x k: Nat): (rounds: Nat) → Option Nat
  | Zero => None
  | Succ more =>
    let next := step x k
    if next == x then Some x else settle next k more

def limit: Nat := 1000

theorem rewriteAtLimit ∀ (x k y: Nat)
    (settles: settle x k limit = Some y)
    (q: Option Nat → Prop) (h: q (Some y)):
    q (settle x k limit) :=
  rewrite settles then h
```

```sw fixed
import Std (Nat, Option)

def step (n k: Nat): Nat := n * k + 1

def settle (x k: Nat): (rounds: Nat) → Option Nat
  | Zero => None
  | Succ more =>
    let next := step x k
    if next == x then Some x else settle next k more

theorem rewriteAtLimit ∀ (x k rounds y: Nat)
    (settles: settle x k rounds = Some y)
    (q: Option Nat → Prop) (h: q (Some y)):
    q (settle x k rounds) :=
  rewrite settles then h
```
