# W-MATCH-NOT-FOUND: A named `match` that didn't find its expression in the goal

A `match h: e` generalises the goal and hypotheses that hold `e`, but its search compares what terms compute to, and it found no occurrence of `e` there. Every arm then has the goal unchanged. Write the expression as the goal shows it, `rewrite` the goal into that form first, or bind the expression with a `let` before the `match`.

A `match` over a proof (`e`'s type is a proposition) isn't warned about: splitting the proof is what the `match` is for, and a proof is never expected in the goal.

A `match` on several expressions looks for all of them before deciding any. If the program tests the second only after the first came out one way, the second is inside an arm of the first decision and appears in a hypothesis only once the first is decided, so it isn't found. When another of the `match`'s expressions was found, a note says to nest the two: `match` on the first alone, and on the second inside its arm.

```sw broken
import Std (Nat)

def double (n: Nat): Nat := n + n

theorem notFound ∀ (n: Nat): double n = n + n := match h: n * 2 with
  | Zero => byComputing
  | Succ k => byComputing
```

```sw fixed
import Std (Nat)

def double (n: Nat): Nat := n + n

theorem notFound ∀ (n: Nat): double n = n + n := match h: n + n with
  | Zero => byComputing
  | Succ k => byComputing
```
