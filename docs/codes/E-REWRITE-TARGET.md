# E-REWRITE-TARGET: `rewrite … at … then` without a local name after `at`

`rewrite p at t then u` rewrites the type of `t` and gives `t` that new type for the rest of the proof, so `t` has to be a local name; a call, a literal or any other term has no name to give, and the message says so at the term. Drop `then …` to use the rewritten term where it stands, or give it a name with `let` first: for a part of a hypothesis, `let right := rewrite e at h.right`, and then `right`.

```sw broken
import Std (Nat)

theorem bad (n: Nat) (m: Nat) (e: n = m) (k: Nat): m + Succ k = Succ (m + k) :=
  rewrite e at Nat.addSucc n k then Nat.addSucc m k
```

```sw fixed
import Std (Nat)

theorem good (n: Nat) (m: Nat) (e: n = m) (k: Nat): m + Succ k = Succ (m + k) :=
  rewrite e at Nat.addSucc n k
```

`at` after a rule is also the keyword for rewriting a hypothesis, so a lemma's argument called `at` can't be written there directly: `rewrite step start at leaving then …` reads `at` as the keyword and `leaving` as the hypothesis to rewrite, which need not be a name at all. Bracket the rule and the words after `at` together instead, so that the `at` is inside the brackets where it is an ordinary name, or rename the argument.

```sw broken
import Std (Nat)

theorem step (start at leaving: Nat):
    (start + at) + leaving = start + (at + leaving) :=
  Nat.addAssoc start at leaving

theorem bad (start at: Nat): (start + at) + 0 = start + (at + 0) :=
  rewrite step start at leaving then byComputing
```

```sw fixed
import Std (Nat)

theorem step (start at leaving: Nat):
    (start + at) + leaving = start + (at + leaving) :=
  Nat.addAssoc start at leaving

theorem good (start at: Nat): (start + at) + 0 = start + (at + 0) :=
  rewrite (step start at 0)
```
