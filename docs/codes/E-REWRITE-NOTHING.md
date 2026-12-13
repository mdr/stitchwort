# E-REWRITE-NOTHING: `rewrite` found nothing to replace

The rule's left side isn't in the goal as it computes, so nothing was rewritten; the message shows what it looked for. The goal may already hold by computing, or an earlier rule may have replaced what this one would have — then the part after `then` proves the goal as it stands, and the message says to drop the `rewrite`. A rewrite can't reach a variable the goal itself binds without introducing it first (`y => rewrite …`), since `J` can't go under a binder.

```sw broken
import Std (Nat)

theorem bad (n: Nat) (m: Nat): n + 0 = n :=
  rewrite Nat.addComm m n
```

```sw fixed
theorem good (n: Nat): n + 0 = n := byComputing
```

`at` after a rule is also the keyword for rewriting a hypothesis, so a lemma's argument called `at` can't be written there directly: `rewrite step start at n` reads `at` as the keyword and `n` as the hypothesis to rewrite, so the rule is looked for in `n`'s type and finds nothing. Bracket the rule and the words after `at` together instead, so that they are inside the brackets where `at` is an ordinary argument, or rename the argument.

```sw broken
import Std (Nat)

theorem step ∀ (start at k: Nat): (start + at) + k = start + (at + k) :=
  Nat.addAssoc start at k

theorem bad ∀ (start at n: Nat): (start + at) + n = start + (at + n) :=
  rewrite step start at n
```

```sw fixed
import Std (Nat)

theorem step ∀ (start at k: Nat): (start + at) + k = start + (at + k) :=
  Nat.addAssoc start at k

theorem good ∀ (start at n: Nat): (start + at) + n = start + (at + n) :=
  rewrite (step start at n)
```
