# E-REWRITE-TARGET: `rewrite … at … then` without a local name after `at`

`rewrite p at t then u` rewrites the type of `t` and gives `t` that new type for the rest of the proof, so `t` has to be a local name; a call, a literal or any other term has no name to give, and the message says so at the term. Drop `then …` to use the rewritten term where it stands, or give it a name with `let` first.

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
