# E-MATCH-ROUNDS: A `match` whose goal keeps uncovering the scrutinee

While checking an arm, the goal is rewritten along the `match`'s equation so it can compute further. Here each rewrite uncovers another copy of the scrutinee, and after eight rounds the checker gives up. Prove a lemma about the definition that stops uncovering it, or rewrite along the equation by hand where it is needed.

```sw broken
import Std (Bool, Nat)

def spare (n: Nat): Bool := 10 < n

def chain (n k: Nat) (b: Bool): Bool := match b with
  | False => False
  | True =>
    match k with
      | 0 => True
      | Succ k => chain n k (spare n)

theorem many ∀ (n: Nat): chain n 20 (spare n) = spare n := match s: spare n with
  | True => byComputing
  | False => byComputing
```

```sw fixed
import Std (Bool, Nat)

def spare (n: Nat): Bool := 10 < n

def chain (n k: Nat) (b: Bool): Bool := match b with
  | False => False
  | True =>
    match k with
      | 0 => True
      | Succ k => chain n k (spare n)

theorem few ∀ (n: Nat): chain n 2 (spare n) = spare n := match s: spare n with
  | True => byComputing
  | False => byComputing
```
