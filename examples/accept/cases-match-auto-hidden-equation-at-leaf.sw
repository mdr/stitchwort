-- effectful-let-facts.md (c3) under `cases then t`: `t` is checked at the
-- root and again at each split. At the root the `[auto]` argument of `big`
-- can't be proved even with the hidden equation `xs.length = Succ _`
-- (`hb` says nothing about `pick b`); at each leaf, where `hb` reads
-- `2 ≤ n` or `3 ≤ n`, it needs that equation and is proved. What the
-- `match` learnt at the root doesn't carry over to the leaves, whose
-- hypotheses differ.
import Std (List)

def pick (b: Bool): Nat := match b with
  | True => 2
  | False => 3

def big (xs: List Nat) (n: Nat) [auto ok: 3 ≤ xs.length + n]: Nat := n

def keep (k n: Nat) (h: 1 ≤ n): 1 ≤ n := h

theorem leafNeeds ∀ (b: Bool) (xs: List Nat) (n: Nat) (hb: pick b ≤ n): 1 ≤ n :=
  cases then keep
    (match xs.length with
      | 0 => 0
      | Succ _ => big xs n)
    n
    arithmetic
