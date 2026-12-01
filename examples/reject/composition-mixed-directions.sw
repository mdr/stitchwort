-- expect-error: E-PARSE
-- `∘` composes right to left and `>>` left to right: one chain can't use
-- both without brackets, since either grouping could be meant.

def double (n: Nat): Nat := n * 2

def succ (n: Nat): Nat := n + 1

def mixed: Nat → Nat := double ∘ succ >> double
