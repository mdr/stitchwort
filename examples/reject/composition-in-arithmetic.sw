-- expect-error: E-TYPE-MISMATCH
-- `∘` binds tighter than `+`, so `1 + double ∘ succ` adds a function:
-- applying the composite needs brackets, `1 + (double ∘ succ) 2`.

def double (n: Nat): Nat := n * 2

def succ (n: Nat): Nat := n + 1

def sum: Nat := 1 + double ∘ succ
