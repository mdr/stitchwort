-- expect-error: E-UNKNOWN-NAME
-- A misspelt lemma in a theorem body, with a function near its name too:
-- the proof wants a lemma, so the theorem is suggested.

theorem sizeLe ∀ (a b: Nat) (h: a ≤ b): a ≤ b := h

def sizeUp (n: Nat): Nat := n + 1

theorem check ∀ (a b: Nat) (h: a ≤ b): a ≤ b := sizeLw a b h
