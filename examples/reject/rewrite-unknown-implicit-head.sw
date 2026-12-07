-- expect-error: E-REWRITE-RULE
-- A rule whose left side starts with its implicit `f` has no head to look
-- for; the note says to give `f`, not to write the explicit arguments.
theorem apply ∀ [f: Nat → Nat] (x: Nat) (h: f x = 0): f x = 0 := h

def double (n: Nat): Nat := n + n

theorem use ∀ (h0: double 3 = 0): double 3 + 1 = 1 := rewrite apply
