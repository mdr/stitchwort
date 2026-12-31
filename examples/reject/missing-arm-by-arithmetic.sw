-- expect-error: E-NONEXHAUSTIVE
-- A fact about an order may rule a case out, but not by computing alone, so
-- the arm has to be written. The error says so where `arithmetic` proves it.

def side (edge at: Nat): Nat := match at < edge with
  | True => 1
  | False => 2

theorem proved ∀ (edge at: Nat) (right: edge ≤ at): side edge at = 2 := match at < edge with | False => byComputing

-- Nothing says that the case can't happen, so a `?` is what to write.
theorem notProved ∀ (edge at: Nat) (near: edge ≤ at + 1): side edge at = 2 := match at < edge with
  | False => byComputing

def program (edge at: Nat) (right: edge ≤ at): Nat := match at < edge with | False => at - edge

-- One of the two cases.
def quarter (edge at other: Nat) (right: edge ≤ at): Nat := match at < edge, other < edge with | False, False => 4

-- On a variable, whose case a name takes the place of.
def least (item: Option Nat) (n: Nat) (small: n < 3) (large: 5 < n): Nat := match item with | None => 1

theorem uses ∀ (a b: Nat) (less: a < b): a ≤ b := arithmetic
