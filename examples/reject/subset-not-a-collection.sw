-- expect-error: E-TYPE-MISMATCH
-- Each side of `⊆` is something `∈` accepts: a list, a set, a map or a bag.
theorem sub ∀ (n: Nat) (xs: List Nat): n ⊆ xs := ?
