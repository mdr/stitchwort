-- expect-error: E-UNKNOWN-FIELD
-- A dot call on a function looks in `Function` (D3859), which has no
-- `flipped`: `h` is a proof for every `n`, and `.flipped` belongs to what it
-- proves for one `n`, so the note says to apply it first, `(h n).flipped`.

theorem flippedEverywhere ∀ (h: ∀ (n: Nat) => n + 0 = n): 3 = 3 + 0 := h.flipped
