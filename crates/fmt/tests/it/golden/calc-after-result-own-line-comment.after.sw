-- An own-line comment before `:= calc` leaves the steps indented from
-- the `:=` line, as a comment ending the line before does (SW-5368).
theorem bad ∀ (a: Nat): a = a
  -- note
  := calc a
    _ = a

theorem indented ∀ (a: Nat): a = a
  -- note
  := calc a
    _ = a
