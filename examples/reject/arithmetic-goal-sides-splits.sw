-- expect-error: E-ARITHMETIC
-- Which of ten numbers are in order, pair by pair: each of the 32 answers is a
-- side of five comparisons, more than `arithmetic` takes by cases. It says so,
-- and shows no values, which a side it left out would allow (SW-8588).
theorem combos5 ∀ (a b c d e f g h i j: Nat):
    (b ≤ a ∧ d ≤ c ∧ f ≤ e ∧ h ≤ g ∧ j ≤ i)
      ∨ (b ≤ a ∧ d ≤ c ∧ f ≤ e ∧ h ≤ g ∧ i < j)
      ∨ (b ≤ a ∧ d ≤ c ∧ f ≤ e ∧ g < h ∧ j ≤ i)
      ∨ (b ≤ a ∧ d ≤ c ∧ f ≤ e ∧ g < h ∧ i < j)
      ∨ (b ≤ a ∧ d ≤ c ∧ e < f ∧ h ≤ g ∧ j ≤ i)
      ∨ (b ≤ a ∧ d ≤ c ∧ e < f ∧ h ≤ g ∧ i < j)
      ∨ (b ≤ a ∧ d ≤ c ∧ e < f ∧ g < h ∧ j ≤ i)
      ∨ (b ≤ a ∧ d ≤ c ∧ e < f ∧ g < h ∧ i < j)
      ∨ (b ≤ a ∧ c < d ∧ f ≤ e ∧ h ≤ g ∧ j ≤ i)
      ∨ (b ≤ a ∧ c < d ∧ f ≤ e ∧ h ≤ g ∧ i < j)
      ∨ (b ≤ a ∧ c < d ∧ f ≤ e ∧ g < h ∧ j ≤ i)
      ∨ (b ≤ a ∧ c < d ∧ f ≤ e ∧ g < h ∧ i < j)
      ∨ (b ≤ a ∧ c < d ∧ e < f ∧ h ≤ g ∧ j ≤ i)
      ∨ (b ≤ a ∧ c < d ∧ e < f ∧ h ≤ g ∧ i < j)
      ∨ (b ≤ a ∧ c < d ∧ e < f ∧ g < h ∧ j ≤ i)
      ∨ (b ≤ a ∧ c < d ∧ e < f ∧ g < h ∧ i < j)
      ∨ (a < b ∧ d ≤ c ∧ f ≤ e ∧ h ≤ g ∧ j ≤ i)
      ∨ (a < b ∧ d ≤ c ∧ f ≤ e ∧ h ≤ g ∧ i < j)
      ∨ (a < b ∧ d ≤ c ∧ f ≤ e ∧ g < h ∧ j ≤ i)
      ∨ (a < b ∧ d ≤ c ∧ f ≤ e ∧ g < h ∧ i < j)
      ∨ (a < b ∧ d ≤ c ∧ e < f ∧ h ≤ g ∧ j ≤ i)
      ∨ (a < b ∧ d ≤ c ∧ e < f ∧ h ≤ g ∧ i < j)
      ∨ (a < b ∧ d ≤ c ∧ e < f ∧ g < h ∧ j ≤ i)
      ∨ (a < b ∧ d ≤ c ∧ e < f ∧ g < h ∧ i < j)
      ∨ (a < b ∧ c < d ∧ f ≤ e ∧ h ≤ g ∧ j ≤ i)
      ∨ (a < b ∧ c < d ∧ f ≤ e ∧ h ≤ g ∧ i < j)
      ∨ (a < b ∧ c < d ∧ f ≤ e ∧ g < h ∧ j ≤ i)
      ∨ (a < b ∧ c < d ∧ f ≤ e ∧ g < h ∧ i < j)
      ∨ (a < b ∧ c < d ∧ e < f ∧ h ≤ g ∧ j ≤ i)
      ∨ (a < b ∧ c < d ∧ e < f ∧ h ≤ g ∧ i < j)
      ∨ (a < b ∧ c < d ∧ e < f ∧ g < h ∧ j ≤ i)
      ∨ (a < b ∧ c < d ∧ e < f ∧ g < h ∧ i < j) :=
  arithmetic
