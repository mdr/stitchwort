import Std (Date)

theorem later ∀ (first date: Date) (h: (first <= date) = True): first ≤ date ∧ first < date := ?
theorem wrong ∀ (first date: Date) (h: first ≤ date): first.days ≤ date.days := h
