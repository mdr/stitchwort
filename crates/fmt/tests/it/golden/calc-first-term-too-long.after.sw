-- A `calc` joins the `:=` line only with its whole first expression on it.
theorem inLet ∀ (a b: Nat) (h: a = b): a = b :=
  let balanced: total a (e.minus factor other).terms = (e.minus factor other).constant :=
    calc total a (e.minus factor other).terms
      _ = a := Nat.addZero a
      _ = b := h
  balanced

theorem fits ∀ (a b: Nat) (h: a = b): a = b :=
  let short: a + 0 = b := calc a + 0
    _ = a := Nat.addZero a
    _ = b := h
  short

theorem top ∀ (a b: Nat) (h: a = b): a = b :=
  calc total a (e.minus factor other).terms (e.minus factor other).constant (e.minus factor other).terms
    _ = a := Nat.addZero a
    _ = b := h
