import Std (Date, Int, Nat)

theorem alone ∀ (a b c: Int) (h: a ≤ b): (a - c).toNat ≤ (b - c).toNat := arithmetic

-- The same, after a `let` names a part of the goal. (Another `let` is no trouble.)
theorem besideLet ∀ (a b c: Int) (h: a ≤ b): (a - c).toNat ≤ (b - c).toNat :=
  let size := (b - c).toNat
  arithmetic

-- The same, with a comparison of two dates in scope.
theorem besideDates ∀ (a b c: Int) (h: a ≤ b) (x y: Date) (order: x ≤ y): (a - c).toNat ≤ (b - c).toNat := arithmetic

theorem besideDateFact ∀ (f: Date → Int) (x y z: Date)
    (h: f x ≤ f y)
    (order: x ≤ y):
    (f x - f z).toNat ≤ (f y - f z).toNat :=
  arithmetic
theorem withoutDates ∀ (f: Date → Int) (x y z: Date) (h: f x ≤ f y): (f x - f z).toNat ≤ (f y - f z).toNat := arithmetic
