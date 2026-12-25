-- `byFacts` reads `¬(e = True)`, which the `else` of `if h: e` has, as `e =
-- False`, and `¬(e = False)` as `e = True`, where a rule asks for it
-- (SW-8291).

theorem elseArm ∀ (p: Nat → Bool) (q: Nat → Prop) (n: Nat)
    (no: ∀ (m: Nat) => p m = False → q m) (yes: ∀ (m: Nat) => p m = True → q m):
    q n :=
  if h: p n then byFacts else byFacts

theorem notFalse ∀ (p: Nat → Bool) (q: Nat → Prop) (n: Nat) (yes: ∀ (m: Nat) => p m = True → q m)
    (h: ¬(p n = False)):
    q n :=
  byFacts

theorem asked ∀ (p: Nat → Bool) (n: Nat) (h: ¬(p n = True)): p n = False := byFacts

-- In the cases of a `cases`, which tries it last.
theorem inCases ∀ (p: Nat → Bool) (q: Nat → Bool → Prop) (n: Nat)
    (c: Bool) (no: ∀ (m: Nat) (b: Bool) => p m = False → q m b)
    (h: ¬(p n = True)):
    (if c then q n c else q n False) :=
  cases c then byFacts
