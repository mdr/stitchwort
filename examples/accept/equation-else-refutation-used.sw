-- An `else` whose branch uses its refutation `h: ¬(b = True)` in a later
-- condition still gets its equations. Their hypothesis is `b = False` (D2186),
-- converted to the refutation where the branch reads it.

def needsNot (b: Bool) (h: ¬(b = True)) (n: Nat): Nat := n

def pick (b: Bool) (n: Nat): Nat :=
  if h: b = True then 0
  else if n == needsNot b h 1 then 1
  else if n == 2 then 2
  else 3

theorem pickTrue ∀ (n: Nat): pick True n = 0 := pick.eq.ifTrue True n byComputing

theorem pickOne ∀ (notH: False = False): pick False 1 = 1 := pick.eq.ifFalse.ifTrue False 1 notH byComputing

theorem pickTwo ∀ (notH: False = False): pick False 2 = 2 :=
  pick.eq.ifFalse.ifFalse.ifTrue False 2 notH byComputing byComputing

theorem pickOther ∀ (notH: False = False): pick False 5 = 3 :=
  pick.eq.ifFalse.ifFalse.ifFalse False 5 notH byComputing byComputing
