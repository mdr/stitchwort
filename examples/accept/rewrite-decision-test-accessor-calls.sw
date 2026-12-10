-- A `rewrite` of a decision's test `d.holds` whose goal applies
-- `d.complete` (SW-6421): the goal is read back with `d.complete y` as a
-- call of the accessor, whose type `d.holds = True` mentions the test.
-- Replacing the test carries it along the rewrite's equation, as for a
-- `match` on the test (SW-2708).
theorem completeRewritten ∀ [p: Prop] (d: Decidable p) (motive: ∀ (b: Bool) => b = True → Prop)
    (k: ∀ (q: True = True) => motive True q) (y: p)
    (h: d.holds = True):
    motive d.holds (d.complete y) :=
  rewrite h then k _

-- The same to `False`: the carried proof is of `False = True`.
theorem completeRewrittenFalse ∀ [p: Prop] (d: Decidable p) (motive: ∀ (b: Bool) => b = True → Prop)
    (k: ∀ (q: False = True) => motive False q) (y: p)
    (h: d.holds = False):
    motive d.holds (d.complete y) :=
  rewrite h then k _
