-- expect-warning: L-REWRITE-UNNEEDED
-- The guard already replaced its condition, so the rule finds nothing. What
-- follows has a `?`, which checks against anything: the hint doesn't say that
-- the proof checks without the rule.
def clamp (limit n: Nat): Nat := match n with
  | n if n <= limit => n
  | _ => limit

theorem clampLe ∀ (limit n: Nat): clamp limit n <= limit := match n with
  | n if g: n <= limit => rewrite clamp.eq1 limit n g then ?
  | n => rewrite clamp.eq2 limit n _ then arithmetic
