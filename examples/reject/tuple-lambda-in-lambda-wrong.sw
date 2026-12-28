-- expect-error: E-TYPE-MISMATCH
def applyP [p q: Prop] (f: p → q) (x: p): q := f x

-- The first part proves `p`, not `q`.
theorem inner ∀ (p q: Prop) (h: p ∧ q): q := applyP (x => applyP ((a, _) => a) x) h
