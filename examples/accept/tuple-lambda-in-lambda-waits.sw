-- metrics: retry last_check: rescued
-- The tuple takes apart a proof of a proposition that only `h`, given after the
-- lambda around it, says: it isn't taken for a pair before. (SW-3673)
def applyP [p q: Prop] (f: p → q) (x: p): q := f x

theorem inner ∀ (p q: Prop) (h: p ∧ q): q := applyP (x => applyP ((_, b) => b) x) h

theorem deeper ∀ (p q: Prop) (h: p ∧ q): q := applyP (x => applyP (y => applyP ((_, b) => b) y) x) h
