-- An unannotated lambda parameter whose type is fixed by the call: the
-- ascribed `!=` in the next binder's type waits for it (SW-7136; this
-- panicked in `annotation_metas_may_ignore`).
def firstOr (fallback: Nat): Nat :=
  let first := (xs) (nonEmpty: ((xs != []): Bool) = True) => xs.getOr 0 fallback
  first [fallback] byComputing
