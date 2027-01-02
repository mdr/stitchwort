-- A fact that a `let` names is a rule for `rewrite` like the lemma it is from.
-- `xs.toNonEmpty` takes a proof that `xs` isn't empty, which was still to be
-- found when the `rewrite` was reached, so the rule's left side was no term of
-- the goal (SW-9427).
import Std (List, NonEmptyList, Text)

theorem named ∀ (f: List Text → Text) (xs: List Text) (some: xs ≠ []) (h: f xs = "a"): f xs.toNonEmpty.toList = "a" :=
  let whole: xs.toNonEmpty.toList = xs := List.toNonEmptyToList xs
  rewrite whole then h

theorem withoutItsType ∀ (f: List Text → Text) (xs: List Text)
    (some: xs ≠ [])
    (h: f xs = "a"):
    f xs.toNonEmpty.toList = "a" :=
  let whole := List.toNonEmptyToList xs
  rewrite whole then h

theorem atHypothesis ∀ (f: List Text → Text) (xs: List Text)
    (some: xs ≠ [])
    (h: f xs.toNonEmpty.toList = "a"):
    f xs = "a" :=
  let whole: xs.toNonEmpty.toList = xs := List.toNonEmptyToList xs
  rewrite whole at h then h

theorem repeated ∀ (f: List Text → Text) (xs: List Text)
    (some: xs ≠ [])
    (h: f xs = "a"):
    f xs.toNonEmpty.toList = "a" :=
  let whole: xs.toNonEmpty.toList = xs := List.toNonEmptyToList xs
  rewrite repeatedly [whole] then (h: f xs = "a")
