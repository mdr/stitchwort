import Std (List, NonEmptyList, Text)

-- Passes: the lemma itself, or the fact as a parameter.
theorem byLemma ∀ (f: List Text → Text) (xs: List Text) (some: xs ≠ []) (h: f xs = "a"): f xs.toNonEmpty.toList = "a" :=
  rewrite List.toNonEmptyToList xs then h

theorem byParameter ∀ (f: List Text → Text) (xs: List Text)
    (some: xs ≠ [])
    (whole: xs.toNonEmpty.toList = xs)
    (h: f xs = "a"):
    f xs.toNonEmpty.toList = "a" :=
  rewrite whole then h

-- Refused: the same fact named by a `let`. The goal is as written above.
theorem byLet ∀ (f: List Text → Text) (xs: List Text) (some: xs ≠ []) (h: f xs = "a"): f xs.toNonEmpty.toList = "a" :=
  let whole: xs.toNonEmpty.toList = xs := List.toNonEmptyToList xs
  rewrite whole then h
