-- expect-error: E-PARSE
-- `¬` binds tighter than `⊆`, so this negates `xs` alone: the message says
-- to write `¬(xs ⊆ ys)`.

theorem not_inside (xs ys: List Nat) (h: ¬ xs ⊆ ys): True := Trivial
