-- expect-error: E-INSTANCE-NONE
-- `xs ++ ys` and `ys ++ xs` are different lists, so lists have no `Union`
-- instance (D3931): the note says to join them with `++` or make them sets.
def everyone (xs ys: List Nat): List Nat := xs ∪ ys
