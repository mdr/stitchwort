-- Derived equality, ordering and display skip a proof field written
-- implicitly, `[h: n = 0]`, as they do an explicit one: two values are equal
-- when their data fields are, whatever the proofs.
type Labelled =
  | LA (n: Nat) [h: n = 0] (label: Text)
  | LB (n: Nat) [h: n = 0] (label: Text)

test "same" := (LA 0 [h := byComputing] "a") == (LA 0 [h := byComputing] "a")
test "other label" := (LA 0 [h := byComputing] "a") != (LA 0 [h := byComputing] "b")
test "other constructor" := (LA 0 [h := byComputing] "a") != (LB 0 [h := byComputing] "a")
test "ordered" := (LA 0 [h := byComputing] "a") < (LB 0 [h := byComputing] "a")
test "shown" := "${LA 0 [h := byComputing] "a"}".length > 0
