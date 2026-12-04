--| How many calls `Nat.max` makes (docs/syntax.md, "Time functions"), in a
--| pure use.
-- A file of its own, so that programs that never name a time function
-- don't make these.

--| `Nat.max` compares once and returns one side.
theorem Nat.maxTimeIs ∀ (m n: Nat): Nat.max.time m n = 2 := match Nat.leq m n with
  | True => byComputing
  | False => byComputing

test "Nat.maxTimeIs" := Nat.max.time 1 5 == 2 ∧ Nat.max.time 7 2 == 2
