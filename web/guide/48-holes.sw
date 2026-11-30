import Std (Nat, Text)

-- A `?` marks what isn't written yet. The checker reports it as a warning
-- and carries on, so the rest of the program is checked and can run.
def size (n: Nat): Text :=
  if n == 0 then "none"
  else if n < 10 then "few"
  else ?

-- A test runs until it reaches a `?` standing for data; `size 3` never does.
test "few" := size 3 == "few"

-- A `?` standing for a proof costs nothing at run time. A theorem proved
-- from one is checked assuming it holds, and `stitchwort audit` lists it as
-- unfinished. `--strict` makes every open goal an error.
theorem sizeNone: size 0 = "none" := byComputing
theorem sizeFew ∀ (n: Nat) (positive: 0 < n) (small: n < 10): size n = "few" := ?
