-- A constructor called with every argument named may leave out a proof
-- field, which is found from the facts as `C { … }` finds it
-- (docs/proposals/effectful-let-facts.md §4(c1), D4091). A positional call
-- doesn't: `Square 1` is still a function of the proof.

type Shape = | Square (side: Nat) (positive: side ≠ 0) | Dot

def unit: Shape := Square (side := 1)

def checked (side: Nat): Shape := if side ≠ 0 then Square (side := side) else Dot
