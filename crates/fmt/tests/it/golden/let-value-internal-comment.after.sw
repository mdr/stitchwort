-- A comment inside an expression `let`'s value breaks a line in it: the
-- value starts at the block's column, and its own breaks stay there, so
-- the `;` after it still belongs to the `let` (SW-5204, SW-5367).
import Std (Nat)

def lambda (p: Nat): Nat :=
  (let size :=
  () => -- c
  p; size ())

def branch (b: Bool): Nat :=
  (let y :=
  if b then 1
  -- c
  else 2; y + 10)
