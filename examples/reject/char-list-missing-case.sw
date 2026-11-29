-- expect-error: E-NONEXHAUSTIVE
-- A missing case on a character list is described as a list: the second
-- column doesn't turn the missing head into `MkChar` patterns.
def pick: List Char → Nat → Nat
  | ['d', ..rest], Zero => 1
  | ['d', ..rest], Succ n => 2
  | [], n => 3
