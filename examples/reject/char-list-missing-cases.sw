-- expect-error: E-NONEXHAUSTIVE
-- Missing cases on a character list with a second column show the character
-- as `_`, in the rows and in the arms the fix offers, not as `MkChar`.
def pick: List Char → Nat → Nat
  | ['d', ..rest], Zero => 1
  | ['d', ..rest], Succ n => 2
  | [], Zero => 3
  | [c, ..rest], Succ n => 4
