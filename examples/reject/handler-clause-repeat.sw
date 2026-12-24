-- expect-error: E-PATTERN-REPEAT
-- A name twice in a clause that takes its argument apart, here by the
-- continuation: one would hide the other.
ability Door where
  open: (Nat, Nat) → {Door} Nat

def opened (prog: () → {Door} Nat): Nat := handle prog() with
  | return x => x
  | Door.open (key, floor), key => key floor
