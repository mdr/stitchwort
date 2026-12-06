-- expect-error: E-TYPE-MISMATCH
-- A type without a `ToList` instance doesn't spread: the note says what does,
-- and how to give the type an instance.
type Pt = { x: Nat, y: Nat }

def coords (p: Pt): List Nat := [..p]
