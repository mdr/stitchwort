-- expect-error: E-TYPE-MISMATCH
-- The elements of the `[]`s aren't known, and the mismatch is somewhere else:
-- the note says where `_a` comes from, the type parameter of `List`.

def twice [a: Type] (x: a) (y: a): a := x

def pairs (n: Nat): List (Option Nat) := twice [[]] [[], []]
