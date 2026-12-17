-- expect-error: E-TYPE-MISMATCH
-- Two unknowns are the `a` of a `List`, so their notes read alike: a label
-- at each says where it was made.

def twice [a: Type] (x: a) (y: a): a := x

def pairs (n: Nat): (Nat, List Nat) := twice ([], [[]]) ([], [])
