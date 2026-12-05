-- expect-error: E-TYPE-MISMATCH
-- `in` needs a list, a non-empty list, a set, a map or a bag on its right
-- (D1201); the error names the type it got.
def inNumber (x: Nat) (n: Nat): Bool := x in n
