-- expect-error: E-TYPE-MISMATCH
-- `++` joins the library's `Bytes`, not a program's own type of that name:
-- the message names the library's in full.
type Bytes = { items: List Nat }

def join (a b: Bytes): Bytes := a ++ b
