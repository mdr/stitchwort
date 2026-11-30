-- expect-error: E-TYPE-MISMATCH
-- A block that reads an `Option` with `<-` gives an `Option`: its last line
-- is written `Some (…)`, never wrapped for you (D3823).
def next (o: Option Nat): Option Nat :=
  let x <- o
  x + 1
