-- A block that reads an `Option` with `<-` gives an `Option`: its last line
-- says so, with `Some`.
def next (counts: List Nat): Option Nat :=
  let first <- counts.head
  first + 1
