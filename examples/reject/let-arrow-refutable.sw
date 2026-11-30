-- expect-error: E-LET-REFUTABLE
-- The pattern after `let` must match every value the `<-` gives: here that
-- is an `Option Nat`, which may be `None`.
def inner (o: Option (Option Nat)): Option Nat :=
  let Some x <- o
  Some x
