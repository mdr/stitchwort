-- expect-error: E-TYPE-MISMATCH
-- A `match` in an unannotated `let` keeps the proposition its arms give it,
-- so the `let` reads as a function returning a proposition, which nothing
-- decides where a `Bool` test is expected; the note says to annotate it.
def probe: Option (Nat, Nat) :=
  let f := match | (a, b) => a < b
  [(1, 2)].find f
