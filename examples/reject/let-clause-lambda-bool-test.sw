-- expect-error: E-TYPE-MISMATCH
-- A `match` in an unannotated `let` keeps the proposition its arms give it,
-- so the `let` reads as a function returning a proposition. Where a `Bool`
-- test is expected it is decided arm by arm (SW-6921), but nothing decides
-- this arm's `∃`, and the note names it: annotating the `let`'s result as
-- `Bool` wouldn't help.
def probe (xs: List (Option Nat)): List (Option Nat) :=
  let f := match
    | Some n => ∃ (k: Nat) => n = k + k
    | None => 0 = 1
  xs.filter f
