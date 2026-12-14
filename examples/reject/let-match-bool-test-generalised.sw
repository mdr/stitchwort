-- expect-error: E-TYPE-MISMATCH
-- A `match` on an expression rather than a variable (`p.fst`) isn't
-- decided arm by arm, so a `let` of one used as a `Bool` test is refused,
-- with the note to annotate the `let`'s result as `Bool` (SW-6919), which
-- decides each arm where it is written.
def probe (xs: List (Nat, Nat)): List (Nat, Nat) :=
  let f := (p: (Nat, Nat)) =>
    match p.fst with
      | 0 => 1 = 2
      | n => n > p.snd
  xs.filter f
