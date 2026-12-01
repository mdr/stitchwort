-- expect-error: E-TYPE-MISMATCH
-- A type of the same layout is still another type: a pair is not a span.
type Span = | MkSpan (start: Nat) (stop: Nat)

theorem otherType ∀ (p: (Nat, Nat)): p = MkSpan p.fst p.snd := byComputing
