-- expect-error: E-REFL
-- A recursive type has no eta, even with one constructor: unfolding
-- `s` to `More s.head s.rest` would never end.
type Stream = | More (head: Nat) (rest: Nat → Stream)

theorem streamEta ∀ (s: Stream): s = More s.head s.rest := byComputing
