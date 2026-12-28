-- `{ p | first = … }.length` is `p.length`. Comparing the calls around the
-- two by their arguments has to see that: their unfoldings take one step
-- for each of the numeral's hundred trillion successors.

import Std (List, Nat, Stream)

type Part = { first: Nat, length: Nat }

-- The numeral on the right of the sum.
theorem shiftedPart ∀ (part: Part) (stream: Stream Nat) (letters: Part → List Nat)
    (general: ∀ (p: Part) => letters p = (stream.drop p.first).take p.length):
    letters { part | first = part.first + 100000000000000 }
      = (stream.drop (part.first + 100000000000000)).take part.length :=
  general { part | first = part.first + 100000000000000 }

-- On the left, with the equation the other way round.
theorem shiftedPartFlipped ∀ (part: Part) (stream: Stream Nat) (letters: Part → List Nat)
    (general: ∀ (p: Part) => (stream.drop p.first).take p.length = letters p):
    (stream.drop (100000000000000 + part.first)).take part.length
      = letters { part | first = 100000000000000 + part.first } :=
  general { part | first = 100000000000000 + part.first }

-- A record updated twice, against another updated once.
theorem shiftedTwice ∀ (part: Part) (stream: Stream Nat) (letters: Part → List Nat)
    (general: ∀ (p: Part) => letters p = (stream.drop p.first).take p.length):
    letters { { part | first = 7 } | first = part.first + 100000000000000 }
      = (stream.drop (part.first + 100000000000000)).take { part | first = 9 }.length :=
  general { { part | first = 7 } | first = part.first + 100000000000000 }

-- A record type with a parameter.
type Window (a: Type) = { stream: Stream a, first: Nat, length: Nat }

theorem shiftedWindow ∀ (window: Window Nat) (letters: Window Nat → List Nat)
    (general: ∀ (w: Window Nat) => letters w = (w.stream.drop w.first).take w.length):
    letters { window | first = window.first + 100000000000000 }
      = (window.stream.drop (window.first + 100000000000000)).take window.length :=
  general { window | first = window.first + 100000000000000 }
