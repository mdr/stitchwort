-- expect-error: E-RESOURCE
-- The numbers under `Stream.drop` differ by one, and comparing the two calls
-- takes a step for each unit: the error names the two numbers (SW-8985).

import Std (List, Nat, Stream)

type Part = { first: Nat, length: Nat }

theorem shiftedPart ∀ (part: Part) (stream: Stream Nat) (letters: Part → List Nat)
    (general: ∀ (p: Part) => letters p = (stream.drop p.first).take p.length):
    letters { part | first = part.first + 100000000000000 }
      = (stream.drop (part.first + 100000000000001)).take part.length :=
  general { part | first = part.first + 100000000000000 }
