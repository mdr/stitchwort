-- expect-error: E-TYPE-MISMATCH
-- The two numerals differ by one: told as numerals, without counting to
-- either, and though the records' other field is the same.

import Std (Nat)

type Part = { first: Nat, length: Nat }

theorem wrongShift ∀ (part: Part) (ending: Part → Nat)
    (general: ∀ (p: Part) => ending p = p.first + p.length):
    ending { part | first = part.first + 100000000000000 } = part.first + 100000000000001 + part.length :=
  general { part | first = part.first + 100000000000000 }
