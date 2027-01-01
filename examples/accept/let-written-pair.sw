-- In a proof, the names a pattern `let` gives to a pair or a record written
-- out are its parts, as with a `let` for each (SW-9343).
import Std (Nat)

type Bounds = { low: Nat, high: Nat }

theorem partsOfAPair ∀ (n: Nat): n = n :=
  let (a, b) := (n + 1, n + 2)
  let next: b = a + 1 := byComputing
  let less: a < b := arithmetic
  byComputing

theorem partsInside ∀ (n: Nat): n = n :=
  let (a, (_, c)) := (n, (n + 1, n + 2))
  let apart: c = a + 2 := byComputing
  byComputing

theorem partsOfARecord ∀ (n: Nat): n = n :=
  let { low, high } := ({ low = n, high = n + 1 }: Bounds)
  let next: high = low + 1 := byComputing
  byComputing

-- The goal mentions the pair, and is split on one of its parts.
theorem splitOnAPart ∀ (n m: Nat): (n, m).fst + 0 = n :=
  let (a, b) := (n, m)
  match a with
    | 0 => cases
    | Succ k => arithmetic
