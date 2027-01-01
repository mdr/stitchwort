-- expect-error: E-REFL
-- A proof's own `if` gives a hypothesis and doesn't decide the program's
-- `if`; the note says so, and that `cases` uses it (SW-9343).
import Std (Nat)

def plain (n: Nat): Nat := if n < 2 then 0 else 1

theorem plainSmall ∀ (n: Nat) (isSmall: n < 2): plain n = 0 :=
  if small: n < 2 then byComputing else (small isSmall).impossible

-- The other way, on a test written as a `Bool`.
theorem differ ∀ (x y: Nat) (apart: x ≠ y): (if x == y then 1 else 2) = 2 := byComputing

-- What the note says to write.
theorem plainByCases ∀ (n: Nat) (isSmall: n < 2): plain n = 0 := cases
