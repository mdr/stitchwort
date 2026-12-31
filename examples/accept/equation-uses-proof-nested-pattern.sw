-- An arm that uses its condition's proof has its equation where the pattern
-- takes a value apart in more steps than it has variables, and the arm uses
-- a variable from before it: the pair in `Some (n, len)` is one the equation
-- doesn't have (SW-3375).

def part (n len: Nat) (positive: n ≠ 0): Nat := len % n

def remainder: Nat → Option (Nat, Nat) → Nat
  | base, Some (n, len) if h: n ≠ 0 => base + part n len h
  | _, _ => 0

theorem usesProof ∀ (base n len: Nat) (positive: n ≠ 0): remainder base (Some (n, len)) = base + part n len positive :=
  remainder.eq1 base n len positive
