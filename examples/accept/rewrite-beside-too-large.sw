-- A goal too large to compute in full, for `digest token` (see
-- match-beside-too-large.sw), whose left side of the rule is inside a call:
-- `rewrite` unfolds the calls on the way to it. No warning is given where
-- nothing with the left side's head is left, however far the rest computes,
-- which `digest` can't hide: it doesn't use `stored`, and no argument of it
-- does. (docs/syntax.md, "Rewriting", "Finding occurrences".)
import Std (Nat)

def mixing: (rounds: Nat) → (n: Nat) → Nat
  | Zero, n => n
  | Succ rounds, n => mixing rounds ((n * 31 + n / 7) % 65536)

def digest (token: Nat): Nat := mixing 64 token

opaque def stored (row: Nat): Nat := row + 1

def shelf (row: Nat): Nat := stored row * 2

theorem insideCall ∀ (token row: Nat) (p: Nat → Nat → Prop)
    (same: ∀ (n: Nat) => stored n = 3) (h: p (digest token) 6):
    p (digest token) (shelf row) :=
  rewrite same _ then h

def given (find: Nat → Nat) (row: Nat): Nat := find row * 2

-- The left side comes only from the function passed to `given`.
theorem byArgument ∀ (token row: Nat) (p: Nat → Nat → Prop)
    (same: ∀ (n: Nat) => stored n = 3) (h: p (digest token) 6):
    p (digest token) (given (n => stored n) row) :=
  rewrite same _ then h
