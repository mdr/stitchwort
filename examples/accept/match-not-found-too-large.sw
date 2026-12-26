-- expect-warning: W-MATCH-UNCONFIRMED
-- The goal shows no `isBig token`, and is too large to compute in full. A
-- copy might be hidden inside `digest token`, which is about `token` too, so
-- the `match` leaves the goal unchanged in each arm and warns. (Beside
-- something that can't hold it there is no warning:
-- match-beside-too-large.sw.)
import Std (Bool, List, Nat)

def mixing: (rounds: Nat) → (n: Nat) → Nat
  | Zero, n => n
  | Succ rounds, n => mixing rounds ((n * 31 + n / 7) % 65536)

def digest (token: Nat): Nat := mixing 64 token

def isBig (n: Nat): Bool := 100 < n

theorem maybeHidden ∀ (token: Nat) (rows: List Nat)
    (small: ∀ (b: Bool) => (if b then 1 else 0) < 2):
    (if rows.contains (digest token) then 1 else 0) < 2 :=
  match isBig token with
    | True => small (rows.contains (digest token))
    | False => small (rows.contains (digest token))
