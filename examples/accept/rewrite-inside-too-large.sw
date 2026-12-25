-- expect-warning: W-REWRITE-UNCONFIRMED
-- As rewrite-beside-too-large.sw, but the left side is about `token`, as
-- `digest token` is, and is no abstract function's call: another copy might
-- be hidden in the digest, so the `rewrite` warns.
import Std (Nat)

def mixing: (rounds: Nat) → (n: Nat) → Nat
  | Zero, n => n
  | Succ rounds, n => mixing rounds ((n * 31 + n / 7) % 65536)

def digest (token: Nat): Nat := mixing 64 token

def digits: (n: Nat) → Nat
  | Zero => 0
  | Succ n => digits n + 1

def shelf (token: Nat): Nat := digits token * 2

theorem maybeHidden ∀ (token: Nat) (p: Nat → Nat → Prop)
    (same: digits token = 3) (h: p (digest token) 6):
    p (digest token) (shelf token) :=
  rewrite same then h
