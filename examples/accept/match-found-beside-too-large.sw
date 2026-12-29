-- expect-warning: W-MATCH-UNCONFIRMED
-- `isBig token` is only inside `kept token`, beside a digest too large to
-- compute in full: the `match` opens `kept token` and no more, so `digest`
-- stays a call and each arm is the hypothesis as it is written. The warning
-- says that a copy further in would be missed. (SW-8550)
import Std (Bool, List, Nat)

def mixing: (rounds: Nat) → (n: Nat) → Nat
  | Zero, n => n
  | Succ rounds, n => mixing rounds ((n * 31 + n / 7) % 65536)

def digest (n: Nat): Nat := mixing 64 n

def isBig (n: Nat): Bool := 100 < n

def kept (token: Nat): Nat := if isBig token then token else 0

def listed (n: Nat) (rows: List Nat): Nat := if rows.contains (digest n) then 1 else 0

theorem hiddenCopy ∀ (token: Nat) (rows: List Nat)
    (big: listed token rows < 2)
    (small: listed 0 rows < 2):
    listed (kept token) rows < 2 :=
  match isBig token with
    | True => big
    | False => small
