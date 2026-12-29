-- expect-warning: W-MATCH-UNCONFIRMED
-- `match isBig token` finds its expression inside `kept token` and gives the
-- `False` arm a goal about `listed 0 rows`, which needs `heavy 0`: too deep a
-- recursion. The arm proves the goal as it stands without the `match`, so the
-- `match` is made once more with every arm's goal unchanged, and checks.
-- In `bothSmall` only the outer `match` is made again. (SW-8550)
import Std (auto, Bool, List, Nat)

def mixing: (rounds: Nat) → (n: Nat) → Nat
  | Zero, n => n
  | Succ rounds, n => mixing rounds ((n * 31 + n / 7) % 65536)

def digest (n: Nat): Nat := mixing 64 n

def isBig (n: Nat): Bool := 100 < n

def kept (token: Nat): Nat := if isBig token then token else 0

def counted: (n: Nat) → (sum: Nat) → Nat
  | Zero, sum => sum
  | Succ n, sum => counted n (sum + 1)

def heavy (n: Nat): Nat := match n with
  | 0 => counted 3000000 0
  | Succ _ => 0

def listed (n: Nat) (rows: List Nat): Nat := if rows.contains (heavy n + digest n) then 1 else 0

theorem listedSmall ∀ (n: Nat) (rows: List Nat): listed n rows < 2 := match rows.contains (heavy n + digest n) with
  | True => auto
  | False => auto

theorem keptSmall ∀ (token: Nat) (rows: List Nat): listed (kept token) rows < 2 := match isBig token with
  | True => listedSmall (kept token) rows
  | False => listedSmall (kept token) rows

theorem bothSmall ∀ (token other: Nat) (rows: List Nat): listed (kept token) rows < 2 ∧ listed (kept other) rows < 2 :=
  match isBig token with
    | True =>
      match isBig other with
        | True => (listedSmall (kept token) rows, listedSmall (kept other) rows)
        | False => (listedSmall (kept token) rows, listedSmall (kept other) rows)
    | False =>
      match isBig other with
        | True => (listedSmall (kept token) rows, listedSmall (kept other) rows)
        | False => (listedSmall (kept token) rows, listedSmall (kept other) rows)
