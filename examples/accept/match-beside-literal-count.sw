-- `mixing 64 token` is a call with a literal count, which is computed at once
-- where a goal or a hypothesis is read, into sixty-four rounds on a number
-- nobody knows: too large to show. A `match` on something else reads such a
-- call as it is written instead, as it does one that has a name
-- (match-beside-too-large.sw). (docs/syntax.md, "Generalised `match`".)
import Std (Bool, List, Nat, Option)

def mixing: (rounds: Nat) → (n: Nat) → Nat
  | Zero, n => n
  | Succ rounds, n => mixing rounds ((n * 31 + n / 7) % 65536)

def digest (token: Nat): Nat := mixing 64 token

def first (rows: List Nat): Option Nat := rows.head

def answered (token: Nat) (rows: List Nat): Nat :=
  let known := if rows.contains (mixing 64 token) then 1 else 0
  match first rows with
    | None => known
    | Some _ => 1

def answeredByName (token: Nat) (rows: List Nat): Nat :=
  let known := if rows.contains (digest token) then 1 else 0
  match first rows with
    | None => known
    | Some _ => 1

-- The call is in the goal.
theorem inGoal ∀ (token: Nat) (rows: List Nat)
    (small: ∀ (b: Bool) => (if b then 1 else 0) < 2):
    answered token rows < 2 :=
  match first rows with
    | None => small (rows.contains (mixing 64 token))
    | Some _ => byComputing

-- The call is in a hypothesis.
theorem inHypothesis ∀ (token: Nat) (rows: List Nat)
    (small: ∀ (found: List Nat) => (if found.contains (mixing 64 token) then 1 else 0) < 2):
    answeredByName token rows < 2 :=
  match first rows with
    | None => small rows
    | Some _ => byComputing
