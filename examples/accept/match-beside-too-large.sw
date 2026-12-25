-- `digest token` computes to sixty-four rounds on a number nobody knows, too
-- large to show, so a goal that mentions it can't be computed in full. A
-- `match` on something else then looks in the goal computed but for the calls
-- that can't hold its expression, which `digest token` can't: the variable
-- the expression is about isn't among its arguments. No warning is given,
-- since every copy is found. (docs/syntax.md, "Generalised `match`".)
import Std (Bool, List, Nat, Option)

def mixing: (rounds: Nat) → (n: Nat) → Nat
  | Zero, n => n
  | Succ rounds, n => mixing rounds ((n * 31 + n / 7) % 65536)

def digest (token: Nat): Nat := mixing 64 token

def first (rows: List Nat): Option Nat := rows.head

def answered (token: Nat) (rows: List Nat): Nat :=
  let known := if rows.contains (digest token) then 1 else 0
  match first rows with
    | None => known
    | Some _ => 1

-- The copy is inside `answered`.
theorem insideCall ∀ (token: Nat) (rows: List Nat)
    (small: ∀ (b: Bool) => (if b then 1 else 0) < 2):
    answered token rows < 2 :=
  match first rows with
    | None => small (rows.contains (digest token))
    | Some _ => byComputing

def lookup (key: Nat) (rows: List Nat): Option Nat := rows.find (row => row == key)

def lookedUp (token: Nat) (rows: List Nat): Nat := match lookup (digest token) rows with
  | None => 0
  | Some _ => 1

-- The expression is itself about the digest.
theorem aboutDigest ∀ (token: Nat) (rows: List Nat): lookedUp token rows < 2 := match lookup (digest token) rows with
  | None => byComputing
  | Some _ => byComputing

def given (find: List Nat → Option Nat) (rows: List Nat): Nat := match find rows with
  | None => 0
  | Some _ => 1

-- One copy is shown, and one comes only from the function passed to `given`,
-- whose own definition mentions nothing the expression does.
theorem byArgument ∀ (token: Nat) (rows: List Nat) (p: Nat → Option Nat → Nat → Prop)
    (none: p (digest token) None 0) (some: ∀ (n: Nat) => p (digest token) (Some n) 1):
    p (digest token) (first rows) (given (xs => xs.head) rows) :=
  match first rows with
    | None => none
    | Some n => some n

theorem someSmall: ∃ (n: Nat) => n < 2 := Witness 1 byComputing

-- Nothing to replace: no definition the goal reaches uses `someSmall`.
theorem taken ∀ (token: Nat) (rows: List Nat)
    (small: ∀ (b: Bool) => (if b then 1 else 0) < 2):
    (if rows.contains (digest token) then 1 else 0) < 2 :=
  let (_, _) := someSmall
  small (rows.contains (digest token))
