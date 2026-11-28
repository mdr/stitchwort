-- `auto`, `arithmetic` and a walk's leaves use a record of proofs in scope
-- as they use a conjunction: each field is a fact, and a field that is a
-- conjunction or a record in turn is taken apart again (SW-5046; D3782,
-- docs/proposals/many-conclusions.md §2).
import Std (Parse, Option, Nat)

type Window (low high n: Nat): Prop = {
  above: low < n,
  below: n < high,
  wide: low + 2 ≤ high
}

def need (x: Nat) [auto ok: x < 5]: Nat := x

-- `auto` proves `n < 5` from the record's `below` field.
def autoRecord (n: Nat) (w: Window 1 5 n): Nat := need n

-- `arithmetic` reads the record in scope.
theorem arithRecord ∀ (low high n: Nat) (w: Window low high n): low + 1 < high := arithmetic

-- `arithmetic [f]` reads a listed record.
theorem listedWhole ∀ (low high n: Nat) (w: Window low high n): n + 1 ≤ high := arithmetic [w]

-- A record within a conjunction, and a conjunction within a record.
type Nested (n: Nat): Prop = { inner: Window 0 10 n ∧ n ≠ 3, top: n ≤ 8 }

theorem nestedInAnd ∀ (n m: Nat) (h: m = n ∧ Window 2 9 n): m + 1 ≤ 9 := arithmetic

theorem andInRecord ∀ (n: Nat) (h: Nested n): n ≠ 0 := arithmetic

def autoNested (n: Nat) (h: n = n ∧ Window 0 5 n): Nat := need n

-- `cases` closes a goal that is one of the record's fields.
theorem casesField ∀ (n: Nat) (w: Window 1 5 n): 1 < n := cases

-- A walk's leaves by arithmetic, from the record's fields.
def look(): {Parse Nat} Option Nat := Parse.next (n => True)

@[walk]
theorem givesLook: Parse.Gives Parse.Invariant.any (() => look()) ((v: Option Nat) => True) :=
  Parse.readsWeaken (Parse.readsNext (n => True)) (read value proved => byComputing)

def capped (limit: Nat): {Parse Nat} Nat := match look() with
  | Some n => if n <= limit then n else limit
  | None => 0

theorem cappedBelow ∀ (limit cap: Nat)
    (w: Window 0 cap limit):
    Parse.Gives Parse.Invariant.any (() => capped limit) (n => n < cap) :=
  byWalking []
