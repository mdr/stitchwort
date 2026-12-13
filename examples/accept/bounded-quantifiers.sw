-- Bounded quantifiers (D3841, D3842): a binder after `∀` or `∃` may name
-- the collection its variable ranges over instead of its type. `∀ (x ∈ c)
-- => P` is `∀ (x: _) => x ∈ c → P`, and `∃ (x ∈ c) => P` is `∃ (x: _) => x
-- ∈ c ∧ P`: the same terms, so proofs are written as for the long forms
-- (crates/driver/tests/library/hash_stability.rs checks the hashes).
import Std (Map, Set)

-- Over a list: the variable's type is the list's element type.
def Highest (adapters: List Nat) (highest: Nat): Prop := highest ∈ adapters ∧ (∀ (x ∈ adapters) => x ≤ highest)

-- A proof takes the variable, then the proof that it is in the list.
theorem memSelf ∀ (xs: List Nat): ∀ (x ∈ xs) => x ∈ xs := x mem => mem

-- Over a set, or a map's keys, as `x ∈ s` and `k ∈ m` mean.
def Positive (s: Set Nat): Prop := ∀ (x ∈ s) => x > 0

def KeysBelow (m: Map Nat Text) (n: Nat): Prop := ∀ (k ∈ m) => k < n

-- Over a range: a bounded number, which `arithmetic` reads as bounds.
theorem belowTop ∀ (n: Nat): ∀ (i ∈ 0 ..< n) => i < n := i mem => arithmetic

-- Over a literal: its numerals are `Nat`s, unless the type is written.
def SmallNats: Prop := ∀ (n ∈ [1, 2, 3]) => n < 5

def SmallInts: Prop := ∀ ((n: Int) ∈ [1, 2, 3]) => n < 5

-- Several binders nest left to right, so a later range may mention an
-- earlier variable; `(a b ∈ xs)` is `(a ∈ xs) (b ∈ xs)`.
def AllSmall (grid: List (List Nat)): Prop := ∀ (row ∈ grid) (cell ∈ row) => cell < 10

def Sorted2 (xs: List Nat): Prop := ∀ (a b ∈ xs) => a ≤ b ∨ b ≤ a

-- Mixed with ordinary binders, in any order.
def Offsets (xs: List Nat): Prop := ∀ (n: Nat) (x ∈ xs) => x + n ≥ n

-- `∃` is proved by a tuple: the witness, its membership, then the rest.
theorem someBig: ∃ (n ∈ [4, 9]) => n ≥ 5 := (9, Inr (Inl byComputing), arithmetic)

def SumOf (xs: List Nat) (total: Nat): Prop := ∃ (a ∈ xs) ((b: Nat) ∈ xs) => a + b = total

-- Several names before one `∈`, in a `∀` or an `∃`: each its own binder
-- over the same range, proved as the separate binders are.
def Transitive (xs: List Nat): Prop := ∀ (a b c ∈ xs) => a ≤ b → b ≤ c → a ≤ c

theorem twoBig: ∃ (a b ∈ [4, 9]) => a + b = 13 := (4, Inl byComputing, 9, Inr (Inl byComputing), byComputing)

-- The ASCII spelling.
theorem memSelfAscii forall (xs: List Nat): forall (x in xs) => x in xs := x mem => mem
