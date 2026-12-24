-- `arithmetic` reads the proof fields of the records in scope: a value's
-- type says what holds of it, so the bound needn't be named first.
import Std (Byte, Nat, SafeNat)

--| A weight a courier will take: over nothing, and at most 30 kg.
type Weight = { grams: Nat, ok: 0 < grams ∧ grams ≤ 30000 }

theorem weightBounded ∀ (weight: Weight): weight.grams ≤ 30000 := arithmetic

theorem weightPositive ∀ (weight: Weight): weight.grams ≠ 0 := arithmetic

theorem twoWeights ∀ (a b: Weight): a.grams + b.grams ≤ 60000 := arithmetic

-- The library's records.

theorem safeFits ∀ (n: SafeNat): n.value < 9007199254740992 := arithmetic

theorem byteSmall ∀ (byte: Byte): byte.value * 2 ≤ 510 := arithmetic

-- A record in a record: the parcel's weight brings its bound.

type Parcel = { weight: Weight, pieces: Nat, some: 0 < pieces }

theorem parcelBounded ∀ (parcel: Parcel): 2 ≤ parcel.weight.grams + parcel.pieces ≤ 30000 + parcel.pieces := arithmetic

-- In a definition: the proof a bounded number needs.

def Weight.safe (weight: Weight): SafeNat := SafeNat.ofBounded weight.grams (arithmetic: weight.grams ≤ 30000)

-- A local, and a component of a pair.

theorem localWeight ∀ (weights: (Weight, Weight)): weights.fst.grams ≤ 30000 :=
  let first := weights.fst
  arithmetic

theorem pairOfWeights ∀ (weights: (Weight, Weight)): weights.snd.grams ≤ 30000 := arithmetic

type Eight = {
  n: Nat,
  a: 0 ≤ n,
  b: 0 ≤ n + 1,
  c: 0 ≤ n + 2,
  d: 0 ≤ n + 3,
  e: 0 ≤ n + 4,
  f: 0 ≤ n + 5,
  g: 0 ≤ n + 6,
  top: n ≤ 5
}

--| Past the 64 proof fields `arithmetic` reads from scope, a field is listed
--| as before.
theorem lastIsSmall ∀ (x1 x2 x3 x4 x5 x6 x7 x8 x9: Eight): x9.n ≤ 5 := arithmetic [x9.top]
