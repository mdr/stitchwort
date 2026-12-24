-- `cases` on a goal stuck on a function written with `if h: … then`, whose
-- branch puts `h` in a proof field. The split's goal keeps the `if`'s
-- proposition as it is written, so `h` still has the field's type, and the
-- decision's proofs are carried to it (SW-7719).
namespace CasesDependentIf

import Std (Fail, Nat, Option)

type Small = { value: Nat, fits: value ≤ 10 }

def Small.ofNat (n: Nat): Option Small := if h: n ≤ 10 then Some { value = n, fits = h } else None

theorem Small.ofNatTakes ∀ (n: Nat) (le: n ≤ 10): (Small.ofNat n).map (.value) = Some n := cases

theorem Small.ofNatKeeps ∀ (n: Nat) (small: Small) (found: Small.ofNat n = Some small): small.value = n := cases

--| A weight a courier will take: over nothing, and at most 30 kg.
type Weight = { grams: Nat, ok: 0 < grams ∧ grams ≤ 30000 }

def Weight.ofNat (grams: Nat): Option Weight := if h: 0 < grams ∧ grams ≤ 30000 then Some { grams, ok = h } else None

def Weight.parse (grams: Nat): {Fail} Weight :=
  if h: 0 < grams ∧ grams ≤ 30000 then { grams, ok = h } else Fail.fail "a parcel weighs between 1 g and 30 kg"

-- A condition of two parts: one split for each.
theorem Weight.ofNatTakes ∀ (grams: Nat)
    (low: 0 < grams)
    (high: grams ≤ 30000):
    (Weight.ofNat grams).map (.grams) = Some grams :=
  cases

theorem Weight.ofNatKeeps ∀ (grams: Nat) (weight: Weight)
    (found: Weight.ofNat grams = Some weight):
    weight.grams = grams :=
  cases

theorem Weight.parseKeeps ∀ (grams: Nat) (weight: Weight)
    (found: Fail.toOption (() => Weight.parse grams) = Some weight):
    weight.grams = grams :=
  cases

-- A condition that is a `Bool` function's call: its decision isn't a
-- record written in place but a call the test is inside, so its proofs
-- are carried along the test's equation (SW-7762).
def isSmall (n: Nat): Bool := n < 4

type Tiny = { value: Nat, ok: isSmall value = True }

def Tiny.ofNat (n: Nat): Option Tiny := if h: isSmall n then Some { value = n, ok = h } else None

theorem Tiny.ofNatKeeps ∀ (n: Nat) (tiny: Tiny) (found: Tiny.ofNat n = Some tiny): tiny.value = n := cases

theorem Tiny.ofNatTakes ∀ (n: Nat) (small: isSmall n = True): (Tiny.ofNat n).map (.value) = Some n := cases
