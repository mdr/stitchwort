-- An `Eq.cong` whose function writes `Add.zero` and `VectorSpace.scale`
-- over a vector space carried along an isomorphism (`Place` as pairs of
-- `Rat`s). The function is checked before its type is known, so its
-- dictionaries are still to be found when its equation is compared with
-- the one expected, which computes in full to `Rat` records. That
-- comparison can't succeed until they are found, and it used to fail only
-- after reading both sides to the end; past a cap the checker now finds
-- the dictionaries first and compares again (SW-6315: day 7's
-- `equationHolds`, 282 M steps). `crates/driver/tests/library/
-- dictionary_found_late_cost.rs` guards it.
import Std (Add, Eq, Iso, Neg, Rat, Sub, VectorSpace)

type Place = { x: Rat, y: Rat }

def Place.iso: Iso Place (Rat, Rat) := {
  to = place => (place.x, place.y),
  from = pair => { x = pair.fst, y = pair.snd },
  fromTo = place => byComputing,
  toFrom = pair => byComputing
}

instance Place.instAdd: Add Place := Add.transport Place.iso

instance Place.instSub: Sub Place := Sub.transport Place.iso

instance Place.instNeg: Neg Place := Neg.transport Place.iso

instance Place.instVectorSpace: VectorSpace Place Rat := VectorSpace.transport Place.iso

theorem midpointStep ∀ (here one other found: Place)
    (same: found = here):
    Add.zero + VectorSpace.scale (2: Rat) found + VectorSpace.scale (-1: Rat) one + VectorSpace.scale (-1: Rat) other
      = Add.zero
        + VectorSpace.scale (2: Rat) here
        + VectorSpace.scale (-1: Rat) one
        + VectorSpace.scale (-1: Rat) other :=
  Eq.cong
    (t => Add.zero + VectorSpace.scale (2: Rat) t + VectorSpace.scale (-1: Rat) one + VectorSpace.scale (-1: Rat) other)
    same

theorem midpointX ∀ (here one other: Place)
    (same: Add.zero
      + VectorSpace.scale (2: Rat) here
      + VectorSpace.scale (-1: Rat) one
      + VectorSpace.scale (-1: Rat) other
      = Add.zero):
    0 + 2 * here.x + -1 * one.x + -1 * other.x = 0 :=
  Eq.cong (.x) same
