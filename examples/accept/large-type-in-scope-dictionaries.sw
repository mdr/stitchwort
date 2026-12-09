-- A hypothesis whose type is large once computed (`same`, an equation
-- between `Place`s carried to `Rat` records along an isomorphism), in
-- scope while the statements after it ask for dictionaries (the `+` and
-- `*` of `Rat`). Each dictionary's unknown is told which variables in
-- scope no type mentions, which reads every type in scope back: `same`'s,
-- about 37K nodes, was read again for every one (day 7's
-- `equationHolds`, SW-6337). The answer is now kept for the declaration.
-- `crates/driver/tests/library/type_in_scope_cost.rs` guards it.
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

theorem midpointBoth ∀ (here one other: Place)
    (moved: one = here)
    (total: Add.zero
      + VectorSpace.scale (2: Rat) here
      + VectorSpace.scale (-1: Rat) one
      + VectorSpace.scale (-1: Rat) other
      = Add.zero):
    (0 + 2 * here.x + -1 * here.x + -1 * other.x = 0) ∧ (0 + 2 * here.y + -1 * here.y + -1 * other.y = 0) :=
  let same :=
    Eq.trans
      (Eq.cong
        (t =>
          Add.zero
            + VectorSpace.scale (2: Rat) here
            + VectorSpace.scale (-1: Rat) t
            + VectorSpace.scale (-1: Rat) other)
        moved).flipped
      total
  let sameX: 0 + 2 * here.x + -1 * here.x + -1 * other.x = 0 := Eq.cong (.x) same
  let sameY: 0 + 2 * here.y + -1 * here.y + -1 * other.y = 0 := Eq.cong (.y) same
  let againX: 0 + 2 * here.x + -1 * here.x + -1 * other.x = 0 := sameX
  let againY: 0 + 2 * here.y + -1 * here.y + -1 * other.y = 0 := sameY
  (againX, againY)
