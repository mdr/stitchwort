-- An instance whose premise is a family of decisions, `∀ … => Decidable …`,
-- is used by the search: it decides the family's proposition with the
-- binders bound, and passes the decision as a function of them. The binders
-- may be data, not only proofs, and implicit.
import Std (Decidable)

type Corners (p: Nat → Nat → Prop): Prop = { both: p 0 1 ∧ p 0 2 }

instance Corners.dec [p: Nat → Nat → Prop] (d: ∀ (i j: Nat) => Decidable (p i j)): Decidable (Corners p) := {
  holds = (Decidable.and (d 0 1) (d 0 2)).holds,
  sound = h => { both = (Decidable.and (d 0 1) (d 0 2)).sound h },
  complete = c => (Decidable.and (d 0 1) (d 0 2)).complete c.both
}

-- Two data binders, in order: at k = 0 the pairs (0, 1) and (0, 2) hold,
-- where swapped `1 < 0` would not.
def less (k: Nat): Bool := Corners (i j => i + k < j)

theorem lessZero: less 0 = True := byComputing
theorem lessOne: less 1 = False := byComputing

type Twice (q: Nat → Prop): Prop = { both: q 1 ∧ q 2 }

instance Twice.dec [q: Nat → Prop] (d: ∀ [i: Nat] => Decidable (q i)): Decidable (Twice q) := {
  holds = (Decidable.and (d [i := 1]) (d [i := 2])).holds,
  sound = h => { both = (Decidable.and (d [i := 1]) (d [i := 2])).sound h },
  complete = c => (Decidable.and (d [i := 1]) (d [i := 2])).complete c.both
}

-- An implicit binder: the decision is `[i] => Nat.decLessThan i k`.
def small (k: Nat): Bool := Twice (i => i < k)

theorem smallThree: small 3 = True := byComputing
theorem smallTwo: small 2 = False := byComputing
