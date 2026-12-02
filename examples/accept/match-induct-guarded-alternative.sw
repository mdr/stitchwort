-- `match induct` on a function whose lifted `match` has a guarded
-- alternative followed by one with the same pattern, then one for the
-- rest: the second takes the guard's failure at its own variables
-- (`(x == y) = False`), and the `Nil` one nothing about the guarded one,
-- whose pattern it can't match (SW-5492). The statement is a call of a
-- definition into `Prop`, which `match induct` takes as a proposition.
import Std (Bool, Eq, List, Nat)

-- Each run of equal neighbours made one.
def dedup: List Nat → List Nat
  | [] => []
  | [x, ..rest] =>
    match dedup rest with
      | [y, ..more] if x == y => [y, ..more]
      | [y, ..more] => [x, y, ..more]
      | [] => [x]

-- No two neighbours are equal.
def Distinct: (xs: List Nat) → Prop
  | [a, b, ..rest] => (a == b) = False ∧ Distinct [b, ..rest]
  | _ => Std.Unit

theorem dedupDistinct ∀ (xs: List Nat): Distinct (dedup xs) := match induct (dedup xs) with
  | eq1 => Std.Unit.Trivial
  | eq2Cons x rest y more isCons guard ih => rewrite isCons at ih
  | eq2Alt2 x rest y more isCons notAlt1 ih => (notAlt1, rewrite isCons at ih)
  | eq2Nil x rest isNil ih => Std.Unit.Trivial
