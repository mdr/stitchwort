-- expect-error: E-REWRITE-NOTHING
-- A goal that holds a `{Fail}` computation must not show the compiler-made
-- name `Fail.%elim` in the rewrite error's notes (SW-7032). The rewrite fails
-- for the same reason as `rewrite-into-lifted-inner-if`: the inner `side == 1`
-- sits in the lifted `if`'s arm, out of the search's reach.
import Std (Bool, DecEq, Fail, Nat, Result, Set, Void)

type Sq = { side: Nat, odd: side % 2 = 1 }

type Bag = { items: Set Nat }

def Bag.get (bag: Bag): {Fail} Sq :=
  let count := bag.items.size
  let side := count.sqrt
  if side * side != count then Fail.fail "not square"
  else if side % 2 == 1 then if side == 1 then Fail.fail "one" else { side }
  else Fail.fail "even"

theorem getOk ∀ (bag: Bag) (side: Nat)
    (count: bag.items.size = side * side)
    (odd: side % 2 = 1)
    (wide: 3 ≤ side):
    ∃ (sq: Sq) => Fail.toResult (() => bag.get) = Ok sq ∧ sq.side = side :=
  rewrite count, Nat.sqrtMul side, DecEq.falseOfNe (arithmetic: side ≠ 1) then
    match isOdd: side % 2 == 1 with
      | True => rewrite DecEq.neSelf (side * side) then Witness _ (Both byComputing byComputing)
      | False => Void.impossible (DecEq.soundFalse _ _ isOdd odd)
