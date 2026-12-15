-- expect-error: E-REWRITE-NOTHING
-- An `if` on a `Bool` test whose arms need the test's equation (here for
-- `Sq.odd`) is lifted out as a `match` helper, so the inner `side == 1` is
-- in the helper's `True` arm, not in the goal, and the third rule finds
-- nothing until the outer test is split (AoC 2026 day 6's `getSquare`,
-- SW-7025). A note says the arms are out of the search's reach.
import Std (Bool, DecEq, Nat, Option, Set, Void)

type Sq = { side: Nat, odd: side % 2 = 1 }

type Bag = { items: Set Nat }

def Bag.get (bag: Bag): Option Sq :=
  let count := bag.items.size
  let side := count.sqrt
  if side * side != count then None
  else if side % 2 == 1 then if side == 1 then None else Some { side }
  else None

theorem getOk ∀ (bag: Bag) (side: Nat)
    (count: bag.items.size = side * side)
    (odd: side % 2 = 1)
    (wide: 3 ≤ side):
    ∃ (sq: Sq) => bag.get = Some sq ∧ sq.side = side :=
  rewrite count, Nat.sqrtMul side, DecEq.falseOfNe (arithmetic: side ≠ 1) then
    match isOdd: side % 2 == 1 with
      | True => rewrite DecEq.neSelf (side * side) then Witness _ (Both byComputing byComputing)
      | False => Void.impossible (DecEq.soundFalse _ _ isOdd odd)
