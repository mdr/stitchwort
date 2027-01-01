-- What the goal itself waits for is split before what the facts beside it do,
-- and of those the ones about the goal's own variables. In each of these the
-- other facts leave two cases open apiece, which is over 64 of them together.
-- (SW-9357, SW-8686)
import Std (List, Nat, Option)

type Shop = {
  jobs: List Nat,
  parts: List Nat,
  owners: List Nat,
  orders: List Nat,
  visits: List Nat,
  bills: List Nat,
  charges: List Nat
}

type Open (shop: Shop): Prop = {
  jobs: shop.jobs.head.isSome,
  parts: shop.parts.head.isSome,
  owners: shop.owners.head.isSome,
  orders: shop.orders.head.isSome,
  visits: shop.visits.head.isSome,
  bills: shop.bills.head.isSome,
  charges: shop.charges.head.isSome
}

def note (late: Bool): List Nat := if late then [1, 2] else [1]

-- `0 < (note late).length` waits for `late`, and for no list of the shop.
theorem noted ∀ (shop: Shop) (isOpen: Open shop) (late: Bool): (note late).length > 0 := cases

def kept (late: Bool) (n: Nat): Option Nat := if late then None else Some n

def choose (left: Bool) (x y: Nat): Nat := if left then x else y

-- Only `isKept` is about `n` and `found`. It is the first fact of eight, and
-- facts are otherwise followed from the last.
theorem keptSame ∀ (n found: Nat) (late a b c d e f g: Bool) (x y: Nat)
    (isKept: kept late n = Some found)
    (isA: choose a x y = 5)
    (isB: choose b x y = 5)
    (isC: choose c x y = 5)
    (isD: choose d x y = 5)
    (isE: choose e x y = 5)
    (isF: choose f x y = 5)
    (isG: choose g x y = 5):
    n = found :=
  cases
