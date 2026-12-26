--| A sketch of `Decimal` with its scale in the type, and an invoice's
--| rules proved over it (docs/proposals/exact-decimals.md).
namespace Probe

import Std (Int, List, Nat, Rat)

--| A whole number of 10^-scale: a `Decimal 2` counts hundredths.
type Decimal (scale: Nat) = { units: Int }

def Decimal.add [scale: Nat] (x y: Decimal scale): Decimal scale := { units = x.units + y.units }

instance Decimal.instAdd [scale: Nat]: Add (Decimal scale) := {
  add = Decimal.add,
  zero = { units = 0 },
  zeroAdd = x => cases,
  assoc = x y z => Decimal.ext _ _ arithmetic,
  comm = x y => Decimal.ext _ _ arithmetic
}

--| Whether a `Decimal scale` holds the number exactly. Named, so that the
--| error for `Decimal.of 12.505` says it and not the arithmetic.
def Decimal.holds (scale: Nat) (value: Rat): Bool := (value * (Nat.pow 10 scale).toRat).isInteger

--| The decimal a literal writes, refused when it has more decimals than
--| the scale: `Decimal.of 12.50`.
def Decimal.of [scale: Nat] (value: Rat) [auto exact: Decimal.holds scale value = True]: Decimal scale :=
  { units = (value * (Nat.pow 10 scale).toRat).num }

def Decimal.sum [scale: Nat] (xs: List (Decimal scale)): Decimal scale := { units = xs.sumBy (.units) }

type Rounding = | HalfAway | TowardZero

--| `n / d` as a whole number: `HalfAway` to the nearest, a half going away
--| from 0 (PostgreSQL's `round`, Java's `HALF_UP`); `TowardZero` drops the
--| rest. `d` is positive.
def Rounding.divide (rounding: Rounding) (n: Int) (d: Nat): Int := match rounding with
  | HalfAway => if 0 ≤ n then (2 * n + d.toInt) / (2 * d.toInt) else 0 - (2 * (0 - n) + d.toInt) / (2 * d.toInt)
  | TowardZero => Int.tdiv n d.toInt

--| The product at the scale asked for, rounded as `rounding` says when
--| that scale is smaller than the two scales together.
def Decimal.times [a b: Nat] (x: Decimal a) (y: Decimal b) (to: Nat) (rounding: Rounding): Decimal to :=
  if a + b ≤ to then { units = x.units * y.units * (Nat.pow 10 (to - (a + b))).toInt }
  else { units = rounding.divide (x.units * y.units) (Nat.pow 10 (a + b - to)) }

type Line = { quantity: Decimal 3, price: Decimal 2 }

def vatRate: Decimal 2 := Decimal.of 0.20

def Line.net (line: Line): Decimal 2 := line.quantity.times line.price (to := 2) HalfAway

def Line.vat (line: Line): Decimal 2 := line.net.times vatRate (to := 2) HalfAway

def Line.gross (line: Line): Decimal 2 := line.net + line.vat

def total (lines: List Line): Decimal 2 := Decimal.sum (lines.map .gross)

test "1.25 hours at 99.99 is 124.99 and 25.00 VAT" :=
  let line: Line := { quantity = Decimal.of 1.25, price = Decimal.of 99.99 }
  line.net.units == 12499 ∧ line.vat.units == 2500 ∧ (total [line, line]).units == 29998

--| Rounding to the nearest is within half of the divisor, here 1000.
theorem Rounding.halfAwayNear ∀ (n: Int):
    2 * n - 1000 ≤ 2000 * HalfAway.divide n 1000 ∧ 2000 * HalfAway.divide n 1000 ≤ 2 * n + 1000 :=
  cases then arithmetic

--| A line's net is within half a cent of quantity times price.
theorem Line.netNear ∀ (line: Line):
    2 * (line.quantity.units * line.price.units) - 1000 ≤ 2000 * line.net.units
      ∧ 2000 * line.net.units ≤ 2 * (line.quantity.units * line.price.units) + 1000 :=
  Rounding.halfAwayNear (line.quantity.units * line.price.units)

--| What an invoice comes to is the sum of what its lines print.
theorem totalCons ∀ (line: Line) (lines: List Line):
    (total [line, ..lines]).units = line.gross.units + (total lines).units :=
  List.sumByCons (lines.map .gross) line.gross (.units)

--| A payment within what is left never takes the paid amount past the total.
theorem neverOverpaid ∀ (total paid payment: Decimal 2)
    (sofar: paid.units ≤ total.units)
    (within: payment.units ≤ total.units - paid.units):
    (paid + payment).units ≤ total.units :=
  arithmetic
