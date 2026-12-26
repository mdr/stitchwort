-- expect-error: E-AUTO-FALSE
-- A condition with a name is said by its name, not by what it computes
-- (SW-8565): a day the calendar hasn't got, and too many decimals.
namespace Probe
import Std (Date, Int, Nat, Rat)

type Decimal (scale: Nat) = { units: Int }

def Decimal.holds (scale: Nat) (value: Rat): Bool := (value * (Nat.pow 10 scale).toRat).isInteger

def Decimal.of [scale: Nat] (value: Rat) [auto exact: Decimal.holds scale value = True]: Decimal scale :=
  { units = (value * (Nat.pow 10 scale).toRat).num }

def price: Decimal 2 := Decimal.of 12.505

def due: Date := Date.of 2026 2 30
