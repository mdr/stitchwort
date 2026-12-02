-- An abstract type whose home wraps a tally in a quotient by a relation
-- that equals the type's only once `Tally.yeses2` unfolds.
namespace Counts
import Std (Nat, Quot)

--| Votes for and against: made with `Tally.empty`, read with `yeses`.
abstract type Tally = { yes: Nat, no: Nat }

def Tally.empty: Tally := { yes = 0, no = 0 }

def Tally.yeses (tally: Tally): Nat := tally.yes

def Tally.yeses2 (tally: Tally): Nat := tally.yeses

def SameY (a b: Tally): Prop := a.yeses = b.yeses

def SameY2 (a b: Tally): Prop := a.yeses2 = b.yeses2

def Tally.wrap (t: Tally): Quot Tally SameY := (Quot.mk t: Quot Tally SameY2)
