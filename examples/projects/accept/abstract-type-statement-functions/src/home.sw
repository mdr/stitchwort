-- A pass and a tally whose home keeps the lemmas that show what they are made of to
-- itself, and states the ones for others with its functions.
namespace Home
import Std (Nat)

abstract type Pass = | Token

abstract type Tally = { yes: Nat, no: Nat }

--| An ordinary record of the home's, whose `pass` has a default.
type Ticket = { seat: Nat, pass: Pass := Token }

--| An ordinary record of the home's with a pass in its type.
type Tagged (pass: Pass) = { n: Nat }

--| `Shown` can't be named outside; the fields the constructors share are ordinary.
type Visit = | Booked (seat: Nat) | Shown (seat: Nat) (tagged: Tagged Token)

--| `tagged` can't be read outside; `seat` can.
type Record = { seat: Nat, tagged: Tagged Token }

def Record.first: Record := { seat = 1, tagged = { n = 1 } }

interface Entry (a: Type) = { entry: a }

instance Pass.instEntry: Entry Pass := { entry = Token }

def Pass.use (pass: Pass) (n: Nat): Nat := n

def Pass.make: Pass := Token

def Tally.empty: Tally := { yes = 0, no = 0 }

def Tally.yeses (tally: Tally): Nat := tally.yes

--| Stated with the constructor: used in the home, hidden outside it.
theorem Pass.shown: Pass.use Token 0 = Pass.use Token 0 := byComputing

theorem Pass.makeIs: Pass.make = Token := byComputing

--| The same fact stated with `Pass.make`: for anyone.
theorem Pass.made: Pass.use Pass.make 0 = Pass.use Pass.make 0 := rewrite Pass.makeIs then Pass.shown

theorem Tally.yesesEmpty: Tally.empty.yeses = 0 := byComputing

--| A value whose type is stated with the home's function.
def aTag: Tagged Pass.make := { n = 4 }

test "the home uses its own lemmas and constructors" := Pass.use Token 1 == 1
