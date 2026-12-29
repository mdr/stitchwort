-- Two abstract types, a record and a `new` type.
namespace Counts
import Std (Nat)

--| Votes for and against.
abstract type Tally = { yes: Nat, no: Nat }

--| A voter's number.
abstract type Voter = new Nat

def Tally.empty: Tally := { yes = 0, no = 0 }

def Voter.numbered (n: Nat): Voter := Voter n
