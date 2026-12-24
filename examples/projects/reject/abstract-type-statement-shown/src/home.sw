-- A pass nobody outside may make and a tally nobody outside may read, with
-- declarations whose statements show what they are made of.
namespace Home
import Std (Nat, List)

abstract type Pass = | Token

abstract type Tally = { yes: Nat, no: Nat }

--| An ordinary type of the home's whose constructor fixes the pass.
type Holds: Pass → Type = | Held: Holds Token

--| An ordinary record of the home's with a pass in its type.
type Tagged (pass: Pass) = { n: Nat }

type Mark = | Begin (pass: Pass) | End (pass: Pass)

type Mine = Holds Token

type Ticket = { seat: Nat, holds: Holds Token }

def Pass.use (pass: Pass) (n: Nat): Nat := n

def Pass.make: Pass := Token

def Tally.empty: Tally := { yes = 0, no = 0 }

def Tally.yeses (tally: Tally): Nat := tally.yes

theorem Pass.shown: Pass.use Token 0 = Pass.use Token 0 := byComputing

theorem Pass.makeIs: Pass.make = Token := byComputing

theorem Pass.listed: [Pass.make] = [Token] := byComputing

theorem Tally.yesesIs ∀ (tally: Tally): tally.yeses = tally.yes := byComputing

theorem Tally.emptyIs: Tally.empty = { yes = 0, no = 0 } := byComputing

--| A value whose type is stated with the constructor.
def aTag: Tagged Token := { n = 4 }
