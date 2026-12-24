-- A pass nobody outside may make, with lemmas whose statements show how it is made.
namespace Home
import Std (Nat, Exists)

abstract type Pass = | Token

--| An ordinary record of the home's, whose `pass` has a default.
type Ticket = { seat: Nat, pass: Pass := Token }

--| An ordinary indexed type of the home's: `Held` fixes the pass.
type Holds: Pass → Type = | Held: Holds Token

--| Ordinary types of the home's with a pass in their type, and values of them whose
--| types are stated with the constructor.
type Tagged (pass: Pass) = { n: Nat }

type Seat: Pass → Type = | Row (n: Nat): Seat Token

def aTag: Tagged Token := { n = 4 }

def aSeat: Seat Token := Row 5

def tagWith (n m: Nat): Tagged Token := { n = n + m }

interface Entry (a: Type) = { entry: a }

instance Pass.instEntry: Entry Pass := { entry = Token }

def Pass.use (pass: Pass) (n: Nat): Nat := n

def Pass.make: Pass := Token

theorem Pass.shown: Pass.use Token 0 = Pass.use Token 0 := byComputing

theorem Pass.makeIs: Pass.make = Token := byComputing
