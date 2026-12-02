-- An abstract type's home: here its fields are read, built, updated and matched.
namespace Counts
import Std (Nat, Show)

--| Votes for and against. Abstract: outside `Counts` a tally is made with
--| `Tally.empty` and `vote` and read with `yeses`, `noes` and `total`.
abstract type Tally = { yes: Nat, no: Nat }

--| No votes yet.
def Tally.empty: Tally := { yes = 0, no = 0 }

--| One more vote, for when `choice` is `True`.
def Tally.vote (tally: Tally) (choice: Bool): Tally :=
  if choice then { tally | yes = tally.yes + 1 } else { tally | no = tally.no + 1 }

--| The votes for.
def Tally.yeses (tally: Tally): Nat := tally.yes

--| The votes against.
def Tally.noes: Tally -> Nat
  | { no, .. } => no

--| Every vote.
def Tally.total (tally: Tally): Nat := tally.yeses + tally.noes

theorem Tally.yesesEmpty: Tally.empty.yeses = 0 := byComputing

theorem Tally.yesesVote ∀ (tally: Tally) (choice: Bool):
    (tally.vote choice).yeses = if choice then tally.yeses + 1 else tally.yeses :=
  cases choice

theorem Tally.totalVote ∀ (tally: Tally) (choice: Bool): (tally.vote choice).total = tally.total + 1 :=
  cases choice then arithmetic

--| A tally, as the votes that make it.
instance Tally.instShow: Show Tally := Show.fromText (tally => "${tally.yeses} for, ${tally.noes} against")

--| A shape whose constructors are hidden too: outside `Counts` it is made
--| with `Shape.dot` and `Shape.line`, and measured with `length`.
abstract type Shape = | Dot | Line (size: Nat)

def Shape.dot: Shape := Dot

def Shape.line (size: Nat): Shape := Line size

def Shape.length: Shape -> Nat
  | Dot => 0
  | Line size => size
