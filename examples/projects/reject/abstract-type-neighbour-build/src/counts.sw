-- A home with ordinary types beside its abstract ones: the other file reaches
-- through them for the abstract types' insides.
namespace Counts
import Std (Nat, DecEq, Decidable, Eq)

--| Votes for and against: made with `Tally.empty` and `vote`, read with `yeses`.
abstract type Tally = { yes: Nat, no: Nat }

--| A voter's number.
abstract type Voter = new Nat

def Tally.empty: Tally := { yes = 0, no = 0 }

def Tally.vote (tally: Tally) (choice: Bool): Tally :=
  if choice then { tally | yes = tally.yes + 1 } else { tally | no = tally.no + 1 }

def Tally.yeses (tally: Tally): Nat := tally.yes

def Voter.numbered (n: Nat): Voter := Voter n

instance Voter.instDecEq: DecEq Voter := {
  decide = a b =>
    if h: a.value = b.value then Decidable.yes (Voter.ext a b h) else Decidable.no (e => h (Eq.cong (.value) e))
}

--| A count in progress: an ordinary record holding the abstract types.
type Count = { tally: Tally, opened: Voter }

def Count.start: Count := { tally = Tally.empty, opened = Voter.numbered 0 }

--| One vote: an ordinary record whose derived `==` compares voters by the instance above.
type Ballot = { voter: Voter }
