-- A home with two abstract types and, after them, a record, a union, a `new`
-- type, a recursive type, an ability and a record that holds an abstract type.
namespace Counts
import Std (Nat, DecEq, Decidable, Eq, Show)

--| Votes for and against. Abstract: made with `Tally.empty` and `vote`.
abstract type Tally = { yes: Nat, no: Nat }

--| A voter's number, hidden too.
abstract type Voter = new Nat

--| Where a vote was cast: an ordinary record.
type Booth = { room: Nat, desk: Nat }

--| How a vote arrived: an ordinary union.
type Route = | InPerson (booth: Booth) | ByPost

--| A count of spoilt papers: an ordinary `new` type.
type Spoilt = new Nat

--| The rounds of a count, the latest first: an ordinary recursive type.
type Rounds = | Start | Then (round: Nat) (earlier: Rounds)

--| Asking who is voting.
ability Asks where
  nextVoter: () -> {Asks} Nat

def Tally.empty: Tally := { yes = 0, no = 0 }

def Tally.vote (tally: Tally) (choice: Bool): Tally :=
  if choice then { tally | yes = tally.yes + 1 } else { tally | no = tally.no + 1 }

def Tally.yeses (tally: Tally): Nat := tally.yes

def Tally.noes (tally: Tally): Nat := tally.no

instance Tally.instShow: Show Tally := Show.fromText (tally => "${tally.yeses} for, ${tally.noes} against")

def Voter.numbered (n: Nat): Voter := Voter n

def Voter.number (voter: Voter): Nat := voter.value

--| Voters are the same exactly when their numbers are.
instance Voter.instDecEq: DecEq Voter := {
  decide = a b =>
    if h: a.value = b.value then Decidable.yes (Voter.ext a b h) else Decidable.no (e => h (Eq.cong (.value) e))
}

--| One vote: an ordinary record that holds the abstract voter, so its derived
--| `==` compares voters with the home's instance.
type Ballot = { voter: Voter, route: Route }

--| A count in progress: an ordinary record that holds the abstract tally.
type Count = { tally: Tally, spoilt: Spoilt, route: Route }

def Count.start: Count := { tally = Tally.empty, spoilt = Spoilt 0, route = ByPost }

def Count.vote (count: Count) (choice: Bool): Count := { count | tally = count.tally.vote choice }

--| How many rounds there were.
def Rounds.length: Rounds -> Nat
  | Start => 0
  | Then _ earlier => earlier.length + 1

--| The asked voter, as a `Voter`.
def asked: () -> {Asks} Voter
  | () => Voter.numbered (nextVoter ())

theorem Tally.yesesVote ∀ (tally: Tally) (choice: Bool):
    (tally.vote choice).yeses = if choice then tally.yeses + 1 else tally.yeses :=
  cases choice

theorem Count.voteKeepsRoute ∀ (count: Count) (choice: Bool): (count.vote choice).route = count.route := byComputing

--| `Count.vote` is the home's function, so it is sealed outside like the
--| abstract types' own: this lemma is how other namespaces reason about it.
theorem Count.yesesVote ∀ (count: Count): (count.vote True).tally.yeses = count.tally.yeses + 1 :=
  Tally.yesesVote count.tally True

theorem Voter.numberNumbered ∀ (n: Nat): (Voter.numbered n).number = n := byComputing

test "the ordinary types compare and show in the home" :=
  ({ room = 1, desk = 2 }: Booth) == { room = 1, desk = 2 }
    && InPerson { room = 1, desk = 2 } != ByPost
    && Spoilt 2 == Spoilt 2
    && Then 1 Start != Start
    && "${Spoilt 2}" != ""

test "a ballot compares by its voter's own instance" :=
  ({ voter = Voter.numbered 1, route = ByPost }: Ballot) == { voter = Voter.numbered 1, route = ByPost }
    && ({ voter = Voter.numbered 1, route = ByPost }: Ballot) != { voter = Voter.numbered 2, route = ByPost }
