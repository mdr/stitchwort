-- Outside the home: the ordinary types are built, read, matched and compared as
-- any type's are; the abstract ones are used through their functions.
namespace Voting
import Counts (Tally, Voter, Booth, Route, Spoilt, Rounds, Count, Ballot, Asks, asked)
import Std (Nat)

def Route.room: Route -> Nat
  | InPerson booth => booth.room
  | ByPost => 0

--| Answers every question with the same voter.
def always (n: Nat) (ask: () -> {Asks} Voter): Voter :=
  handle ask () with
    | return voter => voter
    | nextVoter (), resume => resume n

theorem boothsCompare: (({ room = 1, desk = 2 }: Booth) == { room = 1, desk = 2 }) = True := byComputing

theorem routesDiffer: (InPerson { room = 1, desk = 2 } == ByPost) = False := byComputing

theorem roundsCount: (Then 2 (Then 1 Start)).length = 2 := byComputing

--| A fact about any count, through the home's lemma.
theorem twoYeses ∀ (count: Count): ((count.vote True).vote True).tally.yeses = count.tally.yeses + 2 :=
  rewrite Count.yesesVote, Count.yesesVote then arithmetic

theorem ballotsCompare: (({ voter = Voter.numbered 1, route = ByPost }: Ballot)
      == { voter = Voter.numbered 1, route = ByPost })
      = True :=
  byComputing

test "a count is read and updated outside" :=
  { Count.start | spoilt = Spoilt 3 }.spoilt == Spoilt 3 && (Count.start.vote False).tally.noes == 1

test "the ability is handled outside" := (always 7 asked).number == 7

test "a count shows its tally" := "${Count.start.tally}" == "0 for, 0 against"
