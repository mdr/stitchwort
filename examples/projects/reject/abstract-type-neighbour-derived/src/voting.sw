-- Tries to see the voter's number through the derived `==` of an ordinary record.
namespace Voting
import Counts (Tally, Voter, Ballot)
import Std (Nat)

theorem sameVoter ∀ (n: Nat): (({ voter = Voter.numbered n }: Ballot) == { voter = Voter.numbered n }) = True :=
  byComputing
