-- Builds the abstract tally by hand, inside an ordinary record of its home.
namespace Voting
import Counts (Tally, Voter, Count)
import Std (Nat)

def rigged: Count := { tally = { yes = 100, no = 0 }, opened = Voter.numbered 1 }
