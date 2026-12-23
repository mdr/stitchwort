-- Takes the abstract voter apart in a pattern of an ordinary record.
namespace Voting
import Counts (Tally, Voter, Count)
import Std (Nat)

def opener: Count -> Nat
  | { opened = Voter n, .. } => n
