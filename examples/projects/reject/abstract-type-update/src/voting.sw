-- Updates a tally's field.
namespace Voting
import Counts (Tally)
import Std (Nat)

def reset (tally: Tally): Tally := { tally | yes = 0 }
