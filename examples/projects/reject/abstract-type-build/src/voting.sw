-- Builds a tally from its fields.
namespace Voting
import Counts (Tally)
import Std (Nat)

def zero: Tally := { yes = 0, no = 0 }
