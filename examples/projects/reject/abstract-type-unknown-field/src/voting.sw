-- Misnames a field of a tally.
namespace Voting
import Counts (Tally)
import Std (Nat)

def yesOf (tally: Tally): Nat := tally.yess
