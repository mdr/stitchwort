-- Reads a tally's field.
namespace Voting
import Counts (Tally)
import Std (Nat)

def yesOf (tally: Tally): Nat := tally.yes
