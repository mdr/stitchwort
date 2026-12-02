-- Matches on a tally's fields.
namespace Voting
import Counts (Tally)
import Std (Nat)

def yesOf: Tally -> Nat
  | { yes, .. } => yes
