-- Takes both apart, each by a name that isn't its constructor's.
namespace Voting
import Counts (Tally, Voter as Elector)
import Std (Nat)

def renamed: Elector → Nat
  | Elector n => n

def qualified: Elector → Nat
  | Counts.Voter n => n

def record: Tally → Nat
  | Tally { yes, .. } => yes
