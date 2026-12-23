-- Reads a field of the abstract tally, reached through an ordinary record's field.
namespace Voting
import Counts (Tally, Voter, Count)
import Std (Nat)

def peek (count: Count): Nat := count.tally.yes
