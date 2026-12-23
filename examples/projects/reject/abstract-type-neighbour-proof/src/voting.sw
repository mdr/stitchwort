-- Computes with a sealed function on a variable, read from an ordinary record.
namespace Voting
import Counts (Tally, Voter, Count)
import Std (Nat)

theorem yesesVote ∀ (count: Count): (count.tally.vote True).yeses = count.tally.yeses + 1 := byComputing
