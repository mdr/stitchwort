-- Unfolds a sealed function to prove something about a variable.
namespace Voting
import Counts (Tally)
import Std (Nat)

theorem yesesVoteFalse ∀ (tally: Tally): (tally.vote False).yeses = tally.yeses unfolding Tally.vote, Tally.yeses :=
  byComputing
