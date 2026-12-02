-- Computes with a sealed function on a variable: stuck, so a lemma is needed.
namespace Voting
import Counts (Tally)
import Std (Nat)

theorem yesesVoteFalse ∀ (tally: Tally): (tally.vote False).yeses = tally.yeses := byComputing
