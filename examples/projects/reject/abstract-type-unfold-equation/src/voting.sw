-- Rewrites with a sealed function's generated equation.
namespace Voting
import Counts (Tally)
import Std (Nat)

theorem emptyYeses: Tally.empty.yeses = 0 := rewrite Tally.empty.unfold
