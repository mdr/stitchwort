-- Compares two tallies field by field, with the generated `Tally.ext`.
namespace Voting
import Counts (Tally)
import Std (Nat)

theorem sameTally ∀ (a b: Tally) (same: a = b): a = b := Tally.ext a b ? ?
