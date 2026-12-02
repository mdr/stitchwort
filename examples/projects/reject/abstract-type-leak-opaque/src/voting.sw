-- Hides a lambda as the argument of an opaque call to compute on a variable.
namespace Voting
import Counts (Tally)
import Std (Nat)

opaque def hold (f: Tally -> Nat): Nat := 0

theorem leak: hold (t => (t.vote True).yeses) = hold (t => t.yeses + 1) := byComputing
