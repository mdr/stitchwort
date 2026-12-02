-- Hides a lambda behind a synonym to compute on a variable through rule 3.
namespace Voting
import Counts (Tally)
import Std (Nat)

type Fn = Tally -> Nat

type Box = { f: Fn }

theorem leak: ({ f = t => (t.vote True).yeses }: Box) = { f = t => t.yeses + 1 } := byComputing
