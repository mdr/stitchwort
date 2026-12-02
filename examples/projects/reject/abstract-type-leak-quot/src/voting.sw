-- Hides two functions of tallies in a quotient inside a record, to compare
-- them by computing.
namespace Voting
import Counts (Tally)
import Std (Nat, Quot)

def Same (f g: Tally -> Nat): Prop := f = g

type Box = { q: Quot (Tally -> Nat) Same }

theorem leak: ({ q = Quot.mk (t => (t.vote True).yeses) }: Box) = { q = Quot.mk (t => t.yeses + 1) } := byComputing
