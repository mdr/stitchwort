-- Hides two functions of tallies in a quotient, to compare them by computing.
namespace Voting
import Counts (Tally)
import Std (Nat, Quot)

def Same (f g: Tally -> Nat): Prop := f = g
def Fns: Type := Quot (Tally -> Nat) Same

theorem leak: (Quot.mk (t => (t.vote True).yeses): Fns) = (Quot.mk (t => t.yeses + 1): Fns) := byComputing
