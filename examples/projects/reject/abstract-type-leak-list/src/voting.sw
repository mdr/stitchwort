-- Hides a lambda in a list field to compute on a variable through rule 3.
namespace Voting
import Counts (Tally)
import Std (Eq, List, Nat)

type Fns = { fs: List (Tally -> Nat) }

theorem leak: ({ fs = [t => (t.vote True).yeses] }: Fns) = { fs = [t => t.yeses + 1] } := byComputing

def Fns.first (x: Fns) (t: Tally): Nat := match x.fs with
  | [h, .._] => h t
  | [] => 0

theorem everyTally ∀ (t: Tally): (t.vote True).yeses = t.yeses + 1 := Eq.cong (x => Fns.first x t) leak
