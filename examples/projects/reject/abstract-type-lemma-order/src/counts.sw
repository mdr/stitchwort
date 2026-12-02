-- The abstract type the other file reaches into.
namespace Counts
import Std (Nat)

--| Votes for and against: made with `Tally.empty` and `vote`, read with `yeses`.
abstract type Tally = { yes: Nat, no: Nat }

def Tally.empty: Tally := { yes = 0, no = 0 }

def Tally.vote (tally: Tally) (choice: Bool): Tally :=
  if choice then { tally | yes = tally.yes + 1 } else { tally | no = tally.no + 1 }

def Tally.yeses (tally: Tally): Nat := tally.yes

theorem Tally.yesesEmpty: Tally.empty.yeses = 0 := byComputing

theorem Tally.yesesVoteTrue ∀ (tally: Tally): (tally.vote True).yeses = tally.yeses + 1 := byComputing
