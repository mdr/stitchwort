-- Outside the home: only `Tally`'s functions and lemmas, and computing on values.
namespace Voting
import Counts (Tally, Shape)
import Std (List, Nat)

--| The tally of a list of votes.
def count: List Bool -> Tally
  | [] => Tally.empty
  | [vote, ..rest] => (count rest).vote vote

theorem countExample: (count [True, False, True]).yeses = 2 := byComputing

theorem lineExample: (Shape.line 3).length = 3 := byComputing

--| A proof about any votes goes through `Tally`'s lemmas.
theorem countTotal ∀ (votes: List Bool): (count votes).total = votes.length := match votes with
  | [] => byComputing
  | [vote, ..rest] => rewrite Tally.totalVote, countTotal rest

test "counting votes" := (count [True, True, False]).total == 3

test "a tally shows as its votes" := "${count [True, False]}" == "1 for, 1 against"
