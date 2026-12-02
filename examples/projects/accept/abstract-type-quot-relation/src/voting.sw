-- Compares two closed quotient values whose relations differ until the
-- home's functions unfold.
namespace Voting
import Counts (Tally, SameY)
import Std (Quot)

type TBox = { q: Quot Tally SameY }

theorem relUnfolds: ({ q = Tally.empty.wrap }: TBox) = { q = Quot.mk Tally.empty } := byComputing
