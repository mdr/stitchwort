--| What a colour's index costs, for day 2's time bounds
--| (docs/proposals/aoc-2026-bounds.md): a constant, at every colour. `Color.count`
--| is a constant (a `Nat`, not a function), so it has no `time` and counts nothing.

namespace Aoc.Year2026.Day02.Proofs
import Aoc.Year2026.Day02 (..)
import Std (Nat)

--| `Color.index` is one call, whichever colour it is given.
theorem Color.indexTime ∀ (color: Color): Color.index.time color = 1 := cases color
