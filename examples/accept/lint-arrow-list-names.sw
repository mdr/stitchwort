-- expect-warning: L-ARROW-LIST
-- The hint `arrow-list` quotes the block's own names and expressions in
-- the comprehension it suggests: here `[for item in items => item.size]`,
-- and for the second, a generator over a bracketed source with a guard.
-- A block with a `let` line between its arrows has nothing to quote and
-- keeps the template wording.
import Std (List, Nat)

def sizes (items: List (List Nat)): List Nat :=
  let item <- items
  [item.length]

def smallPairs (lows highs: List Nat): List (Nat, Nat) :=
  let low <- lows
  let high <- highs.reverse
  if low < high then [(low, high)] else []

def shifted (rows: List Nat): List Nat :=
  let row <- rows
  let next := row + 1
  List.replicate next row
