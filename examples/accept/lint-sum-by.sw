-- expect-warning: L-SUM-BY
-- A `map` straight into a `sum`, in each spelling and on each type that has
-- `sumBy`: one pass is `xs.sumBy f`, with no intermediate list. The lint
-- `sum-by` (a hint) says so, and its fix is proved equal by `List.sumMap`.
import Std (Int, List, Map, Nat, NonEmptyList, Set, Vec)

def dotted (xs: List Nat): Nat := (xs.map (x => x * x)).sum

def piped (xs: List Nat): Nat := xs.map (x => x + 1) |> .sum

def allPiped (xs: List Nat): Nat := xs |> .map (x => x + 2) |> .sum

def section (xs: List Nat): Nat := (xs.map Nat.Succ).sum

def generic (xs: List Nat): Int := (xs.map Nat.toInt).sum

def nonEmpty (xs: NonEmptyList Nat): Nat := (xs.map (x => x * 3)).sum

def vector (v: Vec Nat 3): Nat := v.map (x => x * 2) |> .sum

def applied (xs: List Nat): Nat := List.sum (xs.map (x => x * 4))

def pipedIntoSum (xs: List Nat): Nat := xs.map (x => x + 5) |> List.sum

def appliedInt (xs: List Nat): Int := List.sum (xs.map Nat.toInt)

-- The list of a `Set` or a `Map`, summed as `Nat`s: the fix skips the list.
def ofSet (s: Set Nat): Nat := (s.toList.map (x => x + 1)).sum

def ofMap (m: Map Nat Nat): Nat := m.toList.map (entry => entry.fst + entry.snd) |> .sum

-- A `Nat` sum over a `Set` or a `Map` skips the list: the fix writes the
-- container's own `sumBy` (`Set.sumByToList`, `Map.sumByToList`).
def setTotal (s: Set Nat): Nat := (s.toList.map (x => x * 7)).sum

def mapTotal (m: Map Nat Nat): Nat := (m.toList.map (entry => entry.fst * entry.snd)).sum

-- Not the container's own: the sum is an `Int`, or the function isn't a
-- lambda over the pair's parts. The fix keeps the list.
def setInts (s: Set Nat): Int := (s.toList.map Nat.toInt).sum

def mapOpaque (m: Map Nat Nat) (weight: (Nat, Nat) -> Nat): Nat := (m.toList.map weight).sum

-- The prefix call, `List.map xs f`, as the dotted form.
def prefixed (xs: List Nat): Nat := List.sum (List.map xs (x => x * 6))
