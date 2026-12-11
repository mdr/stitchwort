-- expect-warning: L-SUM-BY
-- A `map` straight into a `sum`, in each spelling and on each type that has
-- `sumBy`: one pass is `xs.sumBy f`, with no intermediate list. The lint
-- `sum-by` (a hint) says so, and its fix is proved equal by `List.sumMap`.
import Std (Int, List, Nat, NonEmptyList, Vec)

def dotted (xs: List Nat): Nat := (xs.map (x => x * x)).sum

def piped (xs: List Nat): Nat := xs.map (x => x + 1) |> .sum

def allPiped (xs: List Nat): Nat := xs |> .map (x => x + 2) |> .sum

def section (xs: List Nat): Nat := (xs.map Nat.Succ).sum

def generic (xs: List Nat): Int := (xs.map Nat.toInt).sum

def nonEmpty (xs: NonEmptyList Nat): Nat := (xs.map (x => x * 3)).sum

def vector (v: Vec Nat 3): Nat := v.map (x => x * 2) |> .sum
