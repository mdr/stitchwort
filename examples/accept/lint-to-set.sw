-- expect-warning: L-TO-SET
-- `Set.fromList xs` and `Map.fromList xs`, on a list that isn't a literal,
-- are `xs.toSet` and `xs.toMap`: the lint `to-set` says so, and its fix
-- writes them (`List.toSet` is defined as `Set.fromList`, so the new term
-- converts to the old). After a `|>` the method section `.toSet` does.
import Std (List, Nat, Map, Set)

def distinct (numbers: List Nat): Set Nat := Set.fromList numbers

def squares (numbers: List Nat): Map Nat Nat := Map.fromList (numbers.map (n => (n, n * n)))

def piped (numbers: List Nat): Set Nat := numbers.map (n => n + 1) |> Set.fromList
