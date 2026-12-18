-- `import N (..)` brings every name declared directly in `N`, below the
-- names imported one by one. `length`, `map`, `filter` and `reverse` are in
-- both namespaces, so they are written in full.
import List (..)
import Text (..)
import Std (List, Text)

def total (xs: List Nat): Nat := sum (List.map (List.filter (List.reverse xs) (x => not (x == 0))) (x => x + 1))

test "wildcard names" := total [1, 0, 2] == 5
test "the same name from two namespaces, in full" := List.length [1, 2] + Text.length "abc" == 5
test "split" := (split "a,b" ',').length == 2
