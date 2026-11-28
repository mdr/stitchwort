-- `import N (..)` brings every name declared directly in `N`, below the
-- names imported one by one. `length` is in both namespaces, so it is
-- written in full.
import List (..)
import Text (..)
import Std (List, Text)

def total (xs: List Nat): Nat := sum (map (filter (reverse xs) (x => not (x == 0))) (x => x + 1))

test "wildcard names" := total [1, 0, 2] == 5
test "the same name from two namespaces, in full" := List.length [1, 2] + Text.length "abc" == 5
test "split" := List.length (split "a,b" ',').toList == 2
