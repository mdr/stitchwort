-- expect-error: E-REFL
-- A hypothesis no input tried satisfies: every input is discarded, a list that
-- long is more than the search works out (SW-9376), nothing is found, and
-- nothing is said (acceptance test 7).
import Std (List)

theorem longLists (xs: List Nat) (h: List.length xs = 300): List.length xs = 0 := byComputing
