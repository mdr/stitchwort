-- A named condition on numbers written out is decided once their type is known,
-- as one without a name is: where nothing says it, it is `Nat` (SW-9452).
import Std (List, Nat, Int, Bool)

test "every one is small" := if h: (∀ (n ∈ [1, 2]) => n < 3) then True else False

test "some are equal" := if h: (∃ (n ∈ [1, 2]) => n = 2) then True else False

def below (n: Int) (small: ∀ (m ∈ [1, n]) => m < 3): Int := n

def used (n: Int): Int := if h: (∀ (m ∈ [1, n]) => m < 3) then below n h else 0

test "the type comes from what is beside them" := used (-4) == -4 ∧ used 7 == 0
