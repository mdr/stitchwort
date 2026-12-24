-- expect-error: E-CASES

import Std (Empty, List)

-- A list of values of a type with none is the empty list, which exists.
theorem fromNoItems ∀ (xs: List Empty): 1 = 2 := cases
