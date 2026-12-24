-- expect-error: E-CASES

import Std (Empty)

-- A function out of a type with no values exists (there is exactly one),
-- so having one in scope makes nothing impossible.
theorem fromNoArguments ∀ (f: Empty -> Nat): 1 = 2 := cases
