-- expect-error: E-CASES

import Std (Empty, Option)

-- `cases` closes any goal when something in scope can't exist. An
-- `Option Empty` does exist: it is `None`. So nothing here is impossible
-- and `1 = 2` stays unproved.
theorem fromNone ∀ (o: Option Empty): 1 = 2 := cases
