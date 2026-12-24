-- expect-error: E-CASES

import Std (Empty, Option)

type Holder = { e: Option Empty, n: Nat }

-- Taking `h` apart gives an `Option Empty` and a `Nat`, both of which
-- exist: `{ e = None, n = 1 }` is a `Holder` whose `n` isn't `0`.
theorem noCount ∀ (h: Holder): h.n = 0 := cases
