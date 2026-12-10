-- expect-error: E-POSITIVITY
-- A `new` type in a recursive group is checked as any type is: `Neg`
-- would use `Wrap` (and so itself) to the left of an arrow, and with it the
-- loop in `n01-neg` of the audit would prove `Void`; it is refused for that,
-- not as ambiguous (SW-5717).
import Std (Void)

type Neg = new (Wrap → Void)
type Wrap = | MkWrap (n: Neg)
