-- expect-error: E-NOT-A-RECORD
-- An ability row is written on a result type. On its own after `=>` the
-- braces are a record literal, here applied to `a`; `() → {e} a` is how a
-- type of computations is written.

def Computation: Type → Type := a => {e} a
