-- expect-error: E-INSTANCE-NONE
-- `VectorSpace d k` takes the field of `k` as an `auto` parameter, so a
-- generic use asks for the field too, before the space
-- (docs/proposals/multi-parameter-interfaces.md §5.5). The note says so.

import Std (VectorSpace)

def same [auto space: VectorSpace d k] (x: d): d := x
