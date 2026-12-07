-- expect-error: E-TYPE-MISMATCH
-- `Rat` has no `%`: its `/` is exact, so there is no remainder
-- (docs/proposals/rat-literals.md §5).
import Std (Rat)

def wrap (r: Rat): Rat := r % 2
