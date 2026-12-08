-- expect-error: E-RAT-LITERAL
-- A decimal at `Rat` is exact, so an absurd exponent is refused as too
-- large to build, never rounded (docs/proposals/rat-literals.md §4); the
-- note points at `Float`.
import Std (Rat)

def huge: Rat := 1e99999999
