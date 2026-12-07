-- expect-error: E-TYPE-MISMATCH
-- A `Rat` never mixes with a `Float`, and a decimal next to one is a `Rat`,
-- so the `Float` operand is the mismatch (docs/proposals/rat-literals.md §3-§4).
import Std (Rat, Float)

def shift (r: Rat) (f: Float): Rat := r + f * 0.5
