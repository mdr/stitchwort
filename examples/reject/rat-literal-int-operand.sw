-- expect-error: E-TYPE-MISMATCH
-- A `Rat` never mixes with an `Int`: the note names `.toRat`
-- (docs/proposals/rat-literals.md §3).
import Std (Rat)

def shift (r: Rat) (n: Int): Rat := r + n
