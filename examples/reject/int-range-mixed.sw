-- expect-error: E-TYPE-MISMATCH
-- A range with an `Int` end is an `Int` range, so both ends are `Int`: a
-- `Nat` start doesn't become one, and the note names `.toInt`.
import Std (Int, List, Nat)

def span (a: Nat) (b: Int): List Int := a ..< b
