-- expect-error: E-TYPE-MISMATCH
-- A `_` is not a function's argument: the note gives the section that was
-- meant, `(== path)`. (SW-9294)
import Std (List, Text)

def has (path: Text) (paths: List Text): Bool := paths.any (_ == path)
