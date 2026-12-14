-- expect-error: E-TYPE-MISMATCH
-- `traverse` needs a callback that returns a monad's container (`Option`,
-- `Result`, `List`); `other r` is a bare `Nat`, and no `Monad` instance makes
-- the call's type `List Nat`. Guessing the instance from the expected type
-- tries each `Monad` instance's own type, so this is a type mismatch, not a
-- crash (SW-6932).
import Std (Fail)

type Region = { size: Nat }

def other (region: Region): Nat := region.size

def bare (rs: List Region): {Fail} List Nat := rs.traverse (r => other r)
