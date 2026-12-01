-- expect-error: E-TYPE-MISMATCH
-- Ranges are of numbers (`Nat` and `Int`); text has none.
import Std (List, Nat, Text)

def letters: List Nat := "a" ..< "z"
