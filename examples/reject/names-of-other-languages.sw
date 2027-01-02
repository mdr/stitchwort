-- Names that other languages have for what the library names otherwise (SW-9416).
-- expect-error: E-UNKNOWN-FIELD
import Std (Eq, List, Nat, Option, Show, Text)

def first (xs: List Nat): Option Nat := xs.at 0

def source (text: Text): Text := text.toSource

theorem turned ∀ (x y: Nat) (same: x = y): y = x := same.symm
