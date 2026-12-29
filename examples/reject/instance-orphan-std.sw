-- expect-error: E-INSTANCE-ORPHAN
-- The library owns the interface and the type, and is named once (SW-8406).
import Std (Nat, Show)

instance mine: Show Nat := { show = n => "n" }
