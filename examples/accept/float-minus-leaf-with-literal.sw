-- An operand with a literal inside decides the type before a minus sign
-- does when its type is already `Float` (D3943, amending D732): with
-- nothing else to go on, this is a `Float` group, not an `Int` one.
import Std (Float)

def same: Bool := -(Float.abs 1.5) == -(Float.abs 2.5)
