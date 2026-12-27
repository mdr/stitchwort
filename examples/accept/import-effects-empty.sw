-- `Effects` has a constructor `Empty` that only the library can name, so
-- importing the type leaves `Empty` to what else is called that.
import Std (Empty, Nat)
import Std.Effect (Effects)

def nothing (x: Empty): Nat := 0

def Row: Type 1 := Effects
