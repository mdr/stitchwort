-- expect-warning: W-ARRAY-COPY
-- A callback's parameter changed where the function calling the callback
-- may keep the array it passes: `keepAndChange` reads `array` again after
-- calling `change`, so the change copies (docs/codes/W-ARRAY-COPY.md).
-- `foldLeft`, which passes its accumulator on and never uses it again,
-- gives no warning (`array-copy-none.sw`).
import Std (Array, Nat)

def keepAndChange (change: Array Nat → Array Nat) (array: Array Nat): Nat := (change array).size + array.size

def viaKept (array: Array Nat): Nat := keepAndChange (a => a.set 0 1) array
