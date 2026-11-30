-- expect-error: E-TYPE-MISMATCH
-- A quantity times a quantity isn't one: `Seconds` times `Seconds` would be
-- seconds squared (docs/proposals/microtypes-2.md §4 (b)).
import Std (Nat)

type Seconds = new Nat with arithmetic

def area (a b: Seconds): Seconds := a * b
