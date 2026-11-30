-- expect-error: E-TYPE-MISMATCH
-- Without `with literals`, a numeral beside a quantity isn't one: the note
-- says to write the constructor.
import Std (Nat)

type Seconds = new Nat with arithmetic

def later (s: Seconds): Seconds := s + 1
