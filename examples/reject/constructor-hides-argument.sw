-- expect-error: E-TYPE-MISMATCH
-- The file's `Left` hides `Either`'s, so a match on an `Either` reads both
-- arms as a `Turn`'s: the error says so, and how to write the other.
import Std (Either)

type Turn = | Left (steps: Nat) | Right (steps: Nat)

def size (e: Either Nat Text): Nat := match e with
  | Left n => n
  | Right t => 0
