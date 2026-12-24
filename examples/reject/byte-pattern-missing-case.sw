-- expect-error: E-NONEXHAUSTIVE
-- Number patterns on a `Byte` don't cover it without an arm for the rest.
import Std (Byte)

def isBreak: Byte → Bool
  | 10 => True
  | 13 => True
