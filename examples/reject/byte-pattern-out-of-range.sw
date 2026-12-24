-- expect-error: E-BYTE-LITERAL
-- A number pattern on a `Byte` must be a byte: at most 255.
import Std (Byte)

def isEnd: Byte → Bool
  | 0 => True
  | 256 => True
  | _ => False
