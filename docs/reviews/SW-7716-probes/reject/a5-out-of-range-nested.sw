-- expect-error: E-BYTE-LITERAL
-- (a) A number above 255 nested in other patterns, and a negative one.
import Std (Byte, Nat)

def inList: List Byte → Nat
  | [0, 256, .._] => 1
  | _ => 0

def inOr: Byte → Nat
  | 1 | 300 => 1
  | _ => 0

def inOption: Option (Pair Byte Nat) → Nat
  | Some (1000, 1000) => 1
  | _ => 0

def negative: Byte → Nat
  | -1 => 1
  | _ => 0
