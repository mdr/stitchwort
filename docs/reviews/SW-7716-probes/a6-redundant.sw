-- (a) Arms that can't be reached: each is reported, and no other.
import Std (Byte, Nat)

def twice: Byte → Nat
  | 10 => 1
  | 13 => 2
  | 10 => 3
  | _ => 4

def afterRecord: Byte → Nat
  | { value = 10, .. } => 1
  | 10 => 2
  | 11 => 3
  | _ => 4

def afterRest: Byte → Nat
  | _ => 4
  | 10 => 2

def inOr: Byte → Nat
  | 10 | 13 => 1
  | 13 | 14 => 2
  | 13 => 5
  | _ => 3
