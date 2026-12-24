-- expect-error: E-NONEXHAUSTIVE
-- (d) The same shapes written without number patterns on a `Byte`, which the
-- baseline also accepts as patterns: what it says about them, to compare.
import Std (Byte, Nat)

type Header = { kind: Nat, length: Nat }

def inList: List Byte → Nat
  | [] => 0
  | [{ value = 10, .. }, .._] => 1
  | [_, { value = 13, .. }, .._] => 2

def inTuple: Pair Byte Byte → Nat
  | ({ value = 0, .. }, _) => 0
  | (_, { value = 0, .. }) => 1

def inRecord: Header → Nat
  | { kind = 1, .. } => 0
  | { kind = 2, length = 0 } => 1

def chars: List Char → Nat
  | [] => 0
  | ['a', .._] => 1
  | [_, 'b', .._] => 2

def charPair: Pair Char Char → Nat
  | ('a', _) => 0
  | (_, 'a') => 1
