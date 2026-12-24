-- expect-error: E-NONEXHAUSTIVE
-- (d) A match on a `Byte` inside something larger, with a case missing: what
-- does each message suggest?
import Std (Byte, Nat)

type Header = { kind: Byte, length: Nat }

def inList: List Byte → Nat
  | [] => 0
  | [10, .._] => 1
  | [_, 13, .._] => 2

def inTuple: Pair Byte Byte → Nat
  | (0, _) => 0
  | (_, 0) => 1

def inRecord: Header → Nat
  | { kind = 1, .. } => 0
  | { kind = 2, length = 0 } => 1

def inOption: Option Byte → Nat
  | Some 0 => 0
  | None => 1

def bare: Byte → Nat
  | 0 => 0
  | { value = 1, .. } => 1

def nestedOption: Option (Option Byte) → Nat
  | Some (Some 7) => 0
  | None => 1
