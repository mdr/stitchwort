-- expect-error: E-NONEXHAUSTIVE
-- A byte inside a list, a pair, an option or a constructor's argument shows
-- in a missing case as a number or `_`, never as its record's constructor,
-- and each suggested arm is one that can be pasted in.
import Std (Byte)

def inList: List Byte → Nat
  | [] => 0
  | [10, .._] => 1
  | [_, 13, .._] => 2

def inPair: Pair Byte Byte → Nat
  | (0, _) => 0
  | (_, 0) => 1

def inOption: Option Byte → Nat
  | Some 0 => 0
  | None => 1

type Frame = | Data (kind: Byte) (rest: List Byte) | End

def inCtor: Frame → Nat
  | Data 1 [] => 0
  | Data _ [2, .._] => 1
  | End => 2
