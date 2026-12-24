-- (c) Is `++` on `Bytes` the native append when the program runs? Two
-- pieces of 4,000,000 bytes joined 20 times over: quick if it is one copy
-- into a new buffer each time, very slow as a list of `Byte`s.
import Std (Bytes, IO, Nat, Text)

def grow: (times: Nat) → (piece acc: Bytes) → Nat
  | 0, _, acc => acc.length
  | Succ k, piece, acc => grow k piece (if k % 2 == 0 then piece ++ piece else acc)

def main(): {IO} () :=
  let piece := (Text.repeat "x" 4000000).utf8
  let joined := piece ++ piece
  IO.print "${joined.length} ${grow 20 piece joined} ${(joined.slice 3999999 4000001).toNats}"
