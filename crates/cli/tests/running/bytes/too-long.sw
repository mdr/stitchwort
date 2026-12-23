-- More bytes than a `Bytes` can hold (2^32 - 1): 4,400 pieces of a megabyte
-- that share one buffer, so asking costs a megabyte and joining them would
-- cost over four gigabytes.
namespace BytesTooLong

import Std (Bytes, List, Nat, Text)

def main(): {IO} () :=
  let kilobyte := Bytes.concat (List.replicate 128 "12345678".utf8)
  let megabyte := Bytes.concat (List.replicate 1024 kilobyte)
  IO.print "${megabyte.length}"
  let joined := Bytes.concat (List.replicate 4400 megabyte)
  IO.print "${joined.length}"
