-- A `Byte` whose bound was never proved, and is false: 300 is no byte.
namespace BytesHole

import Std (Bytes, Byte, List, Nat, Option, Text)

def wide: Byte := { value = 300, small = ? }

def main(): {IO} () :=
  let bytes := Bytes.fromList [wide, wide]
  IO.print "${bytes.length} ${bytes.toNats}"
