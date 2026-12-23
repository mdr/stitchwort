-- Sample for json-numbers.md, §4: what a reader that keeps numbers as 64-bit
-- floats sees. Above 2^53 two different whole numbers become the same float;
-- up to 2^53 - 1 (every `SafeNat`) they stay apart.
namespace Doubles

import Std (Float)

test "2^53 + 1 arrives as 2^53" := Float.ofNat 9007199254740993 == Float.ofNat 9007199254740992

test "the largest SafeNat and the one below it stay apart" :=
  Float.ofNat 9007199254740991 != Float.ofNat 9007199254740990

-- The law to prove for every `SafeNat` (§4), here at its largest value.
test "there and back at the bound" := Float.toInt (Float.ofNat 9007199254740991) == Some 9007199254740991

test "there and back fails one past 2^53" := Float.toInt (Float.ofNat 9007199254740993) == Some 9007199254740992
