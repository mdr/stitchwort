-- The first N values of a Park-Miller generator (seed 42), each squared modulo
-- 1000003; those divisible by 3 are summed, without holding the values. The
-- argument is N (default 50000000).
import Std (Fail, IO, Nat, Stream)

def nextDraw (seed: Nat): Nat := seed * 48271 % 2147483647

def main(): {IO, Fail} () :=
  let count := match IO.args() with
    | [] => 50000000
    | [text] => Fail.need text.toNat "expected no arguments, or a count"
    | _ => Fail.fail "expected no arguments, or a count"
  let values := Stream.iterate nextDraw 42 |>.map (draw => draw * draw % 1000003)
  -- A stream is infinite, so it has no `filter`: the fold does the choosing.
  let total := values.fold count 0 (sum value => if value % 3 == 0 then sum + value else sum)
  IO.print "${total}"
