namespace Probe

import Std (Array)

def main(): {IO} () :=
  let n := 3 + 4
  let xs := [1, 2, 3]
  let arr := Array.replicate 5 0
  IO.print "n = ${n}"
  IO.print "xs = ${xs}"
  IO.print "arr = ${arr.toList}"
