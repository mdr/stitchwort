namespace Probe.Use

import Std (Fail, IO, Nat)
import Probe.Alone (alone, withLocal, isEven, ping)

def seven(): {Fail} Nat := 7

theorem aloneTwo: alone 2 seven = 8 := byComputing

theorem withLocalTwo: withLocal 2 seven = 10 := byComputing

def main(): {IO} () :=
  IO.print "${alone 2 seven} ${withLocal 2 seven} ${isEven 4} ${Fail.orElse 0 (() => ping 3 seven)}"
