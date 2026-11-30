namespace Probe.WithEach

import Std (Each)
import Std.Each (each, require)
import Probe.Emit (Emit)

def search (): {Each, Emit Nat} Nat :=
  let n := each [1, 2, 3, 4]
  Emit.emit n
  require (n % 2 == 0)
  n * 10

-- Emit outside Each: one log of every choice tried, abandoned ones too.
test "emit outside each" := Emit.toList (() => Each.collectIn search) == ([20, 40], [1, 2, 3, 4])
-- Emit inside Each: each surviving choice keeps its own items.
test "emit inside each" := Each.collect (() => Emit.toListIn search) == [(20, [2]), (40, [4])]
