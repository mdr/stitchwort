namespace Probe

import Std (IO)

def greet(): {IO} () := match IO.readLine() with
  | Some name => IO.print "hello ${name}"
  | None => IO.print "nobody"

-- The test fixes the input. It says nothing of what `greet` does with other input, or none.
test "greets" := (IO.simulate ["Ada"] greet).fst == ["hello Ada"]
