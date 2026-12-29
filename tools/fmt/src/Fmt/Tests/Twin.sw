--| The comparison harness's command line (`Fmt.Twin`): what `dev/fmt-twin` reads of a batch.

namespace Fmt.Tests
import Std (Bool, List, Nat, Path, Text)
import Fmt.Twin (block, stageAnswer)

test "a batch block's header is two lines, though the refusal quotes a text block of several (SW-8978)" :=
  let refused := stageAnswer "text" "def a (n: Nat): Text := \"\"\"\n  one\n  n = \${n}\n  \"\"\"\n"
  refused.status == 3 && refused.message.lines.length > 1 && (block "a.sw".toPath refused).lines.length == 2
