-- A list built by ordinary recursion, one step for each character of a text
-- of 4N characters: memory under `run` and `run --js`. The argument is N.
namespace Probe

import Std (Char, IO, List, Nat, Text)

def doubled: List Char → List Char
  | [] => []
  | [c, ..rest] => [c, c, ..doubled rest]

def main(): {IO} () :=
  let n := IO.args().head |> .flatMap Text.toNat |> .getOrElse 1000
  IO.print "${(doubled ("a<b ".repeat n).toList).length}"
