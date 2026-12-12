--| The spec's error rate and departure product, run directly.

namespace Aoc.Year2020.Day16.Tests
import Aoc.Year2020.Day16 (..)
import Aoc.Year2020.Day16 (Spec)
import Std (Option, Result)

test "the spec's error rate on the example" := Spec.errorRate (parseNotes example) == 71
test "the spec's error rate on the input" := Spec.errorRate (parseNotes input) == 21071

test "the spec's departure product on the input's order" :=
  let notes := parseNotes input
  notes.fieldOrder.map (order => Spec.departureProduct order notes.yours.values) == Some 3429967441937
