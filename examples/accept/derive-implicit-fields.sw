import Std (Finite, List)

-- Derived equality, ordering, display and `Finite` bind and build implicit
-- constructor fields by name, wherever they sit among the explicit ones:
-- first, between, last, or alone before one.
type Mid =
  | MA (a: Bool) [n: Bool] (b: Bool)
  | MB [n: Bool] (a: Bool)
  | MC (a: Bool) (b: Bool) [n: Bool]

type Lead = | LA [n: Bool] (a: Bool) (b: Bool) | LB (a: Bool)

test "equal" := (MA True [n := False] True) == (MA True [n := False] True)
test "other field" := (MA True [n := False] True) != (MA True [n := False] False)
test "ordered" := (MB [n := True] True) < (MC True True [n := False])
test "led" := (LA [n := True] True True) < (LB True)
test "shown" := "${LA [n := True] True True}".length > 0
test "mid finite" := (Finite.all: List Mid).length == 8 + 2 + 4
test "lead finite" := (Finite.all: List Lead).length == 8 + 2
