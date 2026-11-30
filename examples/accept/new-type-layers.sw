-- `new` over a `new` type with `with literals`: a literal at the outer type
-- is wrapped once per layer, for a decimal and for a numeral.

import Std (Float, Nat)

type Metres = new Float with literals
type Height = new Metres with literals
type Tall = new Height with literals

type Count = new Nat with literals
type Tally = new Count with literals
type Score = new Tally with literals

def tall: Tall := 1.5
def score: Score := 7

test "decimal through three layers" := tall == Tall (Height (Metres 1.5))
test "numeral through three layers" := score == Score (Tally (Count 7))
