-- expect-error: E-CASES
-- `Green` has a word of its own and isn't in the list of known values.
import Std (Spelling, Text)

type Colour = | Red | Blue | Green | Named (name: Text)

def Colour.spelling: Spelling.Open Colour :=
  Spelling.Open.of
    [Red, Blue]
    (match
      | Red => "red"
      | Blue => "blue"
      | Green => "green"
      | Named name => name)
    Named
    cases
