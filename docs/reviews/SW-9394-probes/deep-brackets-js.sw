-- Brackets nested N deep, read by a `Parse.oneOf` inside a `Parse.oneOf`.
-- Native takes time in proportion to N; the same program as JavaScript
-- (`run --js`) takes time and memory that grow with the square of N.
--   echo 1000 | stitchwort run --js deep-brackets-js.sw
import Std (Fail, IO, List, Nat, Parse, Text)

def atom (self: () → {Parse Char} Nat): {Parse Char} Nat := Parse.oneOf [
  Parse.nat,
  () =>
    Parse.char '('
    let inner := self()
    Parse.char ')'
    inner + 1
]

def nested(): {Parse Char} Nat :=
  Parse.recursive (self => Parse.oneOf [() => atom self, () => Parse.fail "nothing else"])

def main(): {IO, Fail} () :=
  let depth := Parse.all (IO.readAll()) Parse.nat
  let text := Text.fromList (List.replicate depth '(' ++ ['0'] ++ List.replicate depth ')')
  IO.print (Parse.all text nested).toText
