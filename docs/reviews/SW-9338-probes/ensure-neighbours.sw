import Std (Char, Fail, IO, Parse, Result, Text)
def call(): {Parse Char} Nat :=
  let start := Parse.mark()
  let name := Parse.takeWhile1 "a function" .isAsciiLowercase
  Parse.ensureAt start (name == "sum") "there is no function called '${name}'"
  Parse.nat()
def group(): {Parse Char} Nat := (Parse.text "("; Parse.nat())
def say (parser: () → {Parse Char} Nat): Result Nat Text := Fail.toResult (() => Parse.line "summ1" parser)
def main(): {IO} () :=
  IO.print "call, group:        ${say (() => Parse.oneOf [call, group])}"
  IO.print "group, call:        ${say (() => Parse.oneOf [group, call])}"
  IO.print "call, nat:          ${say (() => Parse.oneOf [call, Parse.nat])}"
  IO.print "nat, call, group:   ${say (() => Parse.oneOf [Parse.nat, call, group])}"
  IO.print "call, optional:     ${say (() => (Parse.optional call; Parse.nat()))}"
