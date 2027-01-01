-- The message names what another alternative wanted at the same place.
import Std (Char, Fail, IO, Parse, Result, Text)
def call(): {Parse Char} Nat :=
  let start := Parse.mark()
  let name := Parse.takeWhile1 "a function" .isAsciiLowercase
  Parse.ensureAt start (name == "sum") "there is no function called '${name}'"
  Parse.nat()
def group(): {Parse Char} Nat := (Parse.text "("; Parse.nat())
def alone: Result Nat Text := Fail.toResult (() => Parse.line "summ1" call)
def first: Result Nat Text := Fail.toResult (() => Parse.line "summ1" (() => Parse.oneOf [call, group]))
def last: Result Nat Text := Fail.toResult (() => Parse.line "summ1" (() => Parse.oneOf [group, call]))
def main(): {IO} () :=
  IO.print "${alone}"
  IO.print "${first}"
  IO.print "${last}"
