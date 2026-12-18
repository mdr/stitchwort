namespace Two

import Std (List, Nat, Parse, Result, Text)

def numbers (): {Parse Char} List Nat := Parse.many (() => Parse.nat())

def main(): {IO} () :=
  let first := Parse.run "12".toList numbers
  let second := Parse.run "34".toList (() => Parse.nat())
  match (first, second) with
    | (Ok xs, Ok n) => IO.print "${xs.length + n}"
    | _ => IO.print "no"
