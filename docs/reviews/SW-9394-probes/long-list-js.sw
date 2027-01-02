-- N items read by `Parse.many` of a `Parse.oneOf`, native and `run --js`.
import Std (Fail, IO, List, Nat, Parse, Text)

def item(): {Parse Char} Nat := Parse.oneOf [
  () =>
    Parse.char '-'
    0,
  () =>
    let n := Parse.nat()
    Parse.char ' '
    n
]

def main(): {IO, Fail} () :=
  let count := Parse.all (IO.readAll()) Parse.nat
  let text := Text.concat (List.replicate count "12 ")
  IO.print (Parse.all text (() => Parse.many item)).sum.toText
