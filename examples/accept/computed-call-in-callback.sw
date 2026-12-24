-- A call whose function is worked out by an expression, as the last line of a callback whose result type the call itself settles (`timed`'s `a`, `List.map`'s `b`, `Fail.toOption`'s `a`), or in a branch of an `if` or a `match`: it runs there, as the same call by name does. `main` runs each pair, first by name and then computed, and the two print the same.
import Std (Fail, IO, List, Nat, Text)

def shout (tag: Text): {IO} Nat :=
  IO.print "ran ${tag}"
  1

def whisper (tag: Text): {IO} Nat :=
  IO.print "ran ${tag}, quietly"
  2

def failing (reason: Text): {Fail} Nat := Fail.fail reason

def timed (label: Text) (body: () → {IO} a): {IO} a :=
  IO.print "start ${label}"
  let result := body()
  IO.print "end ${label}"
  result

def callbackNamed (c: Nat): {IO} Nat :=
  let r := timed "callback" (() => shout "x")
  r + 1

def callbackComputed (c: Nat): {IO} Nat :=
  let r := timed "callback" (() => (if c == 0 then shout else whisper) "x")
  r + 1

def mapNamed (c: Nat): {IO} List Nat := [1, 2].map (x =>
  IO.print "item ${x}"
  shout "map")

def mapComputed (c: Nat): {IO} List Nat :=
  let results := [1, 2].map (x =>
    IO.print "item ${x}"
    (if c == 0 then shout else whisper) "map")
  results

def failNamed (c: Nat): Bool := (Fail.toOption (() => failing "no")).isSome

def failComputed (c: Nat): Bool := (Fail.toOption (() => (if c == 0 then failing else failing) "no")).isSome

def branchNamed (c: Nat): {IO} Nat :=
  let both := if c == 0 then shout "then" else whisper "else"
  let one := if c == 0 then shout "then, a value in else" else 3
  let other := if c == 1 then 3 else shout "else, a value in then"
  let matched := match c with
    | 0 => shout "match arm"
    | _ => 3
  let typed: Nat := if c == 0 then shout "let with a type" else 3
  IO.print "after the lets"
  if c == 0 then shout "line" else 3
  both + one + other + matched + typed

def branchComputed (c: Nat): {IO} Nat :=
  let both := if c == 0 then (if c == 0 then shout else whisper) "then" else (if c == 0 then shout else whisper) "else"
  let one := if c == 0 then (if c == 0 then shout else whisper) "then, a value in else" else 3
  let other := if c == 1 then 3 else (if c == 0 then shout else whisper) "else, a value in then"
  let matched := match c with
    | 0 => (if c == 0 then shout else whisper) "match arm"
    | _ => 3
  let typed: Nat := if c == 0 then (if c == 0 then shout else whisper) "let with a type" else 3
  IO.print "after the lets"
  if c == 0 then (if c == 0 then shout else whisper) "line" else 3
  both + one + other + matched + typed

def main(): {IO} () :=
  IO.print "${callbackNamed 0}"
  IO.print "${callbackComputed 0}"
  IO.print "${mapNamed 0}"
  IO.print "${mapComputed 0}"
  IO.print "${failNamed 0} ${failComputed 0}"
  IO.print "${branchNamed 0}"
  IO.print "${branchComputed 0}"
