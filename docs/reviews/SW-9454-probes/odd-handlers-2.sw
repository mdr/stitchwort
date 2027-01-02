-- More handlers that bend the rules: same ability inside itself, drops in one branch, resumes kept in data, closing.
import Std (Abort, Array, Each, Emit, Fail, IO, List, Map, Nat, State, Text, Throw)

ability Ask where
  ask: Nat → {Ask} Nat

ability Tell where
  tell: Text → {Tell} ()

-- answers, remembers, and stops in one branch only
def limited (limit: Nat) (prog: () → {Ask | e} a): {e} (Nat, Option a) :=
  let run: Nat → {e} (Nat, Option a) :=
    handle prog() with
      | return x => used => (used, Some x)
      | ask n, resume => used => if used + n > limit then (used, None) else resume (n * 2) (used + n)
  run 0

-- asks the handler outside, twice
def doubled (prog: () → {Ask | e} a): {Ask | e} a :=
  handle prog() with
    | return x => x
    | ask n, resume => resume (ask n + ask (n + 1))

def told (prog: () → {Tell | e} a): {e} (List Text, a) :=
  let run: List Text → {e} (List Text, a) :=
    handle prog() with
      | return x => said => (said.reverse, x)
      | tell t, resume => said => resume () [t, ..said]
  run []

-- goes on twice with the state of the first going into the second
def tellTwice (prog: () → {Tell | e} a): {e} (Nat, List a) :=
  let run: Nat → {e} (Nat, List a) :=
    handle prog() with
      | return x => n => (n + 1, [x])
      | tell _, resume => n =>
        let (m, xs) := resume () n
        let (k, ys) := resume () (m * 10)
        (k, xs ++ ys)
  run 0

def adder (k total: Nat): {Ask} Nat
    decreasing k
:=
  if k == 0 then total else adder (k - 1) (total + ask k)

def wordy (k: Nat): {Ask, Tell} Nat := match k with
  | 0 => 0
  | Succ j =>
    tell "at ${k}"
    let here := ask k
    if here > 5 then tell "big ${here}"
    here + wordy j

-- a handler whose clause performs the ability of an outer one and then fails or not
def strict (prog: () → {Ask | e} a): {Tell, Fail | e} a :=
  handle prog() with
    | return x =>
      tell "end"
      x
    | ask n, resume =>
      tell "ask ${n}"
      if n == 3 then Fail.fail "three"
      let r := resume n
      tell "back ${n}"
      r

def functions (): {Ask} (Nat → Nat) :=
  let base := ask 5
  (n => n + base)

def lazy (): {Ask} Nat :=
  let once := ask 1
  let again := () => ask once
  again () + again () + once

def main(): {IO} () :=
  IO.print "1 ${limited 100 (() => adder 5 0)} ${limited 9 (() => adder 5 0)}"
  IO.print
    "2 ${limited 100 (() => doubled (() => adder 3 0))} ${limited 1000 (() => doubled (() => doubled (() => adder 3 0)))}"
  IO.print "3 ${told (() => limited 6 (() => wordy 3))} ${limited 6 (() => told (() => wordy 3))}"
  IO.print "4 ${tellTwice (() => limited 100 (() => wordy 2))}"
  IO.print "5 ${limited 100 (() => tellTwice (() => wordy 2))}"
  IO.print "6 ${told (() => Fail.toResult (() => strict (() => adder 5 0)))}"
  IO.print "7 ${told (() => Fail.toResult (() => strict (() => ask 1 + ask 2)))}"
  IO.print "8 ${Fail.toResult (() => told (() => strict (() => adder 5 0)))}"
  IO.print "9 ${(limited 100 functions).snd.map (f => [f 1, f 2])}"
  IO.print "10 ${limited 100 lazy}"
  IO.print
    "11 ${told (() => Each.collectIn (() => (let n := Each.each [1, 2, 3]; tell "n${n}"; Each.require (n != 2); tell "ok${n}"; n)))}"
  IO.print
    "12 ${Each.collectIn (() => told (() => (let n := Each.each [1, 2, 3]; tell "n${n}"; Each.require (n != 2); tell "ok${n}"; n)))}"
  IO.print
    "13 ${State.run [0] (() => limited 7 (() => [1, 2, 3, 4].map (n => (let a := ask n; State.modify (xs => [a, ..xs]); a))))}"
  IO.print
    "14 ${told (() => Fail.toResult (() => Fail.closing (() => (tellless "open"; 5)) (_ => tellless "close") (n => if n == 5 then Fail.fail "body" else n)))}"
  IO.print "15 ${told (() => Abort.toOption (() => (tell "a"; if (ask2 ()) then Abort.abort () else (); tell "b"; 3)))}"
  let big := limited 100000000000000000000 (() => adder 3000 18446744073709551615)
  IO.print "16 ${big}"

def tellless (t: Text): {Fail} () := ()
def ask2 (): Bool := True
