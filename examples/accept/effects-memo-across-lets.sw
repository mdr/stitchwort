-- Blocks with a `let` the effects pre-pass can't reuse an answer across:
-- what it found for the rest of the block before the binding read the
-- name differently (docs/proposals/effects-memo-across-lets.md, "Cases
-- that must still miss"). The cases that must perform, a `let` bound to an
-- effectful function and one read as a receiver whose method performs,
-- are in reject/effects-memo-bound-function.sw and
-- reject/effects-memo-receiver.sw.
import Std (Fail, IO, Nat, Text)

def next (k: Nat): {Fail} Nat := match k with
  | Zero => Fail.fail "zero"
  | Succ m => m

-- A `let` shadowing an effectful global: the name is now a plain number,
-- and the block performs nothing.
def tick: {Fail} Nat := next 1

def shadowsGlobal (m: Nat): Nat :=
  let tick := m
  let start := m + 1
  tick + start

-- A `let` shadowing a function with parameter defaults, which performs
-- with its defaults filled in.
def greet (name: Text := "you"): {IO} Text :=
  IO.print "hello ${name}"
  name

def shadowsDefaults (t: Text): Text :=
  let greet := t
  let more := t ++ "!"
  greet ++ more

-- A `let` whose type is still unknown when the rest is asked about: a
-- number whose type is settled later.
def unknownType (m: Nat): {Fail} Nat :=
  let n := 3
  let start := m + n
  next start

def main(): {IO, Fail} () := IO.print "${shadowsGlobal 2} ${shadowsDefaults "x"} ${unknownType 2}"
