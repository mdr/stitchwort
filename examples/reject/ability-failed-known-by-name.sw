-- An ability with an error in an operation's type is still known to be one: its
-- uses wait for the error, and aren't told that `Choose` isn't an ability
-- (SW-9359).
-- expect-error: E-UNKNOWN-NAME
import Std (List, Nat)

ability Choose where
  pick: List Nat → {Choose} Nat
  giveUp: () → {Choose} Nothing

def one(): {Choose} Nat := Choose.pick [1, 2]

def answers (prog: () → {Choose} Nat): List Nat :=
  handle prog() with
    | return answer => [answer]
    | pick options, resume => options.flatMap resume
    | giveUp (), _ => []
