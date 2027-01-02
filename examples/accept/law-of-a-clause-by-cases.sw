-- `cases` proves the law of a handler's clause that hands `resume` to a loop, as
-- `byComputing` does (`law-of-a-clause-that-loops.sw`). What the program does
-- next is any operation, so splitting that has no end. (SW-9374)
import Std (Effect, List, Nat)

ability Choose where
  pick: List Nat → {Choose} Nat

def answers (prog: () → {Choose} a): List a :=
  handle prog() with
    | return answer => [answer]
    | pick options, resume => options.flatMap resume

theorem picksEach ∀ (options: List Nat) (rest: Nat → {Choose} a):
    answers (() => rest (Choose.pick options)) = options.flatMap (option => answers (() => rest option)) :=
  cases
