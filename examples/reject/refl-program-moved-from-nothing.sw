-- Both sides print the same: a handler hands `resume` to a loop, and what it
-- leaves has nothing to perform, moved on one side and not on the other. The
-- error names the library's equation, `Effect.translateNoOp`, whose `rewrite`
-- proves the theorem (SW-9355; the guide's chapter 10 has the proof).
-- expect-error: E-REFL
import Std (Effect, List, Nat)

ability Choose where
  pick: List Nat → {Choose} Nat

def answers (prog: () → {Choose} a): List a :=
  handle prog() with
    | return answer => [answer]
    | pick options, resume => options.flatMap resume

theorem picksEach ∀ (options: List Nat) (rest: Nat → {Choose} a):
    answers (() => rest (Choose.pick options)) = options.flatMap (option => answers (() => rest option)) :=
  byComputing
