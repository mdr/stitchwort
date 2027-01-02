-- The two sides differ in how a program that has nothing to perform was moved,
-- which `byComputing` sees to with the library's `Effect.translateNoOp`
-- (`examples/accept/law-of-a-clause-that-loops.sw`), and not only in that: the
-- second part is about `rest` where it should be about `other`. The error says
-- both (SW-9355, SW-9364).
-- expect-error: E-REFL
import Std (Effect, List, Nat)

ability Choose where
  pick: List Nat → {Choose} Nat

def answers (prog: () → {Choose} a): List a :=
  handle prog() with
    | return answer => [answer]
    | pick options, resume => options.flatMap resume

theorem picksEach ∀ (options: List Nat) (rest other: Nat → {Choose} a):
    (answers (() => rest (Choose.pick options)), answers (() => other (Choose.pick options)))
      = (
        options.flatMap (option => answers (() => rest option)),
        options.flatMap (option => answers (() => rest option))
      ) :=
  byComputing
