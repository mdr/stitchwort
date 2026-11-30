namespace Probe.P30

import Std (Eq, Quot)
import Probe.Monad (Monad)

--| A state monad as a function type. Its laws are equations between
--| functions, so they need function extensionality (`Quot.funext`).
def State (s: Type) (a: Type): Type := s → (a, s)

def State.pure [s a: Type] (x: a): State s a := st => (x, st)

def State.flatMap [s a b: Type] (m: State s a) (k: a → State s b): State s b := st =>
  match m st with
    | (x, st2) => k x st2

theorem State.flatMapPure ∀ [s a: Type] (m: State s a): State.flatMap m (x => State.pure x) = m :=
  Quot.funext s (st => (a, s)) (State.flatMap m (x => State.pure x)) m (st => match m st with | (x, st2) => byComputing)

theorem State.flatMapAssoc ∀ [s a b c: Type] (m: State s a) (k: a → State s b) (h: b → State s c):
    State.flatMap (State.flatMap m k) h = State.flatMap m (x => State.flatMap (k x) h) :=
  Quot.funext s (st => (c, s)) (State.flatMap (State.flatMap m k) h) (State.flatMap m (x => State.flatMap (k x) h)) (st =>
    match m st with | (x, st2) => byComputing)

def stateMonad [s: Type]: Monad (a => State s a) := {
  pure = State.pure,
  flatMap = State.flatMap,
  pureFlatMap = x k => byComputing,
  flatMapPure = State.flatMapPure,
  flatMapAssoc = State.flatMapAssoc
}

--| A reader: lawful by computation alone, thanks to eta for functions.
def readerMonad [r: Type]: Monad (a => r → a) := {
  pure = x => env => x,
  flatMap = m k => env => k (m env) env,
  pureFlatMap = x k => byComputing,
  flatMapPure = m => byComputing,
  flatMapAssoc = m k h => byComputing
}
