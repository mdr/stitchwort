namespace Probe.P11

import Std (List, Option, Result)

--| Works today: a plain record over a type constructor, in `Type 1`, with the
--| type constructor written as a lambda (`a => Option a`), dictionaries passed
--| by hand.
type Monad (f: Type → Type): Type 1 = {
  pure: [a: Type] → a → f a,
  flatMap: [a b: Type] → f a → (a → f b) → f b
}

def optionMonad: Monad (a => Option a) := { pure = x => Some x, flatMap = Option.flatMap }

def resultMonad [e: Type]: Monad (a => Result a e) := { pure = x => Ok x, flatMap = Result.flatMap }

def listMonad: Monad (a => List a) := { pure = x => [x], flatMap = xs k => List.concatMap xs k }

def join [f: Type → Type] [a: Type] (m: Monad f) (x: f (f a)): f a := m.flatMap x (y => y)

def mapM [f: Type → Type] [a b: Type] (m: Monad f) (g: a → b) (x: f a): f b := m.flatMap x (y => m.pure (g y))

test "join option" := join optionMonad (Some (Some 3)) == Some 3
test "join list" := join listMonad [[1, 2], [3]] == [1, 2, 3]
test "map result" := mapM (resultMonad [e := Text]) (n => n + 1) (Ok 2) == Ok 3

theorem joinSome: join optionMonad (Some (Some 3)) = Some 3 := byComputing
