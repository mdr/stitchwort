namespace Probe.P10

--| A plain record over a type constructor, in `Type 1`, with implicit type
--| arguments in its fields.
type Monad (f: Type → Type): Type 1 = {
  pure: [a: Type] → a → f a,
  flatMap: [a b: Type] → f a → (a → f b) → f b
}

def optionMonad: Monad Option := {
  pure = x => Some x,
  flatMap = o k =>
    match o with
      | None => None
      | Some x => k x
}

def resultMonad [e: Type]: Monad (Result e) := {
  pure = x => Ok x,
  flatMap = r k =>
    match r with
      | Err x => Err x
      | Ok x => k x
}

def listMonad: Monad List := { pure = x => [x], flatMap = xs k => List.concatMap xs k }

def join [f: Type → Type] [a: Type] (m: Monad f) (x: f (f a)): f a := m.flatMap x (y => y)

def mapM [f: Type → Type] [a b: Type] (m: Monad f) (g: a → b) (x: f a): f b := m.flatMap x (y => m.pure (g y))

test "join option" := join optionMonad (Some (Some 3)) == Some 3
test "join list" := join listMonad [[1, 2], [3]] == [1, 2, 3]
test "map result" := mapM (resultMonad [e := Text]) (n => n + 1) (Ok 2) == Ok 3

theorem joinSome: join optionMonad (Some (Some 3)) = Some 3 := byComputing
