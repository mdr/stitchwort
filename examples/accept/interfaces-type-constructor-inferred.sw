-- Working out a type constructor from an argument
-- (docs/proposals/lawful-monad.md §4.5 item 3): a call through `Functor` or
-- `Monad` with an `Option`, a `List` or a `Result` doesn't name `f`. The
-- instance for the argument's type says which of its arguments `f` leaves
-- open: `Result`'s is over its value, so `f` is `a => Result a Text`, not
-- the error side a "last argument" rule would pick.

import Std (Option, Result, List, Functor, Monad)

def join [f: Type → Type] [a: Type] [auto monad: Monad f] (x: f (f a)): f a := Monad.flatMap x (y => y)

test "map an option" := Functor.map (Some 2) (n => n + 1) == Some 3
test "map a list" := Functor.map [1, 2, 3] (n => n * 2) == [2, 4, 6]
test "map a result's value" := Functor.map (Ok 2: Result Nat Text) (n => n + 1) == Ok 3
test "map keeps a result's error" := Functor.map (Err "no": Result Nat Text) (n => n + 1) == Err "no"

-- `f (f a)` against `Option (Option Nat)`: the outer `Option` fixes `f`,
-- and the inner one then agrees with it.
test "join an option" := join (Some (Some 3)) == Some 3
test "join a list" := join [[1], [2, 3]] == [1, 2, 3]
test "join a result" := join (Ok (Ok 3): Result (Result Nat Text) Text) == Ok 3

theorem joinSome: join (Some (Some 3)) = Some 3 := byComputing

theorem mapSome: Functor.map (Some 2) (n => n + 1) = Some 3 := byComputing

-- Naming it still works, and means the same.
theorem named: join [f := Option] (Some (Some 3)) = join (Some (Some 3)) := byComputing
