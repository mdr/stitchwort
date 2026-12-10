-- A call through a row-polymorphic field that leaves both the type
-- constructor and the row to be worked out at once
-- (docs/proposals/effectful-monad.md §4.2, stage 3): the callback comes
-- first, so it is checked, and its row met, while `f` is still unknown.
-- An unsolved `?f b` could still be solved to anything, so the row rule
-- must not take it as "never a computation" and fix the row to be empty.

import Std (List, Option, Emit)
import Std.Effect (Effects)

interface Each (f: Type → Type) = {
  over: [a b: Type] → [e: Effects] → (a → {e} b) → f a → {e} f b
}

def listOver [a b: Type] [e: Effects] (g: a → {e} b) (xs: List a): {e} List b := List.map xs g

def optionOver [a b: Type] [e: Effects] (g: a → {e} b) (x: Option a): {e} Option b := Option.map x g

instance listEach: Each List := { over = listOver }

instance optionEach: Each Option := { over = optionOver }

def loud (x: Nat): {Emit Nat} Nat :=
  Emit.emit x
  x + 1

test "an effectful callback over a list" := Emit.toList (() => Each.over loud [1, 2]) == ([1, 2], [2, 3])

test "an effectful callback over an option" := Emit.toList (() => Each.over loud (Some 5)) == ([5], Some 6)

test "a pure callback" := Each.over (x => x + 1) (Some 1) == Some 2

-- Applied to the callback alone, `f` waits for the container.
test "the container given later" :=
  let go := Each.over loud
  Emit.toList (() => go [7]) == ([7], [8])
