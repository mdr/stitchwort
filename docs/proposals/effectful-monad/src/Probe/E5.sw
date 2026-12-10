namespace Probe.E5

import Std (List, Option, Emit, Eq)
import Std.Effect (Effects)
import Probe.Monad (Monad)
import Probe.P41 (traverse)

--| Suspended computations in a row `e` as a type former a program can name.
def thunkPure [e: Effects] [a: Type] (x: a): () → {e} a := () => x

def thunkFlatMap [e: Effects] [a b: Type] (m: () → {e} a) (k: a → () → {e} b): () → {e} b := () => k (m ()) ()

--| The pure-callback `Monad` of lawful-monad.md, at that former. The laws
--| are left open to see their goals.
def thunkMonad [e: Effects]: Monad (a => () → {e} a) :=
  { pure = thunkPure, flatMap = thunkFlatMap, pureFlatMap = x k => ?, flatMapPure = m => ?, flatMapAssoc = m k h => ? }

--| lawful-monad.md's generic `traverse`, used as an effectful map.
def mapEffect [e: Effects] (g: Nat → {e} Nat) (xs: List Nat): {e} List Nat :=
  let run: () → {e} List Nat := traverse thunkMonad (x => () => g x) xs
  run ()

def noisy (): {Emit Nat} List Nat :=
  mapEffect
    (x =>
      Emit.emit x
      x + 1)
    [1, 2]

theorem noisyRuns: Emit.toList noisy = ([1, 2], [2, 3]) := byComputing

theorem quiet: mapEffect (x => x + 1) [1, 2] = [2, 3] := byComputing
