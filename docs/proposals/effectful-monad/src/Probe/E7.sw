namespace Probe.E7

import Std (List, Option, Emit)
import Std.Effect (Effects)
import Probe.E6 (Traverse, optionTraverse, listTraverse)

--| The pure-callback part of `Monad` that matters here.
type Join (f: Type → Type): Type 1 = { join: [a: Type] → f (f a) → f a }

def optionJoin: Join (a => Option a) := { join = x => Option.flatMap x (y => y) }

def listJoin: Join (a => List a) := { join = xs => List.flatMap xs (y => y) }

--| An effectful `flatMap` for any container, from the effectful map and the
--| pure `join`: no effectful field in `Monad` is needed.
def flatMapIn [f: Type → Type] [a b: Type] [e: Effects]
    (t: Traverse f)
    (j: Join f)
    (m: f a) (k: a → {e} f b):
    {e} f b :=
  j.join (t.mapIn m k)

def k (x: Nat): {Emit Nat} List Nat :=
  Emit.emit x
  [x, x]

test "derived flatMapIn at List runs" :=
  Emit.toList (() => flatMapIn listTraverse listJoin [1, 2] k) == ([1, 2], [1, 1, 2, 2])

test "derived flatMapIn agrees with List.flatMap" :=
  Emit.toList (() => flatMapIn listTraverse listJoin [1, 2] k) == Emit.toList (() => List.flatMap [1, 2] k)

test "pure use" := flatMapIn optionTraverse optionJoin (Some 2) (x => Some (x + 1)) == Some 3

theorem sameAsLibrary: Emit.toList (() => flatMapIn listTraverse listJoin [1, 2] k)
      = Emit.toList (() => List.flatMap [1, 2] k) :=
  byComputing
