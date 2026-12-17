-- A row-polymorphic function calling itself at its own row needs no
-- conversion around the recursive call, so the call is in tail position.
import Std (Nat)

ability A where
  bump: () → {A} ()

@[tailrec]
def loop (n: Nat): {A | e} () := match n with
  | 0 => ()
  | Succ k =>
    bump()
    loop k

def countA (prog: () → {A | e} a): {e} Pair a Nat :=
  let run: Nat → {e} Pair a Nat :=
    handle prog() with
      | return x => n => MkPair x n
      | A.bump u, next => n => next () (n + 1)
  run 0

test "the same row loops" := Pair.snd (countA (u => loop 5)) == 5
