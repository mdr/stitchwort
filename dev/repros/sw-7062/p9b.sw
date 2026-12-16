namespace P9
import Std (Array, List, Nat, Option)

def keepOld (start: (Array Nat, Array Nat)) (pairs: Nat): Nat :=
  let grown := (List.range 0 pairs).foldLeft start (state i =>
    match state with
      | (a, _) =>
        match state with
          | (b, _) => (a.push i, b))
  grown.fst.size + grown.snd.size

def main(): {IO} () := IO.print (keepOld (Array.replicate (count := 100) 0, Array.replicate (count := 100) 0) 3).toText
