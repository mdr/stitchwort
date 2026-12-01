-- `Either` (docs/proposals/sum-type.md): a line is one of two kinds of
-- instruction, and `List.partitionMap` sorts them in one pass.
import Std (Either, List)

type Instruction = | Push (n: Nat) | Pop

def parse (word: Text): Either Nat Text := match word.toNat with
  | Some n => Either.Left n
  | None => Either.Right word

def pushes (words: List Text): List Nat := (words.partitionMap parse).fst
def others (words: List Text): List Text := (words.partitionMap parse).snd

test "partitionMap splits numbers from words" :=
  ["1", "pop", "20", "push"].partitionMap parse == MkPair [1, 20] ["pop", "push"]

test "the sides keep their order" := pushes ["3", "x", "1", "2"] == [3, 1, 2] ∧ others ["3", "x", "y"] == ["x", "y"]

test "partition is partitionMap" :=
  [1, 5, 2, 7].partition (n => n > 4)
    == [1, 5, 2, 7].partitionMap (n => if n > 4 then Either.Left n else Either.Right n)

theorem lengthsAdd ∀ (words: List Text): (pushes words).length + (others words).length = words.length :=
  List.partitionMapLength words parse

theorem swapTwice ∀ (x: Either Nat Text): x.swap.swap = x := Either.swapSwap x

def describe (x: Either Nat Text): Text := x.elim (n => "number ${n}") (t => "word ${t}")

test "elim, map and the derived instances" :=
  describe (parse "7") == "number 7"
    ∧ describe (parse "go") == "word go"
    ∧ (parse "7").map (n => n + 1) (t => t) == Either.Left 8
    ∧ parse "7" < parse "go"
    ∧ "${parse "7"}" == "Left 7"
