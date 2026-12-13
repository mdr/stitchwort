namespace Aoc.Year2026.Day07.Tests
import Aoc.Year2026.Day07 (..)
import Std (Fail, List, Option, Result, Text)

def example: Text := """
  A is at 10606,13707
  B is +17,-161 from A
  C is -91,+60 from D
  E is at 10379,13888
  G is +0,-0 from H
  SHOVEL is between F and C
  F is at 9960,13817
  D is between E and B
  """

def tryParse (input: Text): Result (List Instruction) Text := Fail.toResult (() => parseInstructions input)

def descriptionsOf (input name: Text): Option (List Description) :=
  (Fail.toOption (() => parseInstructions input)).map (instructions =>
    instructions.filter (.location == LocationName name) |> .map .description)

test "the example has eight instructions" := (tryParse example).map List.length == Ok 8
test "A is at a point" := descriptionsOf example "A" == Some [At { x = 10606, y = 13707 }]
test "B is an offset from A" := descriptionsOf example "B" == Some [OffsetFrom { x = 17, y = -161 } (LocationName "A")]
test "SHOVEL is between F and C" :=
  descriptionsOf example "SHOVEL" == Some [Between (LocationName "F") (LocationName "C")]
test "minus zero is zero" := descriptionsOf example "G" == Some [OffsetFrom { x = 0, y = 0 } (LocationName "H")]

test "a location described twice keeps both, in order" :=
  descriptionsOf "A is at 1,2\nA is at 3,4\n" "A" == Some [At { x = 1, y = 2 }, At { x = 3, y = 4 }]
test "a line that says nothing of where fails" :=
  tryParse "A is somewhere\n" == Err "line 1, column 6: expected 'at ', 'between ' or a number, got 'somewhere'"

def trySolve1 (input: Text): Result Place Text := Fail.toResult (() => parseInstructions input |> solvePart1)

test "the example's shovel is at 10185,13797" := trySolve1 example == Ok { x = 10185, y = 13797 }
test "a shovel at a point" := trySolve1 "SHOVEL is at -3,4\n" == Ok { x = -3, y = 4 }
test "a loop with no way out fails" :=
  trySolve1 "SHOVEL is +1,+1 from A\nA is +1,+1 from SHOVEL\n" == Err "the instructions together leave A nowhere"
test "a location shared by two routes is no loop" :=
  trySolve1 "SHOVEL is between A and B\nB is +2,+0 from A\nA is at 0,0\n" == Ok { x = 1, y = 0 }
test "a missing location fails" :=
  trySolve1 "SHOVEL is +1,+1 from A\n" == Err "the instructions don't fix where SHOVEL is"

def locationDescribedTwiceAlike: Text := """
  SHOVEL is +1,+1 from A
  A is at 0,0
  A is +0,+0 from B
  B is at 0,0
  """

test "a location described twice alike is fine" := trySolve1 locationDescribedTwiceAlike == Ok { x = 1, y = 1 }
test "a location described twice differently fails" :=
  trySolve1 "SHOVEL is +1,+1 from A\nA is at 0,0\nA is at 1,1\n" == Err "instruction 3 leaves A nowhere"
test "a contradiction off the way still fails" :=
  trySolve1 "SHOVEL is at 0,0\nA is at 0,0\nA is at 1,1\n" == Err "instruction 3 leaves A nowhere"
test "a location offset from itself fails" :=
  trySolve1 "SHOVEL is at 0,0\nA is +0,+1 from A\n" == Err "instruction 2 leaves A nowhere"
test "a location offset from itself by nothing is fine" :=
  trySolve1 "SHOVEL is at 0,0\nA is +0,+0 from A\n" == Ok { x = 0, y = 0 }
test "a shovel at a half point is found" :=
  trySolve1 "SHOVEL is between A and B\nA is at 0,0\nB is at 1,0\n" == Ok { x = 0.5, y = 0 }

def halfPointsOnTheWay: Text := """
  A is at 0,0
  B is at 1,0
  C is at 2,0
  M is between A and B
  N is between B and C
  SHOVEL is between M and N
  """

test "half points on the way are fine" := trySolve1 halfPointsOnTheWay == Ok { x = 1, y = 0 }

def trySolve2 (input: Text): Result Place Text := Fail.toResult (() => parseInstructions input |> solvePart2)

test "X is found from instructions taken together" :=
  trySolve2 "A is at 0,0\nM is between A and X\nX is +2,+2 from M\n" == Ok { x = 4, y = 4 }

def halfPointElsewhere: Text := """
  A is at 0,0
  M is between A and X
  X is +2,+2 from M
  Q is at 1,1
  H is between A and Q
  """

test "a half point elsewhere doesn't matter" := trySolve2 halfPointElsewhere == Ok { x = 4, y = 4 }
test "X at a half point is found" :=
  trySolve2 "A is at 0,0\nB is at 1,0\nX is between A and B\n" == Ok { x = 0.5, y = 0 }
test "X left free fails" :=
  trySolve2 "A is at 0,0\nX is between A and B\n" == Err "the instructions don't fix where X is"
test "contradicting instructions fail" := trySolve2 "X is at 0,0\nX is at 1,1\n" == Err "instruction 2 leaves X nowhere"
