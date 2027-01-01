-- The program's tests, on the commands as a user gives them.
namespace Rota.Tests
import Rota (..)
import Rota (Read)
import Rota.Check (..)
import Rota.Choose (Choose, best, first, upTo)
import Rota.Choose.Choose (giveUp, pick)
import Rota.Main (command)
import Rota.Plan (..)
import Std (Disk, Files, List, Result, Text)

def small: Text := include "../../files/small.txt"
def none: Text := include "../../files/none.txt"
def wishes: Text := include "../../files/wishes.txt"
def mistakes: Text := include "../../files/mistakes.txt"

-- What a command prints, with `rota.txt` and `problem.txt` on the disk.
def printed (problem rota: Text) (arguments: List Text): List Text :=
  let disk := Disk.fromList [("problem.txt".toPath, problem), ("rota.txt".toPath, rota)]
  match (Files.simulate disk (() => command arguments)).snd with
    | Ok report => report.lines
    | Err lines => lines

def made: List Text := printed small "" ["make", "problem.txt"]

test "a rota, by day" :=
  made.take 5
    == ["Mon 07:00-15:00 nurse: Cy, Bo", "Mon 22:00-06:00 nurse: Di", "Tue 07:00-15:00 nurse: Cy",
      "Tue 09:00-17:00 doctor: Ada", "Wed 07:00-15:00 nurse: Ada, Di"]
test "a rota, by person" :=
  made.drop 6
    == ["#      Mon          Tue          Wed          Thu  Fri  Sat  Sun",
      "# Ada               09:00-17:00  07:00-15:00", "# Bo   07:00-15:00", "# Cy   07:00-15:00  07:00-15:00",
      "# Di   22:00-06:00               07:00-15:00", "# the fairest of 105: 1 between the most shifts and the fewest"]
test "what make prints, check accepts" :=
  printed small (made.joinWith "\n") ["check", "problem.txt", "rota.txt"] == ["The rota keeps every rule."]
test "a wish is kept where it can be, and said where it can't" :=
  printed wishes "" ["make", "problem.txt"]
    == ["Mon 07:00-15:00 nurse: Cy", "Tue 07:00-15:00 nurse: Ada", "Wed 07:00-15:00 nurse: Bo, Cy, Ada", "",
      "#      Mon          Tue          Wed          Thu  Fri  Sat  Sun",
      "# Ada               07:00-15:00  07:00-15:00", "# Bo                             07:00-15:00",
      "# Cy   07:00-15:00               07:00-15:00", "# the fairest of 6: 1 between the most shifts and the fewest",
      "# Bo asked for Wed off"]
test "how many" := printed small "" ["count", "problem.txt"] == ["105"]
test "no rota, and why" :=
  printed none "" ["make", "problem.txt"]
    == ["There is no rota. The search came furthest with 1 duties given out, and stopped at",
      "Tue 07:00-15:00 nurse, which needs 2:", "  Ada is already on it", "  Bo is away", "  Cy can't work with Ada",
      "  Di hasn't the skill"]
test "every mistake with its line" :=
  printed mistakes "" ["make", "problem.txt"] |> .map (line => line.take 15)
    == [2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15].map (n => "problem.txt:${n}: ".take 15)

def badRota: Text := """
  Mon 07:00-15:00 nurse: Ada, Bo
  Mon 22:00-06:00 nurse: Ada
  Tue 07:00-15:00 nurse: Bo
  Tue 09:00-17:00 doctor: Cy
  Wed 07:00-15:00 nurse: Di
  """

test "each broken rule" :=
  printed small badRota ["check", "problem.txt", "rota.txt"]
    == ["Wed 07:00-15:00 nurse needs 2 and has 1", "Cy hasn't the skill for Tue 09:00-17:00 doctor",
      "Bo is away on Tue: Tue 07:00-15:00 nurse",
      "Ada has too little rest between Mon 07:00-15:00 nurse and Mon 22:00-06:00 nurse",
      "Ada and Bo are together on Mon 07:00-15:00 nurse"]

test "a rota for a shift that isn't there" :=
  printed small "Sun 07:00-15:00 nurse: Ada\nMon 07:00-15:00 nurse: Zed" ["check", "problem.txt", "rota.txt"]
    == ["rota.txt:1: the problem has no such shift", "rota.txt:2: there is no person called Zed"]

-- The handlers, on a search of its own: pairs of numbers that add up to five.
def pairs(): {Choose Nat Nat} (Nat, Nat) :=
  let one := pick [1, 2, 3, 4]
  let other := pick [1, 2, 3, 4]
  if one + other != 5 then giveUp (one + other)
  (one, other)

test "the first" := (first (>) 100 pairs).kept == Some (1, 4)
test "up to three" := (upTo 3 (>) 100 pairs).kept == [(3, 2), (2, 3), (1, 4)]
test "the best" := (best (pair => 10 - pair.fst) 100 (>) 100 pairs).kept.answer == Some (4, 1)
test "the furthest dead end" := (upTo 9 (>) 100 pairs).furthest == Some 8
test "out of patience" := (first (>) 2 pairs).kept == None

test "three nights in a row are too many for two" := tooManyInRow 2 [0, 2, 1] ∧ !(tooManyInRow 2 [0, 1, 3, 4])
