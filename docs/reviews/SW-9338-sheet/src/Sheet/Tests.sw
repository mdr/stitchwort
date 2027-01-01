namespace Sheet.Tests
import Sheet (..)
import Sheet.Main (run)
import Sheet.Read (formula)
import Sheet.Work (Work)
import Std (Fail, List, Parse, Result, Text)

def example: Text := """
  A1 = 12
  A2 = 3.50
  B2 = A1 * 2 + sum(A1:A9)
  C1 = if(B2 > 10, B2, 0)
  D1 = "text"
  C2 = A1 / A3
  C3 = D1 + 1
  D3 = C3 * 2
  """

def printed (text: Text) (command: List Text): Result (List Text) Text := Fail.toResult (() => run text command)

--| What `A1` holds in a sheet of these lines.
def valueOf (lines: List Text): Result Text Text :=
  printed (lines.joinWith "\n") ["csv"] |> .map (.head >> .getOrElse "" >> .split ',' >> .head)

def parsed (text: Text): Result Formula Text := Fail.toResult (() => Parse.line text formula)

test "the table" :=
  printed example ["show"]
    == Ok ["     A     B        C        D", "1   12           39.5     text", "2  3.5  39.5   #DIV/0         ",
      "3             #NUMBER  #NUMBER"]

test "a changed cell, and those it changes" :=
  printed example ["set", "A1", "= 3"] == Ok ["A1: 12 -> 3", "C1: 39.5 -> 12.5", "B2: 39.5 -> 12.5"]

test "what a cell is made from" :=
  printed example ["why", "B2"] == Ok ["B2 = A1 * 2 + sum(A1:A9) is 39.5", "  A1 = 12 is 12", "  A2 = 3.50 is 3.5"]

test "csv quotes what needs it" := printed "A1 = \"a, \"\"b\"\"\"\nB1 = 1/3" ["csv"] == Ok ["\"a, \"\"b\"\"\",1/3"]

test "every mistake, where it is" :=
  printed "A1 = 1 +\nA2 = 2\n\nA2 = summ(A1:A3)\nA2 = 3" ["show"] |> .toEither |> .right |> .map .lines
    == Some ["line 1, column 9: expected '-', a number, '\"', a cell, a function or '(', got the end of the line",
      "line 4, column 6: there is no function called 'summ'; expected '(', got 's'",
      "line 5, column 1: A2 is already given on line 2"]

test "from the left, products first" :=
  valueOf ["A1 = 10 - 4 - 3"] == Ok "3"
    ∧ valueOf ["A1 = 2 + 3 * 4"] == Ok "14"
    ∧ valueOf ["A1 = (2 + 3) * -4"] == Ok "-20"

test "the least and the most, blanks left out" :=
  valueOf ["A1 = min(B1:B4)", "B1 = 3", "B2 = -2", "B4 = 7"] == Ok "-2"
    ∧ valueOf ["A1 = max(B1:B4)", "B1 = -3", "B4 = -7"] == Ok "-3"

test "exact fractions" := valueOf ["A1 = 0.1 + 0.2 = 0.3"] == Ok "TRUE" ∧ valueOf ["A1 = 1 / 3 * 3"] == Ok "1"

test "errors spread, blanks don't" :=
  valueOf ["A1 = sum(B1:B3)", "B1 = 1 / 0"] == Ok "#DIV/0"
    ∧ valueOf ["A1 = sum(B1:B3)", "B2 = \"x\""] == Ok "#NUMBER"
    ∧ valueOf ["A1 = min(B1:B3)", "B2 = 4"] == Ok "4"
    ∧ valueOf ["A1 = B7 + 1"] == Ok "1"
    ∧ valueOf ["A1 = if(1 > 2, 1 / 0, 5)"] == Ok "5"

test "circles, and what depends on them" :=
  printed "A1 = B2\nB2 = A1 + C1\nC1 = 1\nD1 = A1" ["show"] |> .map (.drop 3)
    == Ok ["circle: A1 -> B2 -> A1", "D1 depends on a circle"]

test "wide columns" :=
  (valueOf ["A1 = AA10", "AA10 = 7"], "${({ row = 9, column = 26 }: Cell)}", "${({ row = 0, column = 702 }: Cell)}")
    == (Ok "7", "AA10", "AAA1")

test "a formula reads back" :=
  ["(1 - (2 - 3)) * -(4 + A1)", "1 < 2 = 3", "--A1", "(1 < 2) = (3 < 4)", "\"a \"\"b\"\"\"", "007.50 / 2 / 3",
    "if(A1 >= 2, max(A1:B2), \"\")", "round(A1 / 3, 2) * 2"].all
    (text =>
      match parsed text with
        | Ok formula => parsed "${formula}" == Ok formula
        | Err _ => text == "1 < 2 = 3")

test "round" :=
  valueOf ["A1 = round(2 / 3, 2)"] == Ok "0.67"
    ∧ valueOf ["A1 = round(5, 1 / 2)"] == Ok "#NUMBER"
    ∧ valueOf ["A1 = round(1 / 0, 2)"] == Ok "#DIV/0"

test "a cell's own format, only in what is shown" :=
  let sheet := "A1 : 2 = 2 / 3\nA2 : 1 = -A1\nB1 = A1 * 3"
  printed sheet ["show"] == Ok ["      A  B", "1  0.67  2", "2  -0.7   "]
    ∧ printed sheet ["csv"] == Ok ["2/3,2", "-2/3,"]
    ∧ printed sheet ["why", "A2"] == Ok ["A2 = -A1 is -0.7", "  A1 = 2 / 3 is 0.67"]
