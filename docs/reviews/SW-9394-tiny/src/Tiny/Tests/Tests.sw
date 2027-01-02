namespace Tiny.Tests
import Std (Fail, List, Result, Text)
import Tiny (..)

def parse (source: Text): Result Program Text := Fail.toResult (() => Program.parse source)

-- The values a program prints, and the error that stopped it, if one did.
type Shown = { printed: List Text, error: Text }

def interpret (program: Program): Shown := match Stmt.runAll program 1000 State.start with
  | Finished state => { printed = state.printed.reverse.map .text, error = "" }
  | Stopped error printed => { printed = printed.reverse.map .text, error = error.text }

def onMachine (program: Program): Shown := match Machine.start.run (Stmt.compileAll program).toArray 10000 with
  | Completed machine => { printed = machine.printed.reverse.map .text, error = "" }
  | Failed (Error error) printed => { printed = printed.reverse.map .text, error = error.text }
  | Failed Broken printed => { printed = printed.reverse.map .text, error = "broken" }
  | OutOfSteps printed => { printed = printed.reverse.map .text, error = "out of steps" }

-- What `source` prints on every way to run it, which must agree.
def shown (source: Text): Result Shown Text :=
  let program <- parse source
  let plain := interpret program
  let others := [onMachine program, interpret (Stmt.optimiseAll program), onMachine (Stmt.optimiseAll program)]
  if others.all (other => other == plain) then Ok plain else Err "the ways to run it differ"

def prints (source: Text) (expected: List Text): Bool := shown source == Ok { printed = expected, error = "" }

test "precedence" := prints "print 1 + 2 * 3 - 4" ["3"]
test "from the left" := prints "print 10 - 3 - 2 print 100 / 10 / 5" ["5", "2"]
test "brackets" := prints "print (1 + 2) * 3" ["9"]
test "negative numbers" := prints "print -7 / 2 print 7 / -2 print 3 - -2" ["-4", "-3", "5"]
test "comparisons" := prints "print 1 < 2 print 2 <= 1 print 2 == 2" ["true", "false", "true"]
test "the right side of `and` and `or` is left alone" :=
  prints "print false and 1 / 0 == 0 print true or 1 / 0 == 0" ["false", "true"]
test "if and else" := prints "x = 3 if x < 5 { print 1 } else { print 2 } if x < 1 { print 3 }" ["1"]
test "a loop" := prints "n = 0 while n < 3 { print n n = n + 1 }" ["0", "1", "2"]
test "a loop in a loop" :=
  prints "i = 0 while i < 2 { j = 0 while j < 2 { print i * 10 + j j = j + 1 } i = i + 1 }" ["0", "1", "10", "11"]
test "an error keeps what was printed" :=
  shown "print 1 print 1 / 0 print 2" == Ok { printed = ["1"], error = "division by zero" }
test "a loop without an end is stopped" :=
  (parse "while true { }").map (p => (interpret p).error) == Ok "a loop went round too many times"

test "optimised" :=
  (parse "print x * 1 + 0 * 1 if 1 < 2 { print 2 } else { print 3 } while false { print 4 }").map (p =>
    (Stmt.optimiseAll p).text)
    == Ok "print x\nprint 2\n"
test "a division by zero isn't folded" :=
  (parse "print 1 / 0").map (p => (Stmt.optimiseAll p).text) == Ok "print 1 / 0\n"

def reads (source: Text): Text := match parse source with
  | Ok _ => ""
  | Err message => message

test "where a mistake is" :=
  reads "x = 1\ny = (2 + 3\nprint y" == "line 3, column 1: expected an operator or ')', got 'print'"
test "a missing operand" := reads "x = 1 + * 2" == "line 1, column 9: expected an operand, '-', '(' or 'not', got '*'"
test "a strange character" := (reads "x = 1\n  ? = 2").startsWith "line 2, column 3: "
test "a block left open" :=
  reads "while true { x = 1 "
    == "line 1, column 19: expected an operator, a statement, 'print', 'if', 'while' or '}', got the end of the input"

def readBack (source: Text): Bool := match parse source with
  | Ok program => parse program.text == Ok program
  | Err _ => False

test "a printed program is read back" := readBack """
  # a comment
  a = -3
  b_2 = not (a < 2) or true and a == 1 - 2 - 3
  while a < 3 { if b_2 { a = a + 1 } else { while false { } } if a == 2 { print a } }
  print (1 - (2 - 3)) * 4
  """

def mistake (source: Text): Option TypeError := match parse source with
  | Err _ => None
  | Ok program =>
    program.check
      |> match some
        | Err error => error

test "kinds: fine" := mistake "x = 1 if x < 2 { y = 1 } else { y = 2 } print y" == None
test "kinds: a number for a boolean" := mistake "if 1 { }" == Some (Mismatch Truths Numbers (Lit (Number 1)))
test "kinds: a boolean for a number" := mistake "print 1 + true" == Some (Mismatch Numbers Truths (Lit (Truth True)))
test "kinds: never set" := mistake "print x" == Some (NeverSet "x")
test "kinds: may be unset" :=
  mistake "if true { x = 1 } print x" == Some (MaybeUnset "x")
    ∧ mistake "while true { x = 1 } print x" == Some (MaybeUnset "x")
test "kinds: changed" :=
  mistake "x = 1 x = true" == Some (KindChanged "x" Numbers Truths)
    ∧ mistake "if true { x = 1 } else { x = true }" == Some (KindChanged "x" Numbers Truths)
    ∧ mistake "if true { x = 1 } x = true" == Some (KindChanged "x" Numbers Truths)

test "the remainder" :=
  shown "print 7 % 3 print -7 % 3 print 7 % (0 - 3) print 2 + 9 % 5"
    == Ok { printed = ["1", "2", "1", "6"], error = "" }

test "the remainder by zero" := shown "print 7 % 0" == Ok { printed = [], error = "division by zero" }
