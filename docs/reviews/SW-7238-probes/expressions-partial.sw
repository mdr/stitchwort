-- SW-7238 probe: expressions-pure.sw with `{Partial}` recursion where that
-- file uses fuel, and nothing else changed. The difference in native time
-- between the two is what `Partial` costs this code; see
-- docs/proposals/native-performance-rethink.md §3.
--
--   $ stitchwort run --native expressions-partial.sw < aoc/inputs/2020/day18.txt

namespace Probe

import Std (Fail, IO, List, Nat, Text, Char, Option)

type Operator = | Plus | Times

def Operator.apply: Operator → Nat → Nat → Nat
  | Plus, left, right => left + right
  | Times, left, right => left * right

type Expression =
  | Number (value: Nat)
  | Operation (operator: Operator) (left: Expression) (right: Expression)
  | Parenthesised (inner: Expression)

def Expression.value: Expression → Nat
  | Number value => value
  | Operation operator left right => operator.apply left.value right.value
  | Parenthesised inner => inner.value

type Read = | Got (expression: Expression) (rest: List Char) | Bad

def digits (value: Nat): List Char → (Nat, List Char)
  | [] => (value, [])
  | [char, ..rest] =>
    match Char.digitValue char with
      | Some digit => digits (value * 10 + digit) rest
      | None => (value, [char, ..rest])

def hasOperator (operator: Operator) (chars: List Char): Option (List Char) := match operator, chars with
  | Plus, [' ', '+', ' ', ..rest] => Some rest
  | Times, [' ', '*', ' ', ..rest] => Some rest
  | _, _ => None

def nextOperator (chars: List Char): List Operator → Option (Operator, List Char)
  | [] => None
  | [operator, ..others] =>
    match hasOperator operator chars with
      | Some rest => Some (operator, rest)
      | None => nextOperator chars others

def level (precedence levels: List (List Operator)) (chars: List Char): {Partial} Read := match levels with
  | [] => operand precedence chars
  | [operators, ..tighter] =>
    match level precedence tighter chars with
      | Got first rest => chain precedence operators tighter first rest
      | Bad => Bad

def chain (precedence: List (List Operator)) (operators: List Operator) (tighter: List (List Operator))
    (left: Expression) (chars: List Char):
    {Partial} Read :=
  match nextOperator chars operators with
    | Some (operator, afterOperator) =>
      match level precedence tighter afterOperator with
        | Got right rest => chain precedence operators tighter (Operation operator left right) rest
        | Bad => Got left chars
    | None => Got left chars

def operand (precedence: List (List Operator)) (chars: List Char): {Partial} Read := match chars with
  | ['(', ..inside] =>
    match level precedence precedence inside with
      | Got inner [')', ..rest] => Got (Parenthesised inner) rest
      | _ => Bad
  | [char, ..rest] =>
    match Char.digitValue char with
      | Some digit =>
        match digits digit rest with
          | (value, after) => Got (Number value) after
      | None => Bad
  | [] => Bad

def lineValue (precedence: List (List Operator)) (line: Text): {Fail, Partial} Nat :=
  match level precedence precedence line.toList with
    | Got expression [] => expression.value
    | _ => Fail.fail "bad line: ${line}"

def total (precedence: List (List Operator)) (lines: List Text) (sum: Nat): {Fail, Partial} Nat := match lines with
  | [] => sum
  | [line, ..rest] =>
    if line == "" then total precedence rest sum else total precedence rest (sum + lineValue precedence line)

def main(): {IO, Fail, Partial} () :=
  let input := IO.readAll()
  let lines := input.lines
  IO.print "Part 1: ${total [[Plus, Times]] lines 0}"
  IO.print "Part 2: ${total [[Times], [Plus]] lines 0}"
