-- SW-7238 plain twin of `Aoc.Year2020.Day18.main` (the `expressions`
-- benchmark): the algorithm of the Lean port
-- (bench/compare/lean/Compare/Expressions.lean) written as plain functions:
-- no abilities in the parser, fuel for termination. Compare its native time
-- with `expressions` (Std.Parse) on the same input, and with the Lean one;
-- see docs/proposals/native-performance-rethink.md §3 and bench/compare/README.md.
--
--   $ stitchwort run --native main.sw < INPUT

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

def level (fuel: Nat) (precedence levels: List (List Operator)) (chars: List Char): Read := match fuel with
  | Zero => Bad
  | Succ more =>
    match levels with
      | [] => operand more precedence chars
      | [operators, ..tighter] =>
        match level more precedence tighter chars with
          | Got first rest => chain more precedence operators tighter first rest
          | Bad => Bad

def chain (fuel: Nat) (precedence: List (List Operator)) (operators: List Operator) (tighter: List (List Operator))
    (left: Expression) (chars: List Char):
    Read :=
  match fuel with
    | Zero => Bad
    | Succ more =>
      match nextOperator chars operators with
        | Some (operator, afterOperator) =>
          match level more precedence tighter afterOperator with
            | Got right rest => chain more precedence operators tighter (Operation operator left right) rest
            | Bad => Got left chars
        | None => Got left chars

def operand (fuel: Nat) (precedence: List (List Operator)) (chars: List Char): Read := match fuel with
  | Zero => Bad
  | Succ more =>
    match chars with
      | ['(', ..inside] =>
        match level more precedence precedence inside with
          | Got inner [')', ..rest] => Got (Parenthesised inner) rest
          | _ => Bad
      | [char, ..rest] =>
        match Char.digitValue char with
          | Some digit =>
            match digits digit rest with
              | (value, after) => Got (Number value) after
          | None => Bad
      | [] => Bad

def lineValue (precedence: List (List Operator)) (line: Text): {Fail} Nat :=
  match level 100000 precedence precedence line.toList with
    | Got expression [] => expression.value
    | _ => Fail.fail "bad line: ${line}"

def total (precedence: List (List Operator)) (lines: List Text) (sum: Nat): {Fail} Nat := match lines with
  | [] => sum
  | [line, ..rest] =>
    if line == "" then total precedence rest sum else total precedence rest (sum + lineValue precedence line)

def main(): {IO, Fail} () :=
  let input := IO.readAll()
  let lines := input.lines
  IO.print "Part 1: ${total [[Plus, Times]] lines 0}"
  IO.print "Part 2: ${total [[Times], [Plus]] lines 0}"
