namespace Aoc.Year2026.Day11
import Std (Bool, Fail, Int, IO, List, Option, Parse, Text)

def main(): {IO, Fail} () :=
  let instructions := IO.readAll() |> parseInstructions
  IO.print "Part 1: ${solvePart1 instructions}"

type Operation = | Add (amount: Int) | SubtractFrom (amount: Int)

type Condition = | LessThan (bound: Int) | GreaterThan (bound: Int)

type Instruction = { operation: Operation, condition: Option Condition }

def parseInstructions (input: Text): {Fail} List Instruction :=
  def add(): {Parse Char} Operation := Add (Parse.text "acc + "; Parse.int())
  def subtractFrom(): {Parse Char} Operation :=
    let amount := Parse.int()
    Parse.text " - acc"
    SubtractFrom amount
  def operation(): {Parse Char} Operation :=
    Parse.text "acc = "
    Parse.oneOf [add, subtractFrom]
  def lessThan(): {Parse Char} Condition := LessThan (Parse.text "< "; Parse.int())
  def greaterThan(): {Parse Char} Condition := GreaterThan (Parse.text "> "; Parse.int())
  def condition(): {Parse Char} Condition :=
    Parse.text " if acc "
    Parse.oneOf [lessThan, greaterThan]
  def instruction(): {Parse Char} Instruction := { operation = operation(), condition = Parse.optional condition }
  Parse.eachLine input instruction

def Operation.apply (operation: Operation) (accumulator: Int): Int := match operation with
  | Add amount => accumulator + amount
  | SubtractFrom amount => amount - accumulator

def Condition.holds (condition: Condition) (accumulator: Int): Bool := match condition with
  | LessThan bound => accumulator < bound
  | GreaterThan bound => accumulator > bound

def Instruction.run (instruction: Instruction) (accumulator: Int): Int :=
  if instruction.condition.all (.holds accumulator) then instruction.operation.apply accumulator else accumulator

def piItemNumber: Int := 2026

def runProgram (instructions: List Instruction) (itemNumber: Int): Int :=
  instructions.foldLeft itemNumber (accumulator instruction => instruction.run accumulator)

def solvePart1 (instructions: List Instruction): Int := runProgram instructions piItemNumber
