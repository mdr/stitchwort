-- A method that performs an ability runs where it is written, whatever stands
-- before the dot: a constructor as a variable of its type.
import Std (Fail)
import Std.Fail (fail)

type Refusal = | NoSuchTool | Busy (minutes: Nat)

def Refusal.refuse: Refusal → {Fail} Nat
  | NoSuchTool => fail "no tool"
  | Busy minutes => fail "busy for ${minutes}"

def Refusal.refuseAfter (refusal: Refusal) (steps: Nat): {Fail} Nat := if steps == 0 then 0 else refusal.refuse

def refused (body: () → {Fail} Nat): Bool := Fail.toResult body == Err "no tool"

def found (tool: Option Nat): {Fail} Nat :=
  let Some n := tool else NoSuchTool.refuse
  n

test "in an else" := refused (() => found None)

test "alone" := refused (() => NoSuchTool.refuse)

test "with its type's name" := refused (() => Refusal.NoSuchTool.refuse)

test "in brackets" := refused (() => (NoSuchTool).refuse)

test "piped" := refused (() => NoSuchTool |> .refuse)

test "given an argument" := refused (() => NoSuchTool.refuseAfter 1)

test "in an operation" := refused (() => NoSuchTool.refuse + 1)

test "before another dot" := refused (() => NoSuchTool.refuse.min 1)

-- Nothing uses the value, and the call still runs.
def bound (): {Fail} Nat :=
  let _number := NoSuchTool.refuse
  5

def boundInBrackets (): {Fail} Nat :=
  let _number := (NoSuchTool).refuse
  5

def boundByPipe (): {Fail} Nat :=
  let _number := NoSuchTool |> .refuse
  5

def dropped (): {Fail} Nat :=
  let _ := NoSuchTool.refuse
  5

def listed (): {Fail} Nat := [NoSuchTool.refuse].length

def second (_first: a) (n: Nat): Nat := n

def argument (): {Fail} Nat := second NoSuchTool.refuse 5

def line (): {Fail} Nat :=
  NoSuchTool.refuse
  5

test "in a let" := refused bound

test "in a let, in brackets" := refused boundInBrackets

test "in a let, piped" := refused boundByPipe

test "in a let _" := refused dropped

test "in a list" := refused listed

test "as an argument" := refused argument

test "on a line of its own" := refused line

-- A type with a parameter that nothing says yet.
type Slot (a: Type) = | Vacant | Full (item: a)

def Slot.take: Slot a → {Fail} a
  | Vacant => fail "no tool"
  | Full item => item

def taken (): {Fail} Nat :=
  let _number: Nat := Vacant.take
  5

test "a type with a parameter" := refused taken

-- A constructor named like its type.
type Lone = | Lone

def Lone.go: Lone → {Fail} Nat
  | Lone.Lone => fail "no tool"

def gone (): {Fail} Nat :=
  let _number := Lone.Lone.go
  5

test "a constructor named like its type" := refused gone
