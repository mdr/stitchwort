-- The value first and the arms after it, `e |> match`, in definitions with
-- abilities: the arms say what type the value has there too, as in one that
-- performs nothing (SW-7894; `examples/accept/match-arms-first.sw`).
namespace Probe
import Std (Fail, IO, Json, List, Nat, Option, Result, State, Text, Throw)

def read [a: Type] (text: Text): Option a := None

def size (text: Text): {Fail} Nat :=
  read text
    |> match
      | Some n => Succ n
      | None => Fail.fail "none"

def thrown (text: Text): {Throw Text} Nat :=
  read text
    |> match
      | Some n => Succ n
      | None => Throw.throw "none"

def anyRow (other: () → {e} Nat) (text: Text): {e} Nat :=
  read text
    |> match
      | Some n => Succ n
      | None => other ()

def several (text: Text): {Fail, State Nat, IO} Nat :=
  read text
    |> match
      | Some n =>
        State.put (Succ n)
        IO.print "found"
        State.get ()
      | None => Fail.fail "none"

-- The type is known on the next line.
def underLet (text: Text): {Fail} Nat :=
  let word :=
    read text
      |> match
        | Some word => word ++ "!"
        | None => Fail.fail "none"
  if word.isEmpty then 0 else word.length

def asArgument (text: Text): {Fail} Nat :=
  Nat.max 3
    (read text
      |> match
        | Some n => Succ n
        | None => Fail.fail "none")

def insideArm (text: Text): {Fail} Nat :=
  read text
    |> match
      | Some n => Succ n
      | None =>
        read "again"
          |> match
            | Some word => Text.length word
            | None => Fail.fail "none twice"

-- The value performs too: it runs first.
def ask (text: Text): {Fail} Option a := if text == "" then Fail.fail "empty" else None

def asked (text: Text): {Fail} Nat :=
  ask text
    |> match
      | Some n => Succ n
      | None => Fail.fail "none"

def numbered (text: Text): {Fail} Nat :=
  (1, read text)
    |> match
      | (k, Some n) => k + Succ n
      | _ => Fail.fail "none"

def each (words: List Text): {Fail} List Nat := words.map (word =>
  read word
    |> match
      | Some n => Succ n
      | None => Fail.fail "none")

@[json]
type Desk = { size: Text }

def Desk.load (text: Text): {Fail} Desk :=
  Json.decodeText text
    |> match
      | Ok desk => desk
      | Err error => Fail.fail "no desk: ${error.message}"

def handled (text: Text): Result Nat Text := Fail.toResult (() => size text)

theorem handledNone ∀ (text: Text): handled text = Err "none" := byComputing

test "nothing read" := handled "seven" == Err "none"

test "the value runs first" :=
  Fail.toResult (() => asked "") == Err "empty" ∧ Fail.toResult (() => asked "x") == Err "none"

test "in an arm" := Fail.toResult (() => insideArm "x") == Err "none twice"

test "a desk is loaded, or refused" :=
  Fail.toResult (() => (Desk.load "{\"size\":\"wide\"}").size) == Ok "wide"
    ∧ (Fail.toResult (() => (Desk.load "{}").size)).isErr

test "in a test" :=
  Fail.toResult (() =>
    read "x"
      |> match
        | Some n => Succ n
        | None => Fail.fail "here")
    == Err "here"
