-- (b) `a ++ b` where the left side's type is a synonym of `Bytes`, an
-- unknown solved later, a field, a call, a section, in a fold and a lambda.
import Std (Bytes, Byte, IO, List, Nat)

type Frame = Bytes

type Message = { head: Bytes, body: Bytes }

def crlf: Bytes := Bytes.fromNats [13, 10]

def frame (a: Frame) (b: Bytes): Frame := a ++ b

def frameRight (a: Bytes) (b: Frame): Bytes := a ++ b

def whole (m: Message): Bytes := m.head ++ crlf ++ m.body

def folded (pieces: List Bytes): Bytes := pieces.foldLeft Bytes.empty (acc piece => acc ++ piece)

def foldedRight (pieces: List Bytes): Bytes := pieces.foldRight Bytes.empty (piece acc => piece ++ acc)

def later (pieces: List Bytes): List Bytes :=
  let join := a b => a ++ b
  pieces.map (join crlf)

def sectionLeft (pieces: List Bytes): List Bytes := pieces.map (crlf ++)

def viaOption (a: Option Bytes) (b: Bytes): Bytes := match a with
  | Some first => first ++ b
  | None => Bytes.empty ++ b

def texts (a b: Text): Text := a ++ b ++ "!"

def lists (a b: List Byte): List Byte := a ++ b ++ [Byte.wrap 0]

theorem wholeLength ∀ (m: Message): (whole m).length = m.head.length + (2 + m.body.length) :=
  rewrite Bytes.lengthAppend m.head (crlf ++ m.body), Bytes.lengthAppend crlf m.body

theorem appendIsAppend ∀ (a b: Bytes): a ++ b = Bytes.append a b := byComputing

theorem appendToList ∀ (a b: Bytes): (a ++ b).toList = a.toList ++ b.toList := byComputing

def n (xs: List Nat): Bytes := Bytes.fromNats xs

test "frame" := (frame (n [1]) (n [2])).toNats == [1, 2] ∧ (frameRight (n [1]) (n [2])).toNats == [1, 2]
test "whole" := (whole { head = n [1], body = n [2, 3] }).toNats == [1, 13, 10, 2, 3]
test "folds" :=
  (folded [n [1], n [2], n [3]]).toNats == [1, 2, 3] ∧ (foldedRight [n [1], n [2], n [3]]).toNats == [1, 2, 3]
test "later" := (later [n [1], n []]).map (.toNats) == [[13, 10, 1], [13, 10]]
test "section" := (sectionLeft [n [1]]).map (.toNats) == [[13, 10, 1]]
test "option" := (viaOption (Some (n [9])) (n [8])).toNats == [9, 8] ∧ (viaOption None (n [8])).toNats == [8]
test "empty" := (Bytes.empty ++ Bytes.empty).length == 0 ∧ (n [1] ++ Bytes.empty) == n [1]

def main(): {IO} () :=
  IO.print "${(whole { head = n [1], body = n [2, 3] }).toNats} ${(folded [n [1], n [2], n [3]]).toNats}"
  IO.print "${(later [n [1], n []]).map (.toNats)} ${texts "a" "b"} ${(lists [Byte.wrap 1] []).map (.value)}"
