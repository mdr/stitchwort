-- Chapter 7: recursion and termination.
import Std (Fail, List, Nat, Set, Text)

-- begin structural
def length: List a → Nat
  | [] => 0
  | [_, ..rest] => 1 + length rest

def factorial: Nat → Nat
  | 0 => 1
  | Succ n => Succ n * factorial n

test "structural" := length [1, 2, 3] == 3 ∧ factorial 5 == 120
-- end structural

-- begin accumulator
def reverseOnto (done: List a): List a → List a
  | [] => done
  | [x, ..rest] => reverseOnto [x, ..done] rest

test "an accumulator" := reverseOnto [] [1, 2, 3] == [3, 2, 1]
-- end accumulator

-- begin tailrec
@[tailrec]
def sumFrom (total: Nat): List Nat → Nat
  | [] => total
  | [x, ..rest] => sumFrom (total + x) rest

test "a loop" := sumFrom 0 [1, 2, 3] == 6
-- end tailrec

-- begin text-rest
def leadingDashes: Text → Nat
  | "-" ++ rest => 1 + leadingDashes rest
  | _ => 0

test "text rest" := leadingDashes "--verbose" == 2
-- end text-rest

-- begin decreasing
def digits (n: Nat): List Nat
    decreasing n
:=
  if n < 10 then [n] else digits (n / 10) ++ [n % 10]

test "decreasing" := digits 2025 == [2, 0, 2, 5]
-- end decreasing

-- begin gcd
def gcd (a b: Nat): Nat
    decreasing b
:=
  if a % b < b then gcd b (a % b) else a

test "gcd" := gcd 84 36 == 12
-- end gcd

-- begin countdown-check
def countdown (rounds acc: Nat): {Fail} Nat
    decreasing rounds
:=
  if rounds == 0 then Fail.fail "ran out"
  let next := acc + 1
  if next > 10 then next else countdown (rounds - 1) next

test "countdown" := Fail.toOption (() => countdown 20 0) == Some 11
-- end countdown-check

-- begin match-fact
def total (set: Set Nat): Nat
    decreasing set.size
:=
  match found: set.popMin with
    | None => 0
    | Some (least, rest) => least + total rest [decreasing := Set.sizePopMin set least rest found]

test "total" := total [3, 1, 2].toSet == 6
-- end match-fact

-- begin lexicographic
def ackermann (m n: Nat): Nat
    decreasing (m, n)
:=
  match m, n with
    | Zero, n => n + 1
    | Succ k, Zero => ackermann k 1
    | Succ k, Succ j => ackermann k (ackermann (Succ k) j)

test "ackermann" := ackermann 2 3 == 9
-- end lexicographic

-- begin lexicographic-triple
def minutesLeft (days hours minutes: Nat): Nat
    decreasing (days, hours, minutes)
:=
  if fewerMinutes: minutes - 1 < minutes then 1 + minutesLeft days hours (minutes - 1)
  else if fewerHours: hours - 1 < hours then 1 + minutesLeft days (hours - 1) 59
  else if fewerDays: days - 1 < days then 1 + minutesLeft (days - 1) 23 59
  else 0

test "minutesLeft" := minutesLeft 0 2 30 == 150 ∧ minutesLeft 1 0 0 == 1440
-- end lexicographic-triple

-- begin abilities
def paths (unvisited: Set Nat) (n: Nat): {Fail} Nat
    decreasing unvisited.size
:=
  if present: n ∈ unvisited then
    let fewer := Set.removeSmaller unvisited n present
    let a := paths (unvisited.remove n) (n + 1)
    let b := paths (unvisited.remove n) (n + 2)
    a + b
  else if n > 10 then Fail.fail "off the map"
  else 1

test "abilities" := Fail.toOption (() => paths [1, 2, 3].toSet 1) == Some 5
-- end abilities

-- begin mutual
def isEven: Nat → Bool
  | 0 => True
  | Succ n => isOdd n

def isOdd: Nat → Bool
  | 0 => False
  | Succ n => isEven n

test "mutual recursion" := isEven 10 ∧ isOdd 7
-- end mutual

-- begin mutual-types
type Rose = | Branch (label: Nat) (kids: Roses)

type Roses = | RNil | RCons (first: Rose) (rest: Roses)

def Rose.total: Rose → Nat
  | Branch label kids => label + Roses.total kids

def Roses.total: Roses → Nat
  | RNil => 0
  | RCons first rest => Rose.total first + Roses.total rest

test "types that refer to each other" := Rose.total (Branch 1 (RCons (Branch 2 RNil) (RCons (Branch 3 RNil) RNil))) == 6
-- end mutual-types

-- begin nested
type Packet = | Number (value: Nat) | Packets (items: List Packet)

def Packet.depth (packet: Packet): Nat
    decreasing Packet.size packet
:=
  match packet with
    | Number n => 0
    | Packets items => 1 + (items.attach.map (e => Packet.depth e.value) |> .foldLeft 0 Nat.max)

test "depth" := Packet.depth (Packets [Number 1, Packets [Number 2, Packets [Number 3]], Packets []]) == 3
-- end nested

-- begin optional
type Step = { cost: Nat, next: Option Step }

def Step.total (step: Step): Nat := match step with
  | { cost, next = Some rest } => cost + Step.total rest
  | { cost, next = None } => cost

test "steps" := Step.total { cost = 2, next = Some { cost = 3, next = None } } == 5
-- end optional

-- begin pairs
type Json = | Amount (value: Nat) | Object (fields: List (Text, Json))

def Json.total (json: Json): Nat := match json with
  | Amount value => value
  | Object fields => Json.totalOf fields

def Json.totalOf (parts: List (Text, Json)): Nat := match parts with
  | [] => 0
  | [(_, part), ..rest] => Json.total part + Json.totalOf rest

test "fields" := Json.total (Object [("a", Amount 1), ("b", Object [("c", Amount 2)])]) == 3
-- end pairs

-- begin trees
type Tree = | Leaf | Node (left: Tree) (value: Nat) (right: Tree)

def Tree.insert (tree: Tree) (value: Nat): Tree := match tree with
  | Leaf => Node Leaf value Leaf
  | Node left here right =>
    if value < here then Node (left.insert value) here right else Node left here (right.insert value)

def Tree.toList: Tree → List Nat
  | Leaf => []
  | Node left value right => left.toList ++ [value] ++ right.toList

def treeSort (values: List Nat): List Nat := values.foldLeft Leaf Tree.insert |> .toList

test "tree sort" := treeSort [5, 2, 8, 1] == [1, 2, 5, 8]
-- end trees
