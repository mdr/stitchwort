-- (a) Number patterns on a `Byte` beside variables, in or-patterns, nested in
-- lists, records, tuples and options, in two columns, through a synonym, in
-- clauses, lambdas and `let`.
import Std (Bytes, Byte, IO, Nat)

type Octet = Byte

type Header = { kind: Byte, flags: Byte, length: Nat }

type Packet = | Ping (id: Byte) | Data (header: Header) (body: List Byte)

def two: Byte → Byte → Nat
  | 0, 0 => 0
  | 0, other => other.value
  | first, 0 => first.value + 1000
  | 1 | 2, 255 => 7
  | first, second => first.value + second.value + 2000

def octet (o: Octet): Nat := match o with
  | 7 => 70
  | other => other.value

def header (h: Header): Nat := match h with
  | { kind = 1, flags = 0, length } => length
  | { kind = 1, flags = (128 | 129), .. } => 1
  | { kind = 2, length = 0, .. } => 2
  | { kind, flags = 255, .. } => kind.value + 3
  | _ => 4

def packet: Packet → Nat
  | Ping 0 => 0
  | Ping id => id.value
  | Data ({ kind = 9, .. }) [] => 9
  | Data ({ kind = 9, .. }) [13, 10, ..rest] => rest.length + 10
  | Data _ [first, 0 | 1, .._] => first.value + 20
  | Data _ _ => 30

def optional: Option Byte → Nat
  | Some 0 => 0
  | Some 255 => 255
  | Some other => other.value + 1
  | None => 1000

def pairs: List (Pair Byte Byte) → Nat
  | [(13, 10), ..rest] => 1 + pairs rest
  | [(_, 0), ..rest] => 100 + pairs rest
  | [_, ..rest] => pairs rest
  | [] => 0

def isSpace: Byte → Bool := matches | 9 | 10 | 13 | 32

def countSpaces (bytes: Bytes): Nat := bytes.toList.filter (matches | 9 | 10 | 13 | 32) |> .length

def classify (bytes: List Byte): List Nat :=
  bytes.map (match
    | 0 => 0
    | 65 => 1
    | _ => 2)

def b (n: Nat): Byte := Byte.wrap n

theorem twoZero ∀ (p q: 0 < 256): two { value = 0, small = p } { value = 0, small = q } = 0 := byComputing

theorem headerLength ∀ (n: Nat): header { kind = b 1, flags = b 0, length = n } = n := byComputing

theorem optionalTop: optional (Some (b 255)) = 255 := byComputing

test "two" :=
  two (b 0) (b 0) == 0
    ∧ two (b 0) (b 5) == 5
    ∧ two (b 5) (b 0) == 1005
    ∧ two (b 1) (b 255) == 7
    ∧ two (b 2) (b 255) == 7
    ∧ two (b 3) (b 255) == 2258
    ∧ two (b 1) (b 254) == 2255
test "octet" := octet (b 7) == 70 ∧ octet (b 8) == 8
test "header" :=
  header { kind = b 1, flags = b 0, length = 44 } == 44
    ∧ header { kind = b 1, flags = b 129, length = 44 } == 1
    ∧ header { kind = b 1, flags = b 130, length = 44 } == 4
    ∧ header { kind = b 2, flags = b 130, length = 0 } == 2
    ∧ header { kind = b 2, flags = b 255, length = 0 } == 2
    ∧ header { kind = b 5, flags = b 255, length = 1 } == 8
test "packet" :=
  packet (Ping (b 0)) == 0
    ∧ packet (Ping (b 3)) == 3
    ∧ packet (Data { kind = b 9, flags = b 0, length = 0 } []) == 9
    ∧ packet (Data { kind = b 9, flags = b 0, length = 0 } [b 13, b 10, b 1, b 2]) == 12
    ∧ packet (Data { kind = b 9, flags = b 0, length = 0 } [b 13, b 1, b 2]) == 33
    ∧ packet (Data { kind = b 8, flags = b 0, length = 0 } [b 13, b 10]) == 30
    ∧ packet (Data { kind = b 8, flags = b 0, length = 0 } [b 13, b 0]) == 33
test "optional" :=
  optional (Some (b 0)) == 0 ∧ optional (Some (b 255)) == 255 ∧ optional (Some (b 7)) == 8 ∧ optional None == 1000
test "pairs" := pairs [(b 13, b 10), (b 1, b 0), (b 13, b 11), (b 13, b 10)] == 102
test "spaces" := isSpace (b 32) ∧ ¬isSpace (b 33) ∧ countSpaces (Bytes.fromNats [9, 65, 32, 10, 13, 11]) == 4
test "classify" := classify [b 0, b 65, b 66] == [0, 1, 2]

def main(): {IO} () :=
  IO.print "${two (b 3) (b 255)} ${octet (b 7)} ${header { kind = b 5, flags = b 255, length = 1 }}"
  IO.print "${packet (Data { kind = b 9, flags = b 0, length = 0 } [b 13, b 10, b 1, b 2])} ${optional (Some (b 7))}"
  IO.print
    "${pairs [(b 13, b 10), (b 1, b 0), (b 13, b 11), (b 13, b 10)]} ${countSpaces (Bytes.fromNats [9, 65, 32, 10, 13, 11])} ${classify [b 0, b 65, b 66]}"
