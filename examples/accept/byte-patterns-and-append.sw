-- `a ++ b` joins two `Bytes`, as it joins texts and lists, and a number is a
-- pattern on a `Byte`: `10` is the byte whose value is 10.
import Std (Bytes, Byte)

def crlf: Bytes := Bytes.fromNats [13, 10]

def line (content: Bytes): Bytes := content ++ crlf

-- `++` groups to the right and mixes with calls.
def framed (content: Bytes): Bytes := Bytes.fromNats [2] ++ content ++ Bytes.fromNats [3]

-- The type comes from the left side.
def joined: Bytes := crlf ++ crlf

-- A file that doesn't import `Bytes` can still join two.
def twice (bytes: Std.Bytes): Std.Bytes := bytes ++ bytes

def suffixed (pieces: List Bytes): List Bytes := pieces.map (++ crlf)

type Kind = | LineFeed | Return | Space | Other

def kindOf (byte: Byte): Kind := match byte with
  | 10 => LineFeed
  | 13 => Return
  | 32 => Space
  | _ => Other

def isBreak: Byte → Bool := matches | 10 | 13

-- The operator and the number patterns are the call and the record patterns
-- they stand for: in the hash snapshot `joinedCall` has `joined`'s hash, and
-- `kindOfRecord` has `kindOf`'s.
def joinedCall: Bytes := Bytes.append crlf crlf

def kindOfRecord (byte: Byte): Kind := match byte with
  | { value = 10, small = _ } => LineFeed
  | { value = 13, small = _ } => Return
  | { value = 32, small = _ } => Space
  | _ => Other

-- Nested in list, tuple and option patterns, and beside a record pattern.
def breakLength: List Byte → Nat
  | [10, .._] => 1
  | [13, 10, .._] => 2
  | _ => 0

def tagged: Pair Byte Nat → Nat
  | (0, n) => n
  | ({ value = 1, .. }, n) => n + 1
  | (255, n) => n + 255
  | (_, _) => 0

def firstOr (bytes: Bytes) (fallback: Nat): Nat := match bytes.uncons with
  | Some (0, _) => fallback
  | Some (first, _) => first.value
  | None => fallback

-- An or-pattern lists several bytes.
def width (byte: Byte): Nat := match byte with
  | 9 => 8
  | 10 | 13 => 0
  | _ => 1

-- A byte built with the value an arm names computes to that arm, whatever
-- the proof that it is small; and in the arm the byte's value is the number.
theorem kindOfTen ∀ (small: 10 < 256): kindOf { value = 10, small } = LineFeed := byComputing

theorem isBreakOfBreak ∀ (byte: Byte) (h: (width byte == 0) = True): isBreak byte = True := match byte with
  | 10 | 13 => byComputing
  | 9 => h

theorem lineLength ∀ (content: Bytes): (line content).length = content.length + 2 := Bytes.lengthAppend content crlf

test "append" := (line (Bytes.fromNats [65])).toNats == [65, 13, 10]
test "framed" := (framed crlf).toNats == [2, 13, 10, 3]
test "joined" := joined.length == 4
test "twice" := (twice crlf).toNats == [13, 10, 13, 10]
test "a section" := (suffixed [Bytes.empty]).map (.length) == [2]
test "line feed" := kindOf (Byte.wrap 10) == LineFeed ∧ kindOf (Byte.wrap 11) == Other
test "break" := isBreak (Byte.wrap 13) ∧ ¬isBreak (Byte.wrap 65)
test "nested in a list" := breakLength [Byte.wrap 13, Byte.wrap 10, Byte.wrap 65] == 2
test "tagged" := tagged (Byte.wrap 255, 1) == 256 ∧ tagged (Byte.wrap 1, 1) == 2
test "first" := firstOr (Bytes.fromNats [0, 7]) 5 == 5 ∧ firstOr (Bytes.fromNats [7]) 5 == 7
test "width" := width (Byte.wrap 9) == 8 ∧ width (Byte.wrap 13) == 0 ∧ width (Byte.wrap 65) == 1

def main(): {IO} () :=
  IO.print "${(line (Bytes.fromNats [104, 105])).toNats}"
  IO.print "${isBreak (Byte.wrap 10)} ${width (Byte.wrap 9)}"
