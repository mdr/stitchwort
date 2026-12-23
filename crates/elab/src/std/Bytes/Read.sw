--| What a reader of a text protocol does with [`Bytes`]: cutting at a
--| separator, trimming blanks, ASCII letters without their case, and
--| numbers in decimal and hexadecimal. Each is defined on the operations
--| of Bytes.sw; none has a native of its own.
-- docs/proposals/http.md §2 and §4.3 are the first users.

-- Cutting at a separator

--| The pieces of `bytes` between occurrences of `separator`, newest first,
--| onto `pieces`.
@[tailrec]
def Bytes.splitOnto (separator: Bytes) (pieces: List Bytes) (bytes: Bytes): List Bytes
    decreasing bytes.length
:=
  if some: 0 < separator.length then
    match found: bytes.find 0 separator with
      | Some at =>
        Bytes.splitOnto separator
          [bytes.take at, ..pieces]
          (bytes.drop (at + separator.length))
          [decreasing := Bytes.findDropLength bytes 0 separator at found some]
      | None => [bytes, ..pieces]
  else [bytes, ..pieces]

--| The pieces of `bytes` between occurrences of `separator`, in order:
--| `"a, b".utf8.split ", ".utf8` is the bytes of `a` and of `b`. There is
--| always at least one piece; a separator at the start or the end leaves
--| an empty piece there, and no bytes as the separator leave `bytes` whole.
--| The pieces share the buffer.
def Bytes.split (bytes separator: Bytes): List Bytes := (Bytes.splitOnto separator [] bytes).reverse

test "Bytes.split" :=
  "a, b,, c".utf8.split ", ".utf8 == ["a".utf8, "b,".utf8, "c".utf8]
    ∧ ",a,".utf8.split ",".utf8 == [Bytes.empty, "a".utf8, Bytes.empty]
    ∧ "abc".utf8.split ",".utf8 == ["abc".utf8]
    ∧ "abc".utf8.split Bytes.empty == ["abc".utf8]
    ∧ Bytes.empty.split ",".utf8 == [Bytes.empty]

-- Blanks

--| Whether a byte is a space or a tab: HTTP's optional whitespace (RFC
--| 9110 §5.6.3).
def Byte.isBlank (byte: Byte): Bool := byte.value == 32 ∨ byte.value == 9

--| The bytes without the spaces and tabs at either end. The piece shares
--| the buffer.
def Bytes.trimBlanks (bytes: Bytes): Bytes := bytes.dropWhile Byte.isBlank |> .dropEndWhile Byte.isBlank

test "Bytes.trimBlanks" :=
  " \t text/html \t".utf8.trimBlanks == "text/html".utf8
    ∧ " \t ".utf8.trimBlanks == Bytes.empty
    ∧ "a b".utf8.trimBlanks == "a b".utf8
    ∧ "\na\n".utf8.trimBlanks == "\na\n".utf8

-- ASCII letters

--| An ASCII capital letter as its small letter; any other byte as it is.
def Byte.toAsciiLower (byte: Byte): Byte :=
  if 65 ≤ byte.value ∧ byte.value ≤ 90 then Byte.wrap (byte.value + 32) else byte

--| The bytes with each ASCII capital letter as its small letter, and every
--| other byte (those above 127 too) as it is: how a header's name is
--| compared.
def Bytes.toAsciiLower (bytes: Bytes): Bytes := bytes.map Byte.toAsciiLower

--| Whether two runs of bytes are the same but for the case of their ASCII
--| letters: `name.equalsIgnoringAsciiCase "content-length".utf8`.
def Bytes.equalsIgnoringAsciiCase (bytes other: Bytes): Bool :=
  bytes.length == other.length ∧ bytes.toAsciiLower == other.toAsciiLower

test "Bytes.toAsciiLower" :=
  "Content-Length: 12 É".utf8.toAsciiLower == "content-length: 12 É".utf8 ∧ "@[`{".utf8.toAsciiLower == "@[`{".utf8
test "Bytes.equalsIgnoringAsciiCase" :=
  "Content-Length".utf8.equalsIgnoringAsciiCase "content-length".utf8
    ∧ !("Content-Length".utf8.equalsIgnoringAsciiCase "content-lengt".utf8)
    ∧ !("é".utf8.equalsIgnoringAsciiCase "É".utf8)

-- Numbers

--| The value of an ASCII decimal digit, `0` to `9`.
def Byte.decimalDigit (byte: Byte): Option Nat :=
  if 48 ≤ byte.value ∧ byte.value ≤ 57 then Some (byte.value - 48) else None

--| The value of an ASCII hexadecimal digit: `0` to `9`, `a` to `f` or `A`
--| to `F`.
def Byte.hexDigit (byte: Byte): Option Nat :=
  if 48 ≤ byte.value ∧ byte.value ≤ 57 then Some (byte.value - 48)
  else if 97 ≤ byte.value ∧ byte.value ≤ 102 then Some (byte.value - 87)
  else if 65 ≤ byte.value ∧ byte.value ≤ 70 then Some (byte.value - 55)
  else None

--| Whether a byte is an ASCII decimal digit.
def Byte.isDecimalDigit (byte: Byte): Bool := byte.decimalDigit.isSome

--| Whether a byte is an ASCII hexadecimal digit.
def Byte.isHexDigit (byte: Byte): Bool := byte.hexDigit.isSome

--| The number whose digits in `base` are `value`'s and then these bytes',
--| or `None` if a byte is no digit.
@[tailrec]
def Bytes.digitsOnto (digit: Byte → Option Nat) (base: Nat): (value: Nat) → (bytes: List Byte) → Option Nat
  | value, [] => Some value
  | value, [byte, ..rest] =>
    match digit byte with
      | Some d => Bytes.digitsOnto digit base (value * base + d) rest
      | None => None

--| The number these bytes write in `base`, if there are from 1 to
--| `maxDigits` of them and each is a digit.
def Bytes.toNatIn (bytes: Bytes) (digit: Byte → Option Nat) (base maxDigits: Nat): Option Nat :=
  if bytes.isEmpty ∨ maxDigits < bytes.length then None else Bytes.digitsOnto digit base 0 bytes.toList

--| The number these bytes write in decimal: `"1024".utf8.toNatDecimal
--| (maxDigits := 19)` is `Some 1024`. `None` unless every byte is a digit
--| `0` to `9` and there are from 1 to `maxDigits` of them (leading zeros
--| count), so no sign, no blanks, and a long run of digits from the
--| network is refused before any arithmetic: the result is under
--| `10 ^ maxDigits`.
def Bytes.toNatDecimal (bytes: Bytes) (maxDigits: Nat): Option Nat := bytes.toNatIn Byte.decimalDigit 10 maxDigits

--| The number these bytes write in hexadecimal, in either case:
--| `"1aF".utf8.toNatHex (maxDigits := 8)` is `Some 431`. `None` unless
--| every byte is a hexadecimal digit and there are from 1 to `maxDigits`
--| of them, so the result is under `16 ^ maxDigits`; no `0x`.
def Bytes.toNatHex (bytes: Bytes) (maxDigits: Nat): Option Nat := bytes.toNatIn Byte.hexDigit 16 maxDigits

test "Bytes.toNatDecimal" :=
  "1024".utf8.toNatDecimal (maxDigits := 19) == Some 1024
    ∧ "007".utf8.toNatDecimal (maxDigits := 3) == Some 7
    ∧ "1024".utf8.toNatDecimal (maxDigits := 3) == None
    ∧ Bytes.empty.toNatDecimal (maxDigits := 3) == None
    ∧ "12a".utf8.toNatDecimal (maxDigits := 3) == None
    ∧ "+1".utf8.toNatDecimal (maxDigits := 3) == None
    ∧ " 1".utf8.toNatDecimal (maxDigits := 3) == None
test "Bytes.toNatHex" :=
  "1aF".utf8.toNatHex (maxDigits := 8) == Some 431
    ∧ "0".utf8.toNatHex (maxDigits := 8) == Some 0
    ∧ "123456789".utf8.toNatHex (maxDigits := 8) == None
    ∧ "1g".utf8.toNatHex (maxDigits := 8) == None
    ∧ Bytes.empty.toNatHex (maxDigits := 8) == None
