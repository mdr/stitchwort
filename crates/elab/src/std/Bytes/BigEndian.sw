--| Numbers as a fixed count of bytes, most significant first ("big-endian",
--| or network order): how binary protocols write a length or a count.
--| [`Bytes.bigEndian`] writes a number in a given width and
--| [`Bytes.toNatBigEndian`] reads one back, whatever the width: 2 and 4 bytes
--| are the usual ones, and any other works the same.
--|
--|   import Std (Bytes)
--|
--|   test "a length of 4 bytes, there and back" :=
--|     Bytes.bigEndian (width := 4) 258 == Bytes.fromNats [0, 0, 1, 2]
--|       ∧ (Bytes.fromNats [0, 0, 1, 2]).toNatBigEndian == 258
--|
--| The two undo each other. Reading what was written gives the number back
--| when it fits the width ([`Bytes.toNatBigEndianBigEndian`]), and writing
--| what was read, in the width it was read from, gives the bytes back,
--| always ([`Bytes.bigEndianToNatBigEndian`]). A number too big for the
--| width loses its high bytes ([`Bytes.bigEndian`] says how to check).
-- docs/proposals/postgres.md §9. Both are defined through the digits least
-- significant first, reversed: that way round the writer and the reader
-- each peel the same end of the list as the other builds, so each round
-- trip is one induction.

--| The last `width` base-256 digits of `n`, least significant first.
def Bytes.littleEndianDigits: (width: Nat) → (n: Nat) → List Byte
  | 0, _ => []
  | Succ fewer, n => [Byte.wrap n, ..Bytes.littleEndianDigits fewer (n / 256)]

--| The number whose base-256 digits these are, least significant first.
def Bytes.littleEndianValue: (digits: List Byte) → Nat
  | [] => 0
  | [low, ..higher] => Bytes.littleEndianValue higher * 256 + low.value

--| `n` as `width` bytes, most significant first: `Bytes.bigEndian (width :=
--| 2) 258` is the bytes 1 and 2. A smaller number is padded with zero bytes
--| at the front. One that doesn't fit, `256 ^ width` or more, loses its high
--| bytes (what is written is `n % 256 ^ width`), so a caller for whom that
--| would be wrong checks `n < Nat.pow 256 width` first. A width of 0 is no
--| bytes.
def Bytes.bigEndian (width n: Nat): Bytes := Bytes.fromList (Bytes.littleEndianDigits width n).reverse

--| The number these bytes write, most significant first:
--| `(Bytes.fromNats [1, 2]).toNatBigEndian` is 258. Any count of bytes is a
--| number, under `256 ^ bytes.length` ([`Bytes.toNatBigEndianLt`]); no
--| bytes are 0. To read a number from the front of a longer run, take its
--| bytes first: `(bytes.take 4).toNatBigEndian`.
def Bytes.toNatBigEndian (bytes: Bytes): Nat := Bytes.littleEndianValue bytes.toList.reverse

--| There are as many digits as were asked for.
theorem Bytes.lengthLittleEndianDigits ∀ (width n: Nat): (Bytes.littleEndianDigits width n).length = width :=
  match width with
    | 0 => byComputing
    | Succ fewer => rewrite Bytes.lengthLittleEndianDigits fewer (n / 256)

--| A number that fits in `width` digits is read back from them.
theorem Bytes.littleEndianValueDigits ∀ (width n: Nat)
    (fits: n < Nat.pow 256 width):
    Bytes.littleEndianValue (Bytes.littleEndianDigits width n) = n :=
  match width with
    | 0 => arithmetic
    | Succ fewer =>
      calc Bytes.littleEndianValue (Bytes.littleEndianDigits fewer (n / 256)) * 256 + n % 256
        _ = n / 256 * 256 + n % 256 :=
          rewrite Bytes.littleEndianValueDigits fewer (n / 256) (Nat.divLtOfLtMul n 256 (Nat.pow 256 fewer) arithmetic)
        _ = n := (Nat.divModEq n 256).flipped

--| Digits are written back from the number they are read as.
theorem Bytes.littleEndianDigitsValue ∀ (digits: List Byte):
    Bytes.littleEndianDigits digits.length (Bytes.littleEndianValue digits) = digits :=
  match digits with
    | [] => byComputing
    | [low, ..higher] =>
      let rest := Bytes.littleEndianValue higher
      let parts := Nat.divModAddMulSmall 256 rest low.value low.small
      let sum: rest * 256 + low.value = low.value + rest * 256 := Nat.addComm (rest * 256) low.value
      let first: Byte.wrap (rest * 256 + low.value) = low :=
        Byte.ext (Byte.wrap (rest * 256 + low.value)) low (rewrite sum, parts.right)
      rewrite first, sum, parts.left, Bytes.littleEndianDigitsValue higher

--| What digits are read as is under `256` to the power of their count.
theorem Bytes.littleEndianValueLt ∀ (digits: List Byte): Bytes.littleEndianValue digits < Nat.pow 256 digits.length :=
  match digits with
    | [] => byComputing
    | [low, ..higher] => arithmetic [Bytes.littleEndianValueLt higher, Nat.powSucc 256 higher.length]

--| [`Bytes.bigEndian`] gives exactly `width` bytes.
theorem Bytes.lengthBigEndian ∀ (width n: Nat): (Bytes.bigEndian width n).length = width :=
  rewrite List.lengthReverse (Bytes.littleEndianDigits width n), Bytes.lengthLittleEndianDigits width n

--| Written in `width` bytes and read back, a number that fits is itself.
theorem Bytes.toNatBigEndianBigEndian ∀ (width n: Nat)
    (fits: n < Nat.pow 256 width):
    (Bytes.bigEndian width n).toNatBigEndian = n :=
  rewrite List.reverseReverse (Bytes.littleEndianDigits width n), Bytes.littleEndianValueDigits width n fits

--| Read as a number and written back in as many bytes, bytes are
--| themselves: nothing is lost, leading zero bytes included.
theorem Bytes.bigEndianToNatBigEndian ∀ (bytes: Bytes): Bytes.bigEndian bytes.length bytes.toNatBigEndian = bytes :=
  match bytes with
    | { toList } =>
      rewrite (List.lengthReverse toList).flipped,
          Bytes.littleEndianDigitsValue toList.reverse,
          List.reverseReverse toList

--| What bytes are read as is under `256 ^ bytes.length`: two bytes are
--| under 65,536, four under 4,294,967,296.
theorem Bytes.toNatBigEndianLt ∀ (bytes: Bytes): bytes.toNatBigEndian < Nat.pow 256 bytes.length :=
  rewrite (List.lengthReverse bytes.toList).flipped then Bytes.littleEndianValueLt bytes.toList.reverse

test "Bytes.bigEndian: padded at the front, cut at the front, and no bytes for no width" :=
  Bytes.bigEndian (width := 2) 258 == Bytes.fromNats [1, 2]
    ∧ Bytes.bigEndian (width := 4) 258 == Bytes.fromNats [0, 0, 1, 2]
    ∧ Bytes.bigEndian (width := 4) 4294967295 == Bytes.fromNats [255, 255, 255, 255]
    ∧ Bytes.bigEndian (width := 2) 65536 == Bytes.fromNats [0, 0]
    ∧ Bytes.bigEndian (width := 1) 513 == Bytes.fromNats [1]
    ∧ Bytes.bigEndian (width := 0) 7 == Bytes.empty

test "Bytes.toNatBigEndian: any count of bytes, leading zeros and none" :=
  (Bytes.fromNats [1, 2]).toNatBigEndian == 258
    ∧ (Bytes.fromNats [0, 0, 1, 2]).toNatBigEndian == 258
    ∧ (Bytes.fromNats [255, 255, 255, 255]).toNatBigEndian == 4294967295
    ∧ (Bytes.fromNats [1, 0, 0, 0, 0, 0, 0, 0, 0]).toNatBigEndian == 18446744073709551616
    ∧ Bytes.empty.toNatBigEndian == 0

test "Bytes.bigEndian and toNatBigEndian: a number from the front of a message" :=
  let message := Bytes.concat [Bytes.bigEndian (width := 4) 5, "hello".utf8]
  (message.take 4).toNatBigEndian == 5 ∧ (message.drop 4).length == 5
