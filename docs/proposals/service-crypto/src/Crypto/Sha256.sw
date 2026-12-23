-- SHA-256 (FIPS 180-4) and HMAC (RFC 2104) as pure definitions over lists of
-- bytes, with the official test vectors. A specification to test a host
-- operation against, not a hash to run in a service: see service-crypto.md.
namespace Crypto.Sha256

import Std (Char, List, Nat, Text)

-- A byte is a `Nat` below 256 and a word a `Nat` below 2^32, by convention
-- only: the byte-string type the network work brings would carry the bounds.

def wrap (n: Nat): Nat := n % 4294967296

def rotr (x count: Nat): Nat := Nat.or (Nat.shiftRight x count) (wrap (Nat.shiftLeft x (32 - count)))

def xor3 (a b c: Nat): Nat := Nat.xor a (Nat.xor b c)

def choose (x y z: Nat): Nat := Nat.xor (Nat.and x y) (Nat.and (4294967295 - x) z)

def majority (x y z: Nat): Nat := xor3 (Nat.and x y) (Nat.and x z) (Nat.and y z)

def bigSigma0 (x: Nat): Nat := xor3 (rotr x 2) (rotr x 13) (rotr x 22)

def bigSigma1 (x: Nat): Nat := xor3 (rotr x 6) (rotr x 11) (rotr x 25)

def smallSigma0 (x: Nat): Nat := xor3 (rotr x 7) (rotr x 18) (Nat.shiftRight x 3)

def smallSigma1 (x: Nat): Nat := xor3 (rotr x 17) (rotr x 19) (Nat.shiftRight x 10)

--| FIPS 180-4 §4.2.2: the first 32 bits of the fractional parts of the cube
--| roots of the first 64 primes.
def roundConstants: List Nat := [1116352408, 1899447441, 3049323471, 3921009573, 961987163, 1508970993, 2453635748,
  2870763221, 3624381080, 310598401, 607225278, 1426881987, 1925078388, 2162078206, 2614888103, 3248222580, 3835390401,
  4022224774, 264347078, 604807628, 770255983, 1249150122, 1555081692, 1996064986, 2554220882, 2821834349, 2952996808,
  3210313671, 3336571891, 3584528711, 113926993, 338241895, 666307205, 773529912, 1294757372, 1396182291, 1695183700,
  1986661051, 2177026350, 2456956037, 2730485921, 2820302411, 3259730800, 3345764771, 3516065817, 3600352804,
  4094571909, 275423344, 430227734, 506948616, 659060556, 883997877, 958139571, 1322822218, 1537002063, 1747873779,
  1955562222, 2024104815, 2227730452, 2361852424, 2428436474, 2756734187, 3204031479, 3329325298]

--| The eight working words.
type Chain = { a: Nat, b: Nat, c: Nat, d: Nat, e: Nat, f: Nat, g: Nat, h: Nat }

--| FIPS 180-4 §5.3.3.
def Chain.initial: Chain := {
  a = 1779033703,
  b = 3144134277,
  c = 1013904242,
  d = 2773480762,
  e = 1359893119,
  f = 2600822924,
  g = 528734635,
  h = 1541459225
}

def Chain.round (s: Chain) (step: Pair Nat Nat): Chain :=
  let t1 := s.h + bigSigma1 s.e + choose s.e s.f s.g + step.fst + step.snd
  let t2 := bigSigma0 s.a + majority s.a s.b s.c
  { a = wrap (t1 + t2), b = s.a, c = s.b, d = s.c, e = wrap (s.d + t1), f = s.e, g = s.f, h = s.g }

def Chain.add (s t: Chain): Chain := {
  a = wrap (s.a + t.a),
  b = wrap (s.b + t.b),
  c = wrap (s.c + t.c),
  d = wrap (s.d + t.d),
  e = wrap (s.e + t.e),
  f = wrap (s.f + t.f),
  g = wrap (s.g + t.g),
  h = wrap (s.h + t.h)
}

--| `count` more schedule words, newest first: W[t] = σ1(W[t-2]) + W[t-7] +
--| σ0(W[t-15]) + W[t-16].
def extend: (count: Nat) → (newestFirst: List Nat) → List Nat
  | Zero, recent => recent
  | Succ count, recent =>
    match recent with
      | [_, w2, _, _, _, _, w7, _, _, _, _, _, _, _, w15, w16, .._] =>
        extend count [wrap (smallSigma1 w2 + w7 + smallSigma0 w15 + w16), ..recent]
      | _ => recent

--| Big-endian 32-bit words from bytes.
def words: List Nat → List Nat
  | [b0, b1, b2, b3, ..rest] => [((b0 * 256 + b1) * 256 + b2) * 256 + b3, ..words rest]
  | _ => []

def Chain.block (s: Chain) (block: List Nat): Chain :=
  let schedule := (extend 48 (words block).reverse).reverse
  s.add (List.foldLeft (roundConstants.zip schedule) s Chain.round)

def Chain.blocks: (s: Chain) → (count: Nat) → (bytes: List Nat) → Chain
  | s, Zero, _ => s
  | s, Succ count, bytes => Chain.blocks (s.block (bytes.take 64)) count (bytes.drop 64)

--| `n` as `width` bytes, most significant first.
def bigEndian: (width: Nat) → (n: Nat) → List Nat
  | Zero, _ => []
  | Succ width, n => [Nat.shiftRight n (8 * width) % 256, ..bigEndian width n]

--| FIPS 180-4 §5.1.1: a one bit, zeros to 56 mod 64, the length in bits.
def pad (bytes: List Nat): List Nat :=
  bytes ++ [128] ++ List.replicate ((119 - bytes.length % 64) % 64) 0 ++ bigEndian 8 (bytes.length * 8)

--| The SHA-256 digest of `bytes`: 32 bytes.
def sha256 (bytes: List Nat): List Nat :=
  let padded := pad bytes
  let s := Chain.initial.blocks (padded.length / 64) padded
  [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h].concatMap (bigEndian 4)

--| HMAC-SHA-256 (RFC 2104): H((K ⊕ opad) ‖ H((K ⊕ ipad) ‖ message)).
def hmac (key message: List Nat): List Nat :=
  let short := if key.length ≤ 64 then key else sha256 key
  let block := short ++ List.replicate (64 - short.length) 0
  sha256 (block.map (Nat.xor 92) ++ sha256 (block.map (Nat.xor 54) ++ message))

def utf8 (text: Text): List Nat := text.toList.concatMap Char.utf8

def hexDigit (n: Nat): Char := match "0123456789abcdef".toList.drop n with
  | [c, .._] => c
  | [] => '?'

def hex (bytes: List Nat): Text := bytes.concatMap (b => [hexDigit (b / 16), hexDigit (b % 16)]) |> Text.fromList

-- FIPS 180-4's examples (the one-block and two-block messages) and the empty message.
test "sha256 of abc" := hex (sha256 (utf8 "abc")) == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

test "sha256 of nothing" := hex (sha256 []) == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

test "sha256 of two blocks" :=
  hex (sha256 (utf8 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"))
    == "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

-- RFC 4231 test cases 1 and 2.
test "hmac, RFC 4231 case 1" :=
  hex (hmac (List.replicate 20 11) (utf8 "Hi There"))
    == "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"

test "hmac, RFC 4231 case 2" :=
  hex (hmac (utf8 "Jefe") (utf8 "what do ya want for nothing?"))
    == "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
