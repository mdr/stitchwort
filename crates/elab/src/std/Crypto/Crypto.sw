--| `Crypto`: SHA-256 and what is built on it: [`Crypto.sha256`],
--| [`Crypto.hmacSha256`], [`Crypto.pbkdf2HmacSha256`], and for secrets
--| [`Crypto.sameBytes`], a comparison, and [`Crypto.xor`].
--|
--|   import Std (Bytes, Crypto, Text)
--|
--|   test "a message's code under a key, checked" :=
--|     let code := Crypto.hmacSha256 "Jefe".utf8 "what do ya want for nothing?".utf8
--|     code.length == 32 ∧ Crypto.sameBytes code (Crypto.hmacSha256 "Jefe".utf8 "what do ya want for nothing?".utf8)
--|
--| **Defined here, run by a library.** Each of the five is defined in this
--| file, written to be read against its standard: SHA-256 from FIPS 180-4,
--| HMAC from RFC 2104, PBKDF2 from RFC 8018 §5.2. That definition is what
--| the function *means*, and what a proof sees. When a program runs
--| (`stitchwort run`, `--native`, a built executable), Rust library code
--| runs in its place: the crates `sha2`, `hmac` and `subtle`
--| (crates/rt/src/crypto.rs lists what is trusted). Tests check that the
--| two agree, on the standards' own examples, on every length across the
--| block boundaries and on random inputs, on every runner. **Nothing is
--| proved about that agreement**: it is trusted, as the compiler's other
--| fast operations are. Under `--js` and in the reference evaluator the
--| definitions run as written: right, and slow (a 4,096-round
--| [`Crypto.pbkdf2HmacSha256`] takes minutes, where the library code
--| takes milliseconds).
--|
--| **Proofs never use the library's answer.** The kernel has no access to
--| the Rust code; `byComputing` and `byDecision` compute with the
--| definitions, at about half a minute a block. So a theorem here can't be
--| made wrong by a bug in the library, and one about a long message is
--| out of reach.
--| The digest of a message that a proof doesn't know, as in a rule about
--| whoever's token a request carries, isn't worked out: it stays a call.
--|
--| **What this doesn't give.** That SHA-256 is hard to invert is an
--| assumption every user of it makes, not a theorem. The definitions take
--| time that depends on their input; only the library code, when the
--| program runs, is written not to, and its authors call that a best
--| effort. Compare a secret with [`Crypto.sameBytes`], never `==`.
-- docs/proposals/service-crypto.md §2 and §5 (D4207).

-- SHA-256, FIPS 180-4 (https://csrc.nist.gov/pubs/fips/180-4/upd1/final).
-- A word is a `Nat` below 2^32; a message is the list of its bytes' numbers.

--| A sum as a 32-bit word: addition is modulo 2^32 (FIPS 180-4 §3.2).
def Crypto.Sha256.wrap (n: Nat): Nat := n % 4294967296

--| ROTR^count(x), a 32-bit word rotated right (§3.2); `count` under 32.
def Crypto.Sha256.rotr (x count: Nat): Nat :=
  Nat.or (Nat.shiftRight x count) (Crypto.Sha256.wrap (Nat.shiftLeft x (32 - count)))

--| The exclusive or of three words.
def Crypto.Sha256.xor3 (a b c: Nat): Nat := Nat.xor a (Nat.xor b c)

--| Ch(x, y, z) = (x ∧ y) ⊕ (¬x ∧ z) (§4.1.2, 4.2).
def Crypto.Sha256.choose (x y z: Nat): Nat := Nat.xor (Nat.and x y) (Nat.and (4294967295 - x) z)

--| Maj(x, y, z) = (x ∧ y) ⊕ (x ∧ z) ⊕ (y ∧ z) (§4.1.2, 4.3).
def Crypto.Sha256.majority (x y z: Nat): Nat := Crypto.Sha256.xor3 (Nat.and x y) (Nat.and x z) (Nat.and y z)

--| Σ0(x) = ROTR² ⊕ ROTR¹³ ⊕ ROTR²² (§4.1.2, 4.4).
def Crypto.Sha256.bigSigma0 (x: Nat): Nat :=
  Crypto.Sha256.xor3 (Crypto.Sha256.rotr x 2) (Crypto.Sha256.rotr x 13) (Crypto.Sha256.rotr x 22)

--| Σ1(x) = ROTR⁶ ⊕ ROTR¹¹ ⊕ ROTR²⁵ (§4.1.2, 4.5).
def Crypto.Sha256.bigSigma1 (x: Nat): Nat :=
  Crypto.Sha256.xor3 (Crypto.Sha256.rotr x 6) (Crypto.Sha256.rotr x 11) (Crypto.Sha256.rotr x 25)

--| σ0(x) = ROTR⁷ ⊕ ROTR¹⁸ ⊕ SHR³ (§4.1.2, 4.6).
def Crypto.Sha256.smallSigma0 (x: Nat): Nat :=
  Crypto.Sha256.xor3 (Crypto.Sha256.rotr x 7) (Crypto.Sha256.rotr x 18) (Nat.shiftRight x 3)

--| σ1(x) = ROTR¹⁷ ⊕ ROTR¹⁹ ⊕ SHR¹⁰ (§4.1.2, 4.7).
def Crypto.Sha256.smallSigma1 (x: Nat): Nat :=
  Crypto.Sha256.xor3 (Crypto.Sha256.rotr x 17) (Crypto.Sha256.rotr x 19) (Nat.shiftRight x 10)

--| K, the 64 round constants (§4.2.2): the first 32 bits of the fractional
--| parts of the cube roots of the first 64 primes.
def Crypto.Sha256.roundConstants: List Nat := [1116352408, 1899447441, 3049323471, 3921009573, 961987163, 1508970993,
  2453635748, 2870763221, 3624381080, 310598401, 607225278, 1426881987, 1925078388, 2162078206, 2614888103, 3248222580,
  3835390401, 4022224774, 264347078, 604807628, 770255983, 1249150122, 1555081692, 1996064986, 2554220882, 2821834349,
  2952996808, 3210313671, 3336571891, 3584528711, 113926993, 338241895, 666307205, 773529912, 1294757372, 1396182291,
  1695183700, 1986661051, 2177026350, 2456956037, 2730485921, 2820302411, 3259730800, 3345764771, 3516065817,
  3600352804, 4094571909, 275423344, 430227734, 506948616, 659060556, 883997877, 958139571, 1322822218, 1537002063,
  1747873779, 1955562222, 2024104815, 2227730452, 2361852424, 2428436474, 2756734187, 3204031479, 3329325298]

--| The eight working words, and the hash value between blocks.
type Crypto.Sha256.Chain = {
  a: Nat,
  b: Nat,
  c: Nat,
  d: Nat,
  e: Nat,
  f: Nat,
  g: Nat,
  h: Nat
}

--| H(0), the initial hash value (§5.3.3).
def Crypto.Sha256.Chain.initial: Crypto.Sha256.Chain := {
  a = 1779033703,
  b = 3144134277,
  c = 1013904242,
  d = 2773480762,
  e = 1359893119,
  f = 2600822924,
  g = 528734635,
  h = 1541459225
}

--| One of the 64 rounds (§6.2.2, step 3), with `step` the round's constant
--| K_t and schedule word W_t.
def Crypto.Sha256.Chain.round (s: Crypto.Sha256.Chain) (step: Pair Nat Nat): Crypto.Sha256.Chain :=
  let t1 := s.h + Crypto.Sha256.bigSigma1 s.e + Crypto.Sha256.choose s.e s.f s.g + step.fst + step.snd
  let t2 := Crypto.Sha256.bigSigma0 s.a + Crypto.Sha256.majority s.a s.b s.c
  {
    a = Crypto.Sha256.wrap (t1 + t2),
    b = s.a,
    c = s.b,
    d = s.c,
    e = Crypto.Sha256.wrap (s.d + t1),
    f = s.e,
    g = s.f,
    h = s.g
  }

--| The working words added into the hash value, word by word (§6.2.2, step 4).
def Crypto.Sha256.Chain.add (s t: Crypto.Sha256.Chain): Crypto.Sha256.Chain := {
  a = Crypto.Sha256.wrap (s.a + t.a),
  b = Crypto.Sha256.wrap (s.b + t.b),
  c = Crypto.Sha256.wrap (s.c + t.c),
  d = Crypto.Sha256.wrap (s.d + t.d),
  e = Crypto.Sha256.wrap (s.e + t.e),
  f = Crypto.Sha256.wrap (s.f + t.f),
  g = Crypto.Sha256.wrap (s.g + t.g),
  h = Crypto.Sha256.wrap (s.h + t.h)
}

--| `count` more words of the message schedule, newest first (§6.2.2, step
--| 1): W_t = σ1(W_{t-2}) + W_{t-7} + σ0(W_{t-15}) + W_{t-16}.
@[allow "arbitrary-fuel"] -- not fuel: FIPS 180-4 asks for 48 more words
def Crypto.Sha256.extend: (count: Nat) → (newestFirst: List Nat) → List Nat
  | Zero, recent => recent
  | Succ count, recent =>
    match recent with
      | [_, w2, _, _, _, _, w7, _, _, _, _, _, _, _, w15, w16, .._] => Crypto.Sha256.extend count [
        Crypto.Sha256.wrap (Crypto.Sha256.smallSigma1 w2 + w7 + Crypto.Sha256.smallSigma0 w15 + w16),
        ..recent
      ]
      | _ => recent

--| Bytes as 32-bit words, most significant byte first (§3.1).
def Crypto.Sha256.words: List Nat → List Nat
  | [b0, b1, b2, b3, ..rest] => [((b0 * 256 + b1) * 256 + b2) * 256 + b3, ..Crypto.Sha256.words rest]
  | _ => []

--| The hash value after one more 64-byte block (§6.2.2).
def Crypto.Sha256.Chain.block (s: Crypto.Sha256.Chain) (block: List Nat): Crypto.Sha256.Chain :=
  let schedule := (Crypto.Sha256.extend 48 (Crypto.Sha256.words block).reverse).reverse
  s.add (List.foldLeft (Crypto.Sha256.roundConstants.zip schedule) s Crypto.Sha256.Chain.round)

--| The hash value after `count` more blocks of `bytes`.
def Crypto.Sha256.Chain.blocks: (s: Crypto.Sha256.Chain) → (count: Nat) → (bytes: List Nat) → Crypto.Sha256.Chain
  | s, Zero, _ => s
  | s, Succ count, bytes => Crypto.Sha256.Chain.blocks (s.block (bytes.take 64)) count (bytes.drop 64)

--| `n` as `width` bytes, most significant first.
def Crypto.Sha256.bigEndian: (width: Nat) → (n: Nat) → List Nat
  | Zero, _ => []
  | Succ width, n => [Nat.shiftRight n (8 * width) % 256, ..Crypto.Sha256.bigEndian width n]

--| The message padded to whole blocks (§5.1.1): a one bit, zero bits until
--| 8 bytes short of a block, then the message's length in bits as 8 bytes.
def Crypto.Sha256.pad (bytes: List Nat): List Nat :=
  bytes ++ [128] ++ List.replicate ((119 - bytes.length % 64) % 64) 0 ++ Crypto.Sha256.bigEndian 8 (bytes.length * 8)

--| The digest of a message that is `blocks` blocks when padded: the hash
--| value after all of them, as 32 bytes (§6.2.2).
-- Which arm it is hangs on `blocks` alone, so that in a proof the digest of a
-- message nobody knows is one call that waits. Without the match it would be
-- its eight words, each cut into bytes, with the padded message written out
-- in every one: millions of parts under an HMAC or `Crypto.hex` (SW-8771).
-- Padding leaves no message with no blocks.
def Crypto.Sha256.digest: (blocks: Nat) → (message: List Nat) → Bytes
  | Zero, _ => Bytes.empty
  | Succ more, message =>
    let s := Crypto.Sha256.Chain.initial.blocks (Succ more) (Crypto.Sha256.pad message)
    Bytes.fromNats ([s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h].concatMap (Crypto.Sha256.bigEndian 4))

--| SHA-256 as FIPS 180-4 defines it, computed on the list of bytes. This
--| always runs as written, on every runner: it is what
--| [`Crypto.sha256`]'s library code is tested against. Slow; a program
--| calls [`Crypto.sha256`].
-- Padding adds 9 bytes and then fills the last block, so the blocks are those
-- that 72 more bytes would fill. They are counted as a list's length because
-- that waits for an unknown message; a sum with 72 in it doesn't.
def Crypto.Sha256.asDefined (message: Bytes): Bytes :=
  let bytes := message.toNats
  Crypto.Sha256.digest ((bytes ++ List.replicate 72 0).length / 64) bytes

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The SHA-256 digest of `message` (FIPS 180-4): 32 bytes. One pass over
--| the message when run.
def Crypto.sha256 (message: Bytes): Bytes := Crypto.Sha256.asDefined message

-- HMAC, RFC 2104 (https://www.rfc-editor.org/rfc/rfc2104), §2.

--| Each byte of `bytes` exclusive-ored with `pad`.
def Crypto.Hmac.xorEach (pad: Nat) (bytes: Bytes): Bytes := Bytes.fromNats (bytes.toNats.map (Nat.xor pad))

--| HMAC over `hash`, a hash function whose blocks are 64 bytes (RFC 2104
--| §2, with B = 64): `H((K ⊕ opad) ‖ H((K ⊕ ipad) ‖ message))`, where K is
--| the key filled with zeros to a block, a key longer than a block being
--| hashed first; ipad is the byte 0x36 repeated and opad 0x5C.
--| [`Crypto.hmacSha256`] is this over [`Crypto.sha256`]; over
--| [`Crypto.Sha256.asDefined`] it runs wholly as written.
def Crypto.Hmac.over (hash: Bytes → Bytes) (key message: Bytes): Bytes :=
  let short := if key.length ≤ 64 then key else hash key
  let block := short ++ Bytes.fromNats (List.replicate (64 - short.length) 0)
  hash (Crypto.Hmac.xorEach 92 block ++ hash (Crypto.Hmac.xorEach 54 block ++ message))

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| HMAC-SHA-256 of `message` under `key` (RFC 2104 over FIPS 180-4): 32
--| bytes, which only somebody holding `key` can make or check. A key of
--| any length is taken. Check one with [`Crypto.sameBytes`].
def Crypto.hmacSha256 (key message: Bytes): Bytes := Crypto.Hmac.over Crypto.sha256 key message

-- PBKDF2, RFC 8018 (https://www.rfc-editor.org/rfc/rfc8018) §5.2.

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The exclusive or of two runs of bytes, byte by byte, as long as the
--| shorter. Library code when run, with no branch on a byte, so that keys
--| can be combined by it.
def Crypto.xor (a b: Bytes): Bytes := Bytes.fromNats (List.zipWith a.toNats b.toNats Nat.xor)

--| `U_k ⊕ … ⊕ U_{k+rounds}` added into `sum`, where `previous` is U_k's
--| predecessor: each U is the function of the one before.
def Crypto.Pbkdf2.rounds (prf: Bytes → Bytes): (rounds: Nat) → (previous: Bytes) → (sum: Bytes) → Bytes
  | Zero, _, sum => sum
  | Succ rounds, previous, sum =>
    let next := prf previous
    Crypto.Pbkdf2.rounds prf rounds next (Crypto.xor sum next)

--| PBKDF2's first block, T_1 = F(P, S, c, 1) of RFC 8018 §5.2, over the
--| keyed function `prf` (the RFC's PRF, as `prf password data`): `U_1 ⊕ U_2
--| ⊕ … ⊕ U_c` with `U_1 = PRF(P, S ‖ INT(1))`, INT(1) being the bytes 0, 0,
--| 0, 1, and `U_k = PRF(P, U_{k-1})`. A count of 0 is taken as 1.
def Crypto.Pbkdf2.firstBlock (prf: Bytes → Bytes → Bytes) (password salt: Bytes) (iterations: Nat): Bytes :=
  let first := prf password (salt ++ Bytes.fromNats [0, 0, 0, 1])
  Crypto.Pbkdf2.rounds (prf password) (iterations - 1) first first

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| A key made from a password: PBKDF2 with HMAC-SHA-256 (RFC 8018 §5.2),
--| its first block, so 32 bytes; RFC 5802's `Hi`. Slow by design: it costs
--| `iterations` HMACs (each two hashes), so that guessing passwords does
--| too. A count of 0 is taken as 1. When run with a step limit it is
--| charged a hundred steps a round, so an absurd count ends as out of steps.
def Crypto.pbkdf2HmacSha256 (password salt: Bytes) (iterations: Nat): Bytes :=
  Crypto.Pbkdf2.firstBlock Crypto.hmacSha256 password salt iterations

--| Bytes in hexadecimal, two lowercase digits a byte, as digests are
--| written: `Crypto.hex (Bytes.fromNats [0, 171])` is `"00ab"`.
def Crypto.hex (bytes: Bytes): Text :=
  let digit := (n: Nat) => ("0123456789abcdef".slice n (n + 1))
  Text.concat (bytes.toNats.map (byte => digit (byte / 16) ++ digit (byte % 16)))

--| The SHA-256 of a text's UTF-8 bytes, in hex: what `sha256sum` prints
--| for a file holding exactly that text, and what PostgreSQL's
--| `encode(sha256(convert_to(text, 'UTF8')), 'hex')` gives.
--| `Crypto.sha256Hex "abc"` begins `ba7816bf`.
def Crypto.sha256Hex (text: Text): Text := Crypto.hex (Crypto.sha256 text.utf8)

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| Whether the two are the same bytes: `a == b` ([`Crypto.sameBytesIff`]).
--| When a program runs, the time it takes depends on the lengths only, not
--| on where the two differ (as far as the library, Rust's `subtle`,
--| manages: its authors call it a best effort), where `==` stops at the
--| first difference and so tells an attacker how much of a guess was
--| right. For anything checked against a secret: a signature, a token, a
--| password's key. Lengths aren't hidden: different lengths answer at once.
def Crypto.sameBytes (a b: Bytes): Bool := a == b

--| [`Crypto.sameBytes`] is equality.
theorem Crypto.sameBytesIff ∀ (a b: Bytes): Crypto.sameBytes a b = (a == b) := byComputing
