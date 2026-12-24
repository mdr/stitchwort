-- Tests of `Crypto` (Crypto/Crypto.sw) on the standards' own examples. The
-- library's tests run on the reference evaluator, where every function
-- here is its definition as written, so these test the definitions, and
-- are few: a block takes a good part of a second.
-- crates/cli/tests/running/crypto.rs has the rest of the standards'
-- examples and compares the definitions with the library code that runs in
-- their place, on every runner.

--| A byte repeated.
def Crypto.Tests.repeated (byte count: Nat): Bytes := Bytes.fromNats (List.replicate count byte)

-- FIPS 180-4's examples: "abc" (one block) and the 448-bit message (two
-- blocks), from NIST's "SHA-256 example values"; and the empty message.
def Crypto.Tests.sha256Vectors: List (Text, Text) := [
  ("abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
  ("", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
  (
    "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
  )
]

test "Crypto.sha256: FIPS 180-4's examples" :=
  Crypto.Tests.sha256Vectors.all ((message, digest) => Crypto.hex (Crypto.sha256 message.utf8) == digest)

test "Crypto.sha256Hex: a text's digest as sha256sum prints it, and bytes in hex" :=
  Crypto.sha256Hex "abc" == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    ∧ Crypto.hex (Bytes.fromNats [0, 171, 255]) == "00abff"
    ∧ Crypto.hex Bytes.empty == ""

-- RFC 4231's test cases 1 and 2: key, data, HMAC-SHA-256.
test "Crypto.hmacSha256: RFC 4231's first two cases" :=
  Crypto.hex (Crypto.hmacSha256 (Crypto.Tests.repeated 11 20) "Hi There".utf8)
    == "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"
    ∧ Crypto.hex (Crypto.hmacSha256 "Jefe".utf8 "what do ya want for nothing?".utf8)
      == "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"

-- RFC 7914 §11's PBKDF2-HMAC-SHA-256 vector with one iteration, of which
-- one block is the first 32 bytes.
test "Crypto.pbkdf2HmacSha256: RFC 7914's vector with one iteration" :=
  Crypto.hex (Crypto.pbkdf2HmacSha256 "passwd".utf8 "salt".utf8 1)
    == "55ac046e56e3089fec1691c22544b605f94185216dde0465e68b9d57c20dacbc"

test "Crypto.sameBytes and Crypto.xor" :=
  Crypto.sameBytes "abc".utf8 "abc".utf8
    ∧ ¬Crypto.sameBytes "abc".utf8 "abd".utf8
    ∧ ¬Crypto.sameBytes "abc".utf8 "ab".utf8
    ∧ Crypto.sameBytes Bytes.empty Bytes.empty
    ∧ Crypto.xor (Bytes.fromNats [1, 2, 255]) (Bytes.fromNats [3, 3]) == Bytes.fromNats [2, 1]
