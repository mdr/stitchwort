-- The standards' own examples for `Crypto` (std/Crypto/Crypto.sw), printed
-- as hex: FIPS 180-4's SHA-256 examples, RFC 4231's HMAC-SHA-256 cases 1, 2,
-- 3 and 6, RFC 7914 §11's PBKDF2-HMAC-SHA-256 vector with one iteration, and
-- a comparison. Small enough for the runners where the definitions run as
-- written; `vectors.out` is what the standards say, not what a runner gave.
namespace CryptoVectors

import Std (Bytes, Crypto, IO, List, Nat, Text)

def hex (bytes: Bytes): Text :=
  let digit := (n: Nat) => "0123456789abcdef".slice n (n + 1)
  Text.concat (bytes.toNats.map (byte => digit (byte / 16) ++ digit (byte % 16)))

def repeated (byte count: Nat): Bytes := Bytes.fromNats (List.replicate count byte)

def main (): {IO} () :=
  IO.print (hex (Crypto.sha256 "abc".utf8))
  IO.print (hex (Crypto.sha256 Bytes.empty))
  IO.print (hex (Crypto.sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".utf8))
  IO.print (hex (Crypto.hmacSha256 (repeated 11 20) "Hi There".utf8))
  IO.print (hex (Crypto.hmacSha256 "Jefe".utf8 "what do ya want for nothing?".utf8))
  IO.print (hex (Crypto.hmacSha256 (repeated 170 20) (repeated 221 50)))
  IO.print (hex (Crypto.hmacSha256 (repeated 170 131) "Test Using Larger Than Block-Size Key - Hash Key First".utf8))
  IO.print (hex (Crypto.pbkdf2HmacSha256 "passwd".utf8 "salt".utf8 1))
  IO.print "${Crypto.sameBytes "abc".utf8 "abc".utf8} ${Crypto.sameBytes "abc".utf8 "abd".utf8}"
  IO.print (hex (Crypto.xor (repeated 170 4) (Bytes.fromNats [255, 0, 15])))
