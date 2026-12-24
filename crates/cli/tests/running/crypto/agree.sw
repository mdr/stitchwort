-- Each `Crypto` native against its definition (std/Crypto/Crypto.sw): the
-- function a program calls, which a runner with natives answers from
-- library code, beside the definition run as written
-- (`Crypto.Sha256.asDefined`, and HMAC and PBKDF2 over it). On every length
-- from 0 to 130 bytes, which crosses SHA-256's padding and block
-- boundaries (55, 56, 63, 64, 119, 120, 127, 128) and HMAC's key boundary
-- (64), and on random inputs from a seed read from the input and printed.
-- It prints the first input that disagrees, in hex, so a failure can be
-- run again.
namespace CryptoAgree

import Std (Bytes, Crypto, IO, List, Nat, Option, Random, Text)

def hex (bytes: Bytes): Text :=
  let digit := (n: Nat) => "0123456789abcdef".slice n (n + 1)
  Text.concat (bytes.toNats.map (byte => digit (byte / 16) ++ digit (byte % 16)))

def hmacAsDefined (key message: Bytes): Bytes := Crypto.Hmac.over Crypto.Sha256.asDefined key message

def pbkdf2AsDefined (password salt: Bytes) (rounds: Nat): Bytes :=
  Crypto.Pbkdf2.firstBlock hmacAsDefined password salt rounds

--| `count` bytes from `seed`, and the seed after them.
def bytesFrom: (count: Nat) → (seed: Nat) → (sofar: List Nat) → (Bytes, Nat)
  | 0, seed, sofar => (Bytes.fromNats sofar, seed)
  | Succ count, seed, sofar =>
    let (drawn, next) := Random.next seed
    bytesFrom count next [drawn % 256, ..sofar]

--| What one input came to: nothing if the native and the definition agree.
def differs (what: Text) (inputs: List Bytes) (rounds: Nat) (native defined: Bytes): Option Text :=
  if native == defined ∧ Crypto.sameBytes native defined then None
  else
    Some
      "${what} differs on ${inputs.map hex}, ${rounds} rounds: the native gave ${hex native}, the definition ${hex defined}"

def sha256On (message: Bytes): Option Text :=
  differs "sha256" [message] 0 (Crypto.sha256 message) (Crypto.Sha256.asDefined message)

def hmacOn (key message: Bytes): Option Text :=
  differs "hmacSha256" [key, message] 0 (Crypto.hmacSha256 key message) (hmacAsDefined key message)

def pbkdf2On (password salt: Bytes) (rounds: Nat): Option Text :=
  differs "pbkdf2HmacSha256"
    [password, salt]
    rounds
    (Crypto.pbkdf2HmacSha256 password salt rounds)
    (pbkdf2AsDefined password salt rounds)

def xorOn (a b: Bytes): Option Text :=
  differs "xor" [a, b] 0 (Crypto.xor a b) (Bytes.fromNats (List.zipWith a.toNats b.toNats Nat.xor))

--| Bytes that count up from `start`, wrapping: a different byte at each place.
def counting (start count: Nat): Bytes := Bytes.fromNats (List.range start (start + count))

--| Every length from 0 to 130.
def lengths (): List (Option Text) := (List.range 0 131).flatMap (length =>
  [sha256On (counting 7 length), hmacOn (counting 1 20) (counting 3 length), hmacOn (counting 5 length) (counting 9 9)])

--| `count` random inputs: lengths up to 200, and for PBKDF2 one to four rounds.
def random: (count: Nat) → (seed: Nat) → List (Option Text)
  | 0, _ => []
  | Succ count, seed =>
    let (sizes, seed1) := Random.next seed
    let (a, seed2) := bytesFrom (sizes % 201) seed1 []
    let (b, seed3) := bytesFrom (sizes / 256 % 201) seed2 []
    let rounds := sizes / 65536 % 4 + 1
    [sha256On a, hmacOn a b, hmacOn b a, pbkdf2On a b rounds, xorOn a b, ..random count seed3]

def report (name: Text) (results: List (Option Text)): {IO} () := match results.filterMap (result => result) with
  | [] => IO.print "${name}: ${results.length} agree"
  | [first, .._] => IO.print "${name}: ${first}"

def main (): {IO} () :=
  let seed := ((IO.readLine ()).flatMap (line => line.trim.toNat)).getOr 0
  IO.print "seed ${seed}"
  report "every length from 0 to 130" (lengths ())
  report "random inputs" (random 12 seed)
  report "no rounds and one" [
    pbkdf2On "passwd".utf8 "salt".utf8 0,
    pbkdf2On "passwd".utf8 "salt".utf8 1,
    pbkdf2On Bytes.empty Bytes.empty 2
  ]
