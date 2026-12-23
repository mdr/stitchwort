-- What a service author sees: a secret that doesn't print, a key whose type
-- is its algorithm, and a token check whose result can't be made any other
-- way. The hash underneath is the pure one beside this file; in the design
-- it is a host operation with the same type (service-crypto.md §4).
namespace Crypto.Token

import Std (Char, List, Nat, Option, Result, Show, Text)
import Crypto.Claims (
  Claims,
  Clock,
  Instant,
  TokenError,
  Malformed,
  BadSignature,
  WrongAlgorithm,
  MissingClaim,
  Expired
)
import Crypto.Sha256 (hmac, utf8)

--| Whether two byte strings are equal, reading every byte of both whatever
--| it finds. The *shape* of a comparison that doesn't stop early, and no
--| more: nothing promises how long compiled Stitchwort takes over it. The
--| real one is a host operation.
def sameBytes (a b: List Nat): Bool := a.length == b.length ∧ List.foldLeft (List.zipWith a b Nat.xor) 0 Nat.or == 0

--| Text that is never shown: it prints as `***`, and outside this namespace
--| nothing reads the text back. It can be compared and turned into a key.
abstract type Secret = new Text

instance Secret.instShow: Show Secret := Show.fromText (_ => "***")

--| Stands in for the configuration loader, the one place a secret comes from.
def Secret.fromSetting (text: Text): Secret := Secret text

def Secret.sameAs (secret: Secret) (offered: Text): Bool := sameBytes (utf8 secret.value) (utf8 offered)

--| A key for HMAC-SHA-256 and for nothing else: there is no function from an
--| `HmacKey` to bytes, and none from a public key to an `HmacKey`.
abstract type HmacKey = { bytes: List Nat, forTests: Bool }

instance HmacKey.instShow: Show HmacKey :=
  Show.fromText (key => if key.forTests then "HmacKey (test) ***" else "HmacKey ***")

--| A key from a secret of at least 32 bytes (RFC 7518 §3.2: a key as long as
--| the hash's output).
def HmacKey.fromSecret (secret: Secret): Option HmacKey :=
  let bytes := utf8 secret.value
  if 32 ≤ bytes.length then Some { bytes, forTests = False } else None

--| A key written in the source, for tests. Marked, so a listener can refuse
--| to start with one.
def HmacKey.forTest (text: Text): HmacKey := { bytes = utf8 text, forTests = True }

def HmacKey.isForTests (key: HmacKey): Bool := key.forTests

def HmacKey.sign (key: HmacKey) (message: Text): List Nat := hmac key.bytes (utf8 message)

--| A value that came out of a check. Outside this namespace there is no way
--| to build one, so a function that takes a `Verified Claims` was handed the
--| result of `Token.check`.
abstract type Verified (a: Type) = { value: a }

def Verified.claims (verified: Verified a): a := verified.value

def sextet (c: Char): Option Nat :=
  let n := c.toNat
  if 65 ≤ n ∧ n ≤ 90 then Some (n - 65)
  else if 97 ≤ n ∧ n ≤ 122 then Some (n - 71)
  else if 48 ≤ n ∧ n ≤ 57 then Some (n + 4)
  else if n == 45 then Some 62
  else if n == 95 then Some 63
  else None

def sextets: List Char → Option (List Nat)
  | [] => Some []
  | [c, ..rest] =>
    match (sextet c, sextets rest) with
      | (Some n, Some more) => Some [n, ..more]
      | _ => None

--| Bytes from 6-bit groups. A last group with stray low bits is refused: two
--| spellings of one signature would otherwise both pass.
def unpack: List Nat → Option (List Nat)
  | [] => Some []
  | [_] => None
  | [a, b] => if b % 16 == 0 then Some [a * 4 + b / 16] else None
  | [a, b, c] => if c % 4 == 0 then Some [a * 4 + b / 16, b % 16 * 16 + c / 4] else None
  | [a, b, c, d, ..rest] =>
    match unpack rest with
      | Some more => Some [a * 4 + b / 16, b % 16 * 16 + c / 4, c % 4 * 64 + d, ..more]
      | None => None

--| Base64url without padding (RFC 7515 §2).
def base64url (text: Text): Option (List Nat) := match sextets text.toList with
  | Some groups => unpack groups
  | None => None

def ascii: List Nat → Option (List Char)
  | [] => Some []
  | [byte, ..rest] =>
    match (if byte < 128 then Char.fromNat byte else None, ascii rest) with
      | (Some c, Some more) => Some [c, ..more]
      | _ => None

--| A stand-in for the JSON library: the value of `"name":` in a flat object
--| with no spaces, quotes dropped. Not a parser; only run on text whose
--| signature has already been checked.
def field (json name: Text): Option Text := match (json.splitOn "\"${name}\":").toList with
  | [_, after, .._] => Some ((after.split ',').head.toList.filter (c => c != '"' ∧ c != '}') |> Text.fromList)
  | _ => None

def Token.claims (payload: Text) (now: Instant): Result (Verified Claims) TokenError :=
  match (field payload "sub", field payload "role", field payload "exp") with
    | (None, _, _) => Err (MissingClaim "sub")
    | (_, None, _) => Err (MissingClaim "role")
    | (Some subject, Some role, expiry) =>
      match expiry.flatMap (digits => digits.toNat) with
        | None => Err (MissingClaim "exp")
        | Some at =>
          if now.value < at then Ok { value = { subject, role, expires = Instant at } } else Err (Expired at now.value)

--| Check a JWT signed with HMAC-SHA-256. The key's type chose the algorithm
--| before the token arrived: the signature is computed with HMAC whatever
--| the header says, and a header naming anything but HS256 is refused after
--| that. Nothing in the token is read as a claim until its signature has
--| passed, and a token with no `exp` is refused.
def Token.check (key: HmacKey) (token: Text): {Clock} Result (Verified Claims) TokenError :=
  match (token.split '.').toList with
    | [header, payload, signature] =>
      match (base64url header, base64url payload, base64url signature) with
        | (Some headerBytes, Some payloadBytes, Some offered) =>
          if sameBytes (key.sign "${header}.${payload}") offered then
            match (ascii headerBytes, ascii payloadBytes) with
              | (Some headerChars, Some payloadChars) =>
                match field (Text.fromList headerChars) "alg" with
                  | Some "HS256" => Token.claims (Text.fromList payloadChars) (Clock.now ())
                  | Some other => Err (WrongAlgorithm other)
                  | None => Err Malformed
              | _ => Err Malformed
          else Err BadSignature
        | _ => Err Malformed
    | _ => Err Malformed

def key: HmacKey := HmacKey.forTest "a-test-key-of-32-bytes-or-more!!"

def good: Text :=
  "eyJhbGciOiJIUzI1NiIsInR5cCI6IkpXVCJ9.eyJzdWIiOiJhZGEiLCJyb2xlIjoic3RhZmYiLCJleHAiOjIwMDB9.MFCkNcoARTuRw3PpZKmp4RRjF3Igw5DlN5qzL5bwi_o"

def outcome (key: HmacKey) (now: Nat) (token: Text): Text :=
  match Clock.fixed (Instant now) (() => Token.check key token) with
    | Ok verified => "ok ${verified.claims.subject} ${verified.claims.role}"
    | Err error => "${error}"

test "a good token before its expiry" := outcome key 1999 good == "ok ada staff"

test "the same token at its expiry" := outcome key 2000 good == "expired at 2000, now 2000"

-- jwt.io's well-known example token: a signature made by other software.
test "a token signed elsewhere passes its signature and is refused for no role" :=
  outcome
    (HmacKey.forTest "your-256-bit-secret")
    0
    "eyJhbGciOiJIUzI1NiIsInR5cCI6IkpXVCJ9.eyJzdWIiOiIxMjM0NTY3ODkwIiwibmFtZSI6IkpvaG4gRG9lIiwiaWF0IjoxNTE2MjM5MDIyfQ.SflKxwRJSMeKKF2QT4fwpMeJf36POk6yJV_adQssw5c"
    == "no 'role' claim"

test "the wrong key" := outcome (HmacKey.forTest "another-key-of-32-bytes-or-more!") 1999 good == "bad signature"

-- The payload's role changed from staff to admin, the signature kept.
test "a changed payload" :=
  outcome key 1999
      "eyJhbGciOiJIUzI1NiIsInR5cCI6IkpXVCJ9.eyJzdWIiOiJhZGEiLCJyb2xlIjoiYWRtaW4iLCJleHAiOjIwMDB9.MFCkNcoARTuRw3PpZKmp4RRjF3Igw5DlN5qzL5bwi_o"
    == "bad signature"

-- The header says `none` and the signature is left off.
test "alg none with no signature" :=
  outcome key 1999 "eyJhbGciOiJub25lIiwidHlwIjoiSldUIn0.eyJzdWIiOiJhZGEiLCJyb2xlIjoic3RhZmYiLCJleHAiOjIwMDB9."
    == "bad signature"

-- Headers naming another algorithm over a correct HMAC: refused by name.
test "alg none, correctly signed" :=
  outcome key 1999
      "eyJhbGciOiJub25lIiwidHlwIjoiSldUIn0.eyJzdWIiOiJhZGEiLCJyb2xlIjoic3RhZmYiLCJleHAiOjIwMDB9.yN6ma7tw5yBxKHPJqkZFc50NW1GAN1bWhdqwI8QRT8E"
    == "wrong algorithm 'none'"

test "alg RS256, correctly signed with HMAC" :=
  outcome key 1999
      "eyJhbGciOiJSUzI1NiIsInR5cCI6IkpXVCJ9.eyJzdWIiOiJhZGEiLCJyb2xlIjoic3RhZmYiLCJleHAiOjIwMDB9.D4nKPLIgl_INnq2RxdemrMOFFsBXsLiW6igRgteKHeg"
    == "wrong algorithm 'RS256'"

test "a secret and a key don't print" :=
  ("${Secret.fromSetting "hunter2"}", "${[key]}", (Secret.fromSetting "hunter2").sameAs "hunter2")
    == ("***", "[HmacKey (test) ***]", True)

test "a short secret is no key" := (HmacKey.fromSecret (Secret.fromSetting "hunter2")).isNone
