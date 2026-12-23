-- The arithmetic of SCRAM-SHA-256 (RFC 5802, RFC 7677), which a Postgres
-- client needs to sign in: every function here is pure, and the RFC's own
-- example exchange is the test.
namespace Crypto.Scram

import Std (List, Nat, Text)
import Crypto.Sha256 (hex, hmac, sha256, utf8)

def xorBytes (a b: List Nat): List Nat := List.zipWith a b Nat.xor

def hiFrom: (rounds: Nat) → (password: List Nat) → (previous: List Nat) → (sum: List Nat) → List Nat
  | Zero, _, _, sum => sum
  | Succ rounds, password, previous, sum =>
    let next := hmac password previous
    hiFrom rounds password next (xorBytes sum next)

--| RFC 5802's `Hi`: PBKDF2 with HMAC-SHA-256 and one output block. The
--| slow step by design: `iterations` HMACs.
def saltedPassword (password salt: List Nat) (iterations: Nat): List Nat :=
  let first := hmac password (salt ++ [0, 0, 0, 1])
  hiFrom (iterations - 1) password first first

def clientKey (salted: List Nat): List Nat := hmac salted (utf8 "Client Key")

--| What the client sends: ClientKey ⊕ HMAC(H(ClientKey), AuthMessage).
def clientProof (salted: List Nat) (authMessage: Text): List Nat :=
  let key := clientKey salted
  xorBytes key (hmac (sha256 key) (utf8 authMessage))

--| What the server must answer with, so the client knows the server held
--| the password's verifier too.
def serverSignature (salted: List Nat) (authMessage: Text): List Nat :=
  hmac (hmac salted (utf8 "Server Key")) (utf8 authMessage)

-- RFC 7677 §3: user `user`, password `pencil`, 4096 iterations.
def exampleSalt: List Nat := [91, 109, 153, 104, 157, 18, 53, 142, 236, 160, 75, 20, 18, 54, 250, 129]

def exampleAuthMessage: Text :=
  "n=user,r=rOprNGfwEbeRWgbNEkqO,r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF\$k0,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=4096,c=biws,r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF\$k0"

-- The RFC gives these in base64: p=dHzbZapWIk4jUhN+Ute9ytag9zjfMHgsqmmiz7AndVQ=
-- and v=6rriTRBi23WpRR/wtup+mMhUZUn/dB5nLTJRsjl95G4=.
test "the RFC 7677 exchange" :=
  let salted := saltedPassword (utf8 "pencil") exampleSalt 4096
  (hex (clientProof salted exampleAuthMessage), hex (serverSignature salted exampleAuthMessage))
    == (
      "747cdb65aa56224e2352137e52d7bdcad6a0f738df30782caa69a2cfb0277554",
      "eabae24d1062db75a9451ff0b6ea7e98c8546549ff741e672d3251b2397de46e"
    )
