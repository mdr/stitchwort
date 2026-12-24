import Postgres.Scram.Refusal (
  NotOffered,
  AskedInClear,
  NotAsked,
  NoEntropy,
  PasswordNotAscii,
  Garbled,
  NonceNotOurs,
  TooManyRounds,
  ServerSaid,
  ServerUnproven
)

--| Signing in to PostgreSQL with a password that is never sent:
--| SCRAM-SHA-256 (RFC 5802, with SHA-256 by RFC 7677), as PostgreSQL uses
--| it (its manual, "SASL Authentication"). The client's side, as pure
--| functions: each step takes what the step before gave, so there is no
--| way to "signed in" that skips checking the server.
--|
--| 1. [`Postgres.Scram.start`] makes the first message from a fresh
--|    [`Postgres.Scram.Nonce`].
--| 2. [`Postgres.Scram.readServerFirst`] reads the server's salt and
--|    iteration count, and refuses a nonce that doesn't begin with ours
--|    or a count over the limit.
--| 3. [`Postgres.Scram.prove`] makes the proof that we know the password,
--|    and works out what a server that knows it too must answer.
--| 4. [`Postgres.Scram.checkServerFinal`] compares the server's answer
--|    with that, in constant time. A server that fails is an impostor, or
--|    has another password: the sign-in is refused.
--|
--| [`Postgres.connect`] does all this when the settings' `signIn` is
--| `Password`; a program doesn't call these itself.
--|
--| **What it protects, and what it doesn't.** Somebody listening learns
--| neither the password nor enough to sign in later, and a server that
--| doesn't hold the password's verifier can't pass for the real one. But
--| there is no channel binding here (the `SCRAM-SHA-256-PLUS` mechanism,
--| which ties the sign-in to a TLS connection), and no TLS: after the
--| sign-in, statements and rows cross in the clear, and somebody *on* the
--| path, relaying the sign-in between the two ends, can read and change
--| them. A listener can also try passwords against what they heard, at the
--| cost of the server's iteration count a guess. So a password signs the
--| two ends in to each other; it doesn't make the link private.
--|
--| **Passwords are ASCII.** The RFC has a password normalised (SASLprep)
--| before use; PostgreSQL and its own client do that, and use the bytes as
--| they are when they can't. Normalising changes no ASCII password, and
--| the Unicode tables for the rest aren't here, so a password with a
--| character outside ASCII is refused (`PasswordNotAscii`) rather than
--| risk a key that differs from the one the server made.
-- RFC 5802 (https://www.rfc-editor.org/rfc/rfc5802) §3, §5.1 and §7;
-- RFC 7677 (https://www.rfc-editor.org/rfc/rfc7677);
-- https://www.postgresql.org/docs/current/sasl-authentication.html;
-- libpq's src/interfaces/libpq/fe-auth-scram.c for what its client sends.
-- docs/proposals/service-crypto.md §6.

--| Why this client gave up on a sign-in. None of them holds a password or
--| anything made from one.
type Postgres.Scram.Refusal =
  | NotOffered (mechanisms: List Text) -- the server offers SASL, but not SCRAM-SHA-256
  | AskedInClear -- the server asks for the password itself, and the settings don't allow sending it
  | NotAsked -- the server let us in without proving it knows the password
  | NoEntropy -- the system gave no random bytes for a nonce
  | PasswordNotAscii -- the password has a character outside ASCII, which isn't supported yet
  | Garbled (what: Text) -- a message that isn't the RFC's shape
  | NonceNotOurs -- the server's nonce doesn't begin with the one we sent
  | TooManyRounds (atMost: Nat) -- the server names more iterations than the settings allow
  | ServerSaid (error: Text) -- the server ended the exchange with an error of SCRAM's own
  | ServerUnproven -- the server's signature is wrong: it doesn't know the password we do

--| The reason in a few words, safe to log.
def Postgres.Scram.Refusal.describe: Postgres.Scram.Refusal → Text
  | NotOffered mechanisms => "the server offers ${Text.joinWith mechanisms ", "}, not SCRAM-SHA-256"
  | AskedInClear => "the server asks for the password itself, which the settings don't allow sending"
  | NotAsked => "the server let us in without proving it knows the password"
  | NoEntropy => "the system gave no random bytes"
  | PasswordNotAscii => "the password has a character outside ASCII, which isn't supported yet"
  | Garbled what => "${what} isn't as SCRAM has it"
  | NonceNotOurs => "the server's nonce doesn't begin with ours"
  | TooManyRounds atMost => "the server names more than ${atMost} iterations"
  | ServerSaid error => "the server said ${error}"
  | ServerUnproven => "the server didn't prove it knows the password"

--| The client's part of the nonce: text of printable ASCII with no comma,
--| fresh and unguessable for each sign-in, since it is what stops an old
--| exchange being played back.
type Postgres.Scram.Nonce = { text: Text }

--| A nonce from random bytes, as their base64: 18 bytes make the 24
--| letters PostgreSQL's own client sends.
def Postgres.Scram.Nonce.ofBytes (bytes: Bytes): Postgres.Scram.Nonce := { text = Base64.encode bytes }

--| A nonce of this text, for a test: `None` unless it is one or more
--| printable ASCII characters (`!` to `~`) with no comma (RFC 5802 §7).
def Postgres.Scram.Nonce.ofText (text: Text): Option Postgres.Scram.Nonce :=
  let fits := text.utf8.toNats.all (code => 33 ≤ code ∧ code ≤ 126 ∧ code ≠ 44)
  if fits ∧ ¬text.isEmpty then Some { text } else None

--| A fresh nonce from the system's randomness, 18 bytes of it, or `None`
--| if it gave none.
def Postgres.Scram.Nonce.fresh (): {Entropy} Option Postgres.Scram.Nonce :=
  (Entropy.bytes 18).map Postgres.Scram.Nonce.ofBytes

--| A sign-in whose first message has been made.
type Postgres.Scram.Started = { nonce: Text, bare: Text } -- the first message without its header, which the proof covers

--| A user name as the first message carries it: `=` as `=3D` and `,` as
--| `=2C` (RFC 5802 §5.1).
def Postgres.Scram.name (user: Text): Text := (user.replace "=" "=3D").replace "," "=2C"

--| The client's first message, naming `user`: `n,,n=<user>,r=<nonce>`. The
--| `n,,` says no channel binding and no other identity.
def Postgres.Scram.startAs (user: Text) (nonce: Postgres.Scram.Nonce): (Bytes, Postgres.Scram.Started) :=
  let bare := "n=${Postgres.Scram.name user},r=${nonce.text}"
  ("n,,${bare}".utf8, { nonce = nonce.text, bare })

--| The client's first message as PostgreSQL's client sends it, with no
--| user name: the server uses the start-up message's and ignores this one.
def Postgres.Scram.start (nonce: Postgres.Scram.Nonce): (Bytes, Postgres.Scram.Started) :=
  Postgres.Scram.startAs "" nonce

--| What the server's first message asks.
type Postgres.Scram.Challenge = {
  started: Postgres.Scram.Started,
  serverFirst: Text, -- the message as it came, which the proof covers
  nonce: Text, -- ours, then the server's part
  salt: Bytes,
  rounds: Nat
}

--| The value of `part` if it is the attribute `letter`: `r=abc` gives `abc`.
def Postgres.Scram.attribute (letter part: Text): Option Text := part.stripPrefix "${letter}="

--| An iteration count from its digits: from 1 to `atMost`.
def Postgres.Scram.rounds (atMost: Nat) (digits: Text): Result Nat Postgres.Scram.Refusal :=
  if digits.isEmpty ∨ ¬digits.all (.isAsciiDigit) then Err (Garbled "the server's iteration count")
  else if 18 < digits.length then Err (TooManyRounds atMost)
  else
    match digits.toNat with
      | None => Err (Garbled "the server's iteration count")
      | Some rounds =>
        if rounds == 0 then Err (Garbled "the server's iteration count")
        else if atMost < rounds then Err (TooManyRounds atMost)
        else Ok rounds

--| Reads the server's first message, `r=<nonce>,s=<salt>,i=<count>` (RFC
--| 5802 §7), in that order, with any extensions after them passed over.
--| Refused: a message of another shape (one that starts with the reserved
--| `m=` among them, as §5.1 demands), a nonce that doesn't begin with the
--| one we sent, and a count of 0 or over `atMost`: the count is the work
--| the server asks of us, and a hostile one could ask for hours.
def Postgres.Scram.readServerFirst (started: Postgres.Scram.Started) (atMost: Nat) (message: Bytes):
    Result Postgres.Scram.Challenge Postgres.Scram.Refusal :=
  let garbled: Result Postgres.Scram.Challenge Postgres.Scram.Refusal := Err (Garbled "the server's first message")
  match message.toText with
    | None => garbled
    | Some serverFirst =>
      match (serverFirst.splitOn ",").toList with
        | [r, s, i, .._] =>
          match (
            Postgres.Scram.attribute "r" r,
            (Postgres.Scram.attribute "s" s).flatMap Base64.decode,
            Postgres.Scram.attribute "i" i
          ) with
            | (Some nonce, Some salt, Some digits) =>
              if ¬nonce.startsWith started.nonce then Err NonceNotOurs
              else (Postgres.Scram.rounds atMost digits).map (rounds => { started, serverFirst, nonce, salt, rounds })
            | _ => garbled
        | _ => garbled

--| A sign-in whose proof has been made: what the server must answer.
type Postgres.Scram.Proved = { expected: Bytes } -- the server's signature, which only a holder of the password's verifier can make

--| Whether every character of the password is ASCII.
--
-- `Std.Secret` is written in full in this file: a bare `Secret` here is
-- refused as ambiguous with the type's own constructor when the file is
-- loaded for some projects (the library's doc examples are one).
def Postgres.Scram.isAscii (password: Std.Secret): Bool := password.reveal.utf8.length == password.reveal.length

--| The client's last message, `c=biws,r=<nonce>,p=<proof>`, and what the
--| server must answer to it (RFC 5802 §3):
--|
--|   SaltedPassword  := Hi(password, salt, i)
--|   ClientKey       := HMAC(SaltedPassword, "Client Key")
--|   StoredKey       := H(ClientKey)
--|   AuthMessage     := client-first-message-bare + "," + server-first-message + ","
--|                      + client-final-message-without-proof
--|   ClientSignature := HMAC(StoredKey, AuthMessage)
--|   ClientProof     := ClientKey XOR ClientSignature
--|   ServerKey       := HMAC(SaltedPassword, "Server Key")
--|   ServerSignature := HMAC(ServerKey, AuthMessage)
--|
--| `Hi` is [`Crypto.pbkdf2HmacSha256`], the slow step. `biws` is the
--| base64 of `n,,`. The password and the keys made from it go only to
--| `Crypto`'s functions, whole, and none is kept in what this returns.
--| Refuses a password that isn't ASCII.
def Postgres.Scram.prove (challenge: Postgres.Scram.Challenge) (password: Std.Secret):
    Result (Bytes, Postgres.Scram.Proved) Postgres.Scram.Refusal :=
  if ¬Postgres.Scram.isAscii password then Err PasswordNotAscii
  else
    let salted := Crypto.pbkdf2HmacSha256 password.reveal.utf8 challenge.salt challenge.rounds
    let withoutProof := "c=biws,r=${challenge.nonce}"
    let authMessage := "${challenge.started.bare},${challenge.serverFirst},${withoutProof}".utf8
    let clientKey := Crypto.hmacSha256 salted "Client Key".utf8
    let signature := Crypto.hmacSha256 (Crypto.sha256 clientKey) authMessage
    let proof := Crypto.xor clientKey signature
    let expected := Crypto.hmacSha256 (Crypto.hmacSha256 salted "Server Key".utf8) authMessage
    Ok ("${withoutProof},p=${Base64.encode proof}".utf8, { expected })

--| Reads the server's last message, `v=<signature>` (or `e=<error>`), and
--| checks the signature against the one worked out, in constant time
--| ([`Crypto.sameBytes`]). RFC 5802 §5: if they differ the client must
--| take the sign-in as failed.
def Postgres.Scram.checkServerFinal (proved: Postgres.Scram.Proved) (message: Bytes):
    Result () Postgres.Scram.Refusal :=
  let garbled: Result () Postgres.Scram.Refusal := Err (Garbled "the server's last message")
  match message.toText.map (text => (text.splitOn ",").toList) with
    | Some [first, .._] =>
      match Postgres.Scram.attribute "e" first with
        | Some error => Err (ServerSaid (error.take 100))
        | None =>
          match (Postgres.Scram.attribute "v" first).flatMap Base64.decode with
            | Some signature => if Crypto.sameBytes signature proved.expected then Ok () else Err ServerUnproven
            | None => garbled
    | _ => garbled
