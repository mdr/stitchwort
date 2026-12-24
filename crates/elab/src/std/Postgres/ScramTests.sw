import Postgres.SignInWith (Password, PasswordSentInTheClear)
import Postgres.Frontend (SaslInitial)
import Postgres.Scram.Refusal (
  Garbled,
  NonceNotOurs,
  NotOffered,
  ServerSaid,
  TooFewRounds,
  TooManyRounds,
  PasswordNotAscii
)

-- Tests of SCRAM-SHA-256 (Postgres/Scram.sw) that need no hashing, since
-- the library's tests run the definitions as written: what is refused
-- before a proof is made. RFC 7677's example exchange, and whole sign-ins
-- against scripted servers, honest and lying, are
-- crates/cli/tests/running/crypto/scram.sw, where library code does the
-- hashing; docs/reviews/postgres-conformance/scram.sw signs in to a real
-- PostgreSQL.

--| RFC 7677 §3's server-first message.
def Postgres.Tests.Scram.rfcServerFirst: Text :=
  "r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF\$k0,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=4096"

--| The client of RFC 7677 §3 (user `user`, password `pencil`), up to its
--| proof: its two messages and what it expects of the server.
def Postgres.Tests.Scram.rfc (password: Text) (mostRounds: Nat):
    Result (Bytes, Bytes, Postgres.Scram.Proved) Postgres.Scram.Refusal :=
  match Postgres.Scram.Nonce.ofText "rOprNGfwEbeRWgbNEkqO" with
    | None => Err (Garbled "the test's nonce")
    | Some nonce =>
      let (first, started) := Postgres.Scram.startAs "user" nonce
      (Postgres.Scram.readServerFirst started
        (atLeast := 4096)
        (atMost := mostRounds)
        Postgres.Tests.Scram.rfcServerFirst.utf8).flatMap
        (challenge => Postgres.Scram.prove challenge (Secret.of password))
        |> .map ((final, proved) => (first, final, proved))

test "Postgres.Scram: an iteration count over the limit or under the least, a nonce that isn't ours, and a message out of shape are refused" :=
  let started := (Postgres.Scram.Nonce.ofText "abc").map (nonce => (Postgres.Scram.start nonce).snd)
  let read := (message: Text) =>
    started.map (started =>
      (Postgres.Scram.readServerFirst started (atLeast := 4096) (atMost := 5000) message.utf8).map (.rounds))
  (Postgres.Tests.Scram.rfc "pencil" 4095 |> matches | Err (TooManyRounds 4095))
    ∧ read "r=abcXYZ,s=c2FsdA==,i=5000" == Some (Ok 5000)
    ∧ read "r=abcXYZ,s=c2FsdA==,i=5000,x=later" == Some (Ok 5000)
    ∧ read "r=abcXYZ,s=c2FsdA==,i=5001" == Some (Err (TooManyRounds 5000))
    ∧ read "r=abcXYZ,s=c2FsdA==,i=99999999999999999999999999" == Some (Err (TooManyRounds 5000))
    ∧ read "r=abcXYZ,s=c2FsdA==,i=4096" == Some (Ok 4096)
    ∧ read "r=abcXYZ,s=c2FsdA==,i=4095" == Some (Err (TooFewRounds 4096))
    ∧ read "r=abcXYZ,s=c2FsdA==,i=1" == Some (Err (TooFewRounds 4096))
    ∧ read "r=abcXYZ,s=c2FsdA==,i=0" == Some (Err (Garbled "the server's iteration count"))
    ∧ read "r=abcXYZ,s=c2FsdA==,i=4096x" == Some (Err (Garbled "the server's iteration count"))
    ∧ read "r=abXYZc,s=c2FsdA==,i=4096" == Some (Err NonceNotOurs)
    ∧ read "m=ext,r=abcXYZ,s=c2FsdA==,i=4096" == Some (Err (Garbled "the server's first message"))
    ∧ read "s=c2FsdA==,r=abcXYZ,i=4096" == Some (Err (Garbled "the server's first message"))
    ∧ read "r=abcXYZ,s=c2FsdA,i=4096" == Some (Err (Garbled "the server's first message"))
    ∧ read "r=abcXYZ,s=c2FsdA==" == Some (Err (Garbled "the server's first message"))

test "Postgres.Scram: what a refusal says of the server's own text is cut short and escaped, and names the setting" :=
  (NotOffered []).describe == "the server offers no mechanism, not SCRAM-SHA-256"
    ∧ (NotOffered ["PLAIN", "a\nb\u{1b}[2J", "é"]).describe
      == "the server offers PLAIN, a\\u{a}b\\u{1b}[2J, \\u{e9}, not SCRAM-SHA-256"
    ∧ (NotOffered ((List.range 0 11).map (n => "M${n}"))).describe
      == "the server offers M0, M1, M2, M3, M4, M5, M6, M7 and 3 more, not SCRAM-SHA-256"
    ∧ (NotOffered [Text.repeat "x" 50]).describe == "the server offers ${Text.repeat "x" 40}…, not SCRAM-SHA-256"
    ∧ (ServerSaid "other-error\r\n${Text.repeat "y" 200}").describe
      == "the server said other-error\\u{d}\\u{a}${Text.repeat "y" 87}…"
    ∧ (TooFewRounds 4096).describe == "the server names fewer than 4096 iterations, the settings' scramRoundsAtLeast"
    ∧ (TooManyRounds 1000000).describe
      == "the server names more than 1000000 iterations, the settings' scramRoundsAtMost"

test "Postgres.Scram: the signature a server must give doesn't show" :=
  let proved: Postgres.Scram.Proved := { expected = Bytes.fromNats [1, 2, 3] }
  "${proved}" == "***" ∧ "${Some proved}" == "Some ***"

test "Postgres.Scram: a nonce is printable with no comma, and a user name is escaped" :=
  (Postgres.Scram.Nonce.ofText "a,b").isNone
    ∧ (Postgres.Scram.Nonce.ofText "a b").isNone
    ∧ (Postgres.Scram.Nonce.ofText "").isNone
    ∧ (Postgres.Scram.Nonce.ofText "é").isNone
    ∧ (Postgres.Scram.Nonce.ofBytes (Bytes.fromNats (List.range 0 18))).text == "AAECAwQFBgcICQoLDA0ODxAR"
    ∧ Postgres.Scram.name "a=b,c" == "a=3Db=2Cc"

test "Postgres.Scram: a password outside ASCII is refused, not guessed at" :=
  Postgres.Tests.Scram.rfc "pençil" 4096 |> matches | Err PasswordNotAscii

-- Scripted servers. `Entropy.predictable 0` gives the client the nonce
-- `AAECAwQFBgcICQoLDA0ODxAR`, so every byte it sends is known.

--| An Authentication message of this kind with this data.
def Postgres.Tests.Scram.auth (kind: Nat) (data: Bytes): Bytes :=
  Postgres.Wire.framed 82 ((Postgres.Wire.int32 kind).append data)

--| The server asking for SASL with these mechanisms.
def Postgres.Tests.Scram.asks (mechanisms: List Text): Bytes :=
  Postgres.Tests.Scram.auth 10 (Text.concat (mechanisms.map (name => name ++ "\u{0}")) ++ "\u{0}").utf8

--| The settings, signing in with `password` by SCRAM only.
def Postgres.Tests.Scram.desk (password: Text): Postgres.Settings :=
  { Postgres.Tests.desk | signIn = Password (Secret.of password) }

--| What connecting with `settings` to a server that keeps to `script`
--| comes to, where the client left the script, and whether the client
--| ever sent `secret`.
def Postgres.Tests.Scram.connect (settings: Postgres.Settings) (secret: Text) (script: List Net.Exchange):
    (Text, List Net.Unexpected, Bool) :=
  let ((said, sent), unexpected) := Clock.fixed (Instant.ofSeconds 0) (() =>
    Net.expecting [script] (() =>
      match Entropy.predictable 0 (() => Postgres.connect settings) with
        | Err failure => (failure.describe, "${failure}")
        | Ok connection =>
          let after := connection.drop
          (if after.isOpen then "still open" else "signed in", "${connection.settings}")))
  let heard := script.map (.hears) ++ unexpected.map (.heard)
  (said, unexpected, sent.contains secret ∨ heard.any (bytes => bytes.toTextLossy.contains secret))

test "Postgres.connect: with a password, a server that asks nothing, asks for the password itself, offers no SCRAM-SHA-256 or names absurd work is refused, and hears no password" :=
  let attempt := (says: Bytes) =>
    Postgres.Tests.Scram.connect (Postgres.Tests.Scram.desk "hunter2") "hunter2" [
      { hears = Postgres.Tests.desk.startup.toBytes.getOr Bytes.empty, does = [Net.Step.Says says] }
    ]
  let absurd := [
    {
      hears = Postgres.Tests.desk.startup.toBytes.getOr Bytes.empty,
      does = [Net.Step.Says (Postgres.Tests.Scram.asks ["SCRAM-SHA-256"])]
    },
    {
      hears = (SaslInitial "SCRAM-SHA-256" "n,,n=,r=AAECAwQFBgcICQoLDA0ODxAR".utf8).toBytes.getOr Bytes.empty,
      does = [Net.Step.Says (Postgres.Tests.Scram.auth 11 "r=AAECAwQFBgcICQoLDA0ODxARxyz,s=c2FsdA==,i=1000001".utf8)]
    }
  ]
  (attempt Postgres.Tests.Real.startAnswered).fst
    == "sign-in abandoned: the server let us in without proving it knows the password"
    ∧ attempt (Postgres.Tests.Scram.auth 3 Bytes.empty)
      == (
        "sign-in abandoned: the server asks for the password itself, which the settings don't allow sending",
        [],
        False
      )
    ∧ (attempt (Postgres.Tests.Scram.asks ["SCRAM-SHA-256-PLUS", "OAUTHBEARER"])).fst
      == "sign-in abandoned: the server offers SCRAM-SHA-256-PLUS, OAUTHBEARER, not SCRAM-SHA-256"
    ∧ (Postgres.Tests.Scram.connect (Postgres.Tests.Scram.desk "hunter2") "hunter2" absurd).fst
      == "sign-in abandoned: the server names more than 1000000 iterations, the settings' scramRoundsAtMost"

test "Postgres.connect: with a password, no random bytes or a password outside ASCII ends before anything is sent" :=
  let attempt := (password: Text) (bytes: Bool) =>
    (Clock.fixed (Instant.ofSeconds 0) (() =>
      Net.expecting [] (() =>
        let connect := () => Postgres.connect (Postgres.Tests.Scram.desk password)
        match (if bytes then Entropy.predictable 0 connect else Entropy.none connect) with
          | Err failure => failure.describe
          | Ok _ => "connected")))
  attempt "hunter2" False == ("sign-in abandoned: the system gave no random bytes", [])
    ∧ attempt "pençil" True
      == ("sign-in abandoned: the password has a character outside ASCII, which isn't supported yet", [])
