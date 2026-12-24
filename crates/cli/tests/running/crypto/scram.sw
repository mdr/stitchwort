-- Whole SCRAM-SHA-256 sign-ins (std/Postgres/Scram.sw), where library
-- code does the hashing: RFC 7677's example exchange, message for message,
-- and `Postgres.connect` against scripted servers, honest and lying. Run by
-- `stitchwort test`, as native code and on the machine
-- (crates/cli/tests/running/crypto.rs). `Entropy.predictable 0` gives the
-- client the nonce `AAECAwQFBgcICQoLDA0ODxAR`, so every byte it sends is
-- known.
namespace CryptoScram

import Std (Base64, Bytes, Clock, Crypto, Entropy, Instant, List, Nat, Net, Option, Postgres, Result, Secret, Text)
import Std.Postgres.SignInWith (Password, PasswordSentInTheClear)
import Std.Postgres.Frontend (SaslInitial, SaslResponse)
import Std.Postgres.Scram.Refusal (Garbled, ServerSaid, ServerUnproven)

test "Postgres.Scram: RFC 7677's example exchange, message for message" :=
  match Postgres.Tests.Scram.rfc "pencil" 4096 with
    | Err _ => False
    | Ok (first, final, proved) =>
      first == "n,,n=user,r=rOprNGfwEbeRWgbNEkqO".utf8
        ∧ final
          == "c=biws,r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF\$k0,p=dHzbZapWIk4jUhN+Ute9ytag9zjfMHgsqmmiz7AndVQ=".utf8
        ∧ Postgres.Scram.checkServerFinal proved "v=6rriTRBi23WpRR/wtup+mMhUZUn/dB5nLTJRsjl95G4=".utf8 == Ok ()
        ∧ Postgres.Scram.checkServerFinal proved "v=6rriTRBi23WpRR/wtup+mMhUZUn/dB5nLTJRsjl95G4=,x=later".utf8 == Ok ()
        ∧ Postgres.Scram.checkServerFinal proved "v=7rriTRBi23WpRR/wtup+mMhUZUn/dB5nLTJRsjl95G4=".utf8
          == Err ServerUnproven
        ∧ Postgres.Scram.checkServerFinal proved "v=6rriTRBi23WpRR/wtup+mMhUZUn/dB5nLTJRsjl95G4".utf8
          == Err (Garbled "the server's last message")
        ∧ Postgres.Scram.checkServerFinal proved "e=invalid-proof".utf8 == Err (ServerSaid "invalid-proof")
        ∧ ¬("${proved}${final.toTextLossy}".contains "pencil")

--| The script of a server that holds `held` as the password of a client
--| that signs in with `offered`: the four exchanges of SCRAM, with a salt
--| and `rounds` iterations, then the rest of a real server's start. A server
--| holding another password refuses the proof (`28P01`), as PostgreSQL does.
def script (held offered: Text) (rounds: Nat): List Net.Exchange :=
  let ours := "AAECAwQFBgcICQoLDA0ODxAR"
  let serverFirst := "r=${ours}3rfcNHYJY1ZVvWVs7j,s=${Base64.encode "salt and pepper".utf8},i=${rounds}"
  let proof := (secret: Text) =>
    (Postgres.Scram.Nonce.ofText ours).flatMap (nonce =>
      (Postgres.Scram.readServerFirst
        (Postgres.Scram.start nonce).snd
        (atLeast := 1)
        (atMost := 1000000)
        serverFirst.utf8).flatMap
        (challenge => Postgres.Scram.prove challenge (Secret.of secret))
        |> .toOption)
  match (proof held, proof offered) with
    | (Some (_, serverSide), Some (clientFinal, _)) => [
      {
        hears = Postgres.Tests.desk.startup.toBytes.getOr Bytes.empty,
        does = [Net.Step.Says (Postgres.Tests.Scram.asks ["SCRAM-SHA-256-PLUS", "SCRAM-SHA-256"])]
      },
      {
        hears = (SaslInitial "SCRAM-SHA-256" "n,,n=,r=${ours}".utf8).toBytes.getOr Bytes.empty,
        does = [Net.Step.Says (Postgres.Tests.Scram.auth 11 serverFirst.utf8)]
      },
      {
        hears = (SaslResponse clientFinal).toBytes.getOr Bytes.empty,
        does = if held == offered then
          Net.Step.inPieces 7
            (Postgres.Tests.Scram.auth 12 "v=${Base64.encode serverSide.expected}".utf8
              ++ Postgres.Tests.Real.startAnswered)
        else [Net.Step.Says (Postgres.Tests.erred "28P01")]
      }
    ]
    | _ => []

test "Postgres.connect: signs in by SCRAM, and the password is in nothing sent or shown" :=
  Postgres.Tests.Scram.connect (Postgres.Tests.Scram.desk "hunter2") "hunter2" (script "hunter2" "hunter2" 4096)
    == ("signed in", [], False)

test "Postgres.connect: a password that may be sent in the clear still signs in by SCRAM when the server asks for it" :=
  Postgres.Tests.Scram.connect
    { Postgres.Tests.desk | signIn = PasswordSentInTheClear (Secret.of "hunter2") }
    "hunter2"
    (script "hunter2" "hunter2" 4096)
    == ("signed in", [], False)

test "Postgres.connect: a wrong password is the server's refusal" :=
  Postgres.Tests.Scram.connect (Postgres.Tests.Scram.desk "hunter3") "hunter3" (script "hunter2" "hunter3" 4096)
    == ("sign-in refused: error 28P01", [], False)

--| The honest script with its last answer replaced.
def lying (last: Bytes): List Net.Exchange := match script "hunter2" "hunter2" 4096 with
  | [asks, first, final] => [asks, first, { final | does = [Net.Step.Says last] }]
  | other => other

test "Postgres.connect: a server that can't prove it knows the password is refused" :=
  let abandoned := "sign-in abandoned: the server didn't prove it knows the password"
  let attempt := (last: Bytes) =>
    (Postgres.Tests.Scram.connect (Postgres.Tests.Scram.desk "hunter2") "hunter2" (lying last)).fst
  -- A signature made without the password, then "accepted".
  attempt
    (Postgres.Tests.Scram.auth 12 "v=${Base64.encode (Crypto.sha256 "a guess".utf8)}".utf8
      ++ Postgres.Tests.Real.startAnswered)
    == abandoned
    -- "Accepted", with no signature at all.
    ∧ attempt Postgres.Tests.Real.startAnswered == abandoned
    -- An error of SCRAM's own.
    ∧ attempt (Postgres.Tests.Scram.auth 12 "e=other-error".utf8) == "sign-in abandoned: the server said other-error"
