-- What only library code can do in a test's time: RFC 7914 §11's
-- PBKDF2-HMAC-SHA-256 vector with 80,000 iterations (its first block), and
-- RFC 7677 §3's SCRAM exchange with 4,096.
namespace CryptoSlow

import Std (Bytes, Crypto, IO, List, Nat, Postgres, Result, Secret, Text)

def hex (bytes: Bytes): Text :=
  let digit := (n: Nat) => "0123456789abcdef".slice n (n + 1)
  Text.concat (bytes.toNats.map (byte => digit (byte / 16) ++ digit (byte % 16)))

def scram (): Text := match Postgres.Scram.Nonce.ofText "rOprNGfwEbeRWgbNEkqO" with
  | None => "no nonce"
  | Some nonce =>
    let started := (Postgres.Scram.startAs "user" nonce).snd
    let serverFirst := "r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF\$k0,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=4096"
    match (Postgres.Scram.readServerFirst started (atLeast := 4096) (atMost := 4096) serverFirst.utf8).flatMap
      (challenge => Postgres.Scram.prove challenge (Secret.of "pencil")) with
      | Err why => why.describe
      | Ok (final, proved) =>
        let server := Postgres.Scram.checkServerFinal proved "v=6rriTRBi23WpRR/wtup+mMhUZUn/dB5nLTJRsjl95G4=".utf8
        "${final.toTextLossy} ${server.isOk}"

def main (): {IO} () :=
  IO.print (hex (Crypto.pbkdf2HmacSha256 "Password".utf8 "NaCl".utf8 80000))
  IO.print (scram ())
