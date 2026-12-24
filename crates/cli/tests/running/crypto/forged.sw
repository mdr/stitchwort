-- Dishonest PostgreSQL servers, scripted, against `Postgres.connect` with
-- `signIn = Password "hunter2"` (made up), from the review of SCRAM sign-in
-- (docs/reviews/SW-8000-scram-review.md). Each line: the case, what the
-- client said, how many of its messages left the script, and whether the
-- password was seen in anything sent or described. Only a server that
-- knows the password and keeps to the protocol is signed in to: the first
-- case and the last six.
namespace Forged

import Std (Base64, Bytes, Clock, Crypto, Entropy, IO, Instant, List, Nat, Net, Option, Postgres, Result, Secret, Text)
import Std.Postgres.SignInWith (Password, PasswordSentInTheClear)
import Std.Postgres.Frontend (SaslInitial, SaslResponse)

def ours: Text := "AAECAwQFBgcICQoLDA0ODxAR"

def salt: Text := Base64.encode "salt and pepper".utf8

def startup: Bytes := Postgres.Tests.desk.startup.toBytes.getOr Bytes.empty

def initial: Bytes := (SaslInitial "SCRAM-SHA-256" "n,,n=,r=${ours}".utf8).toBytes.getOr Bytes.empty

--| What an honest client and server make of `serverFirst`: the client's
--| final message, and the server's signature.
def honest (serverFirst: Text): Option (Bytes, Bytes) :=
  (Postgres.Scram.Nonce.ofText ours).flatMap (nonce =>
    (Postgres.Scram.readServerFirst
      (Postgres.Scram.start nonce).snd
      (atLeast := 1)
      (atMost := 1000000)
      serverFirst.utf8).flatMap
      (challenge => Postgres.Scram.prove challenge (Secret.of "hunter2"))
      |> .toOption)
    |> .map ((final, proved) => (final, proved.expected))

def run (name: Text) (settings: Postgres.Settings) (script: List Net.Exchange): {IO} () :=
  let (said, unexpected, leaked) := Postgres.Tests.Scram.connect settings "hunter2" script
  IO.print "${name}: ${said} | left script: ${unexpected.length} | password seen: ${leaked}"

def desk: Postgres.Settings := Postgres.Tests.Scram.desk "hunter2"

--| The server answers the start-up message with `says`.
def atStart (name: Text) (says: List Bytes): {IO} () :=
  run name desk [{ hears = startup, does = says.map Net.Step.Says }]

--| The server asks for SCRAM, then sends `serverFirst` as its first message.
def atFirst (name serverFirst: Text): {IO} () := run name desk [
  { hears = startup, does = [Net.Step.Says (Postgres.Tests.Scram.asks ["SCRAM-SHA-256"])] },
  { hears = initial, does = [Net.Step.Says (Postgres.Tests.Scram.auth 11 serverFirst.utf8)] }
]

--| An honest exchange up to the client's proof, with `serverFirst`; then the
--| server says what `last` makes of its true signature.
def atLastWith (settings: Postgres.Settings) (name serverFirst: Text) (last: Bytes → List Bytes): {IO} () :=
  match honest serverFirst with
    | None => IO.print "${name}: (the honest client refuses this server-first)"
    | Some (final, signature) => run name settings [
      { hears = startup, does = [Net.Step.Says (Postgres.Tests.Scram.asks ["SCRAM-SHA-256"])] },
      { hears = initial, does = [Net.Step.Says (Postgres.Tests.Scram.auth 11 serverFirst.utf8)] },
      { hears = (SaslResponse final).toBytes.getOr Bytes.empty, does = (last signature).map Net.Step.Says }
    ]

def atLast (name serverFirst: Text) (last: Bytes → List Bytes): {IO} () := atLastWith desk name serverFirst last

def good: Text := "r=${ours}3rfcNHYJY1ZVvWVs7j,s=${salt},i=4096"

def v (signature: Bytes): Bytes := Postgres.Tests.Scram.auth 12 "v=${Base64.encode signature}".utf8

def ok: Bytes := Postgres.Tests.Real.startAnswered

def main (): {IO} () :=
  atLast "honest" good (s => [v s ++ ok])
  atStart "no mechanisms" [Postgres.Tests.Scram.asks []]
  atStart "lower-case mechanism" [Postgres.Tests.Scram.asks ["scram-sha-256"]]
  atStart "PLUS only" [Postgres.Tests.Scram.asks ["SCRAM-SHA-256-PLUS"]]
  atStart "mechanism with a prefix" [Postgres.Tests.Scram.asks ["SCRAM-SHA-256x", "xSCRAM-SHA-256"]]
  atStart "SASL continue before SASL" [Postgres.Tests.Scram.auth 11 good.utf8]
  atStart "SASL final before SASL" [Postgres.Tests.Scram.auth 12 "v=AAAA".utf8]
  atStart "MD5" [Postgres.Tests.Scram.auth 5 "abcd".utf8]
  atStart "accepted at once (skips SCRAM)" [ok]
  atStart "cleartext asked" [Postgres.Tests.Scram.auth 3 Bytes.empty]
  atStart "truncated ask" [(Postgres.Tests.Scram.asks ["SCRAM-SHA-256"]).take 9]
  atStart "asks twice at once" [
    Postgres.Tests.Scram.asks ["SCRAM-SHA-256"] ++ Postgres.Tests.Scram.asks ["SCRAM-SHA-256"]
  ]
  atStart "asks then accepted at once" [Postgres.Tests.Scram.asks ["SCRAM-SHA-256"] ++ ok]
  atStart "says nothing" []
  atFirst "nonce only starts right" "r=AAECAwQFBgcICQoLDA0ODxAQxyz,s=${salt},i=4096"
  atFirst "nonce shorter than ours" "r=AAECAwQF,s=${salt},i=4096"
  atFirst "nonce empty" "r=,s=${salt},i=4096"
  atFirst "bad base64 salt" "r=${ours}xyz,s=c2FsdA,i=4096"
  atFirst "salt with a space" "r=${ours}xyz,s=c2Fs dA==,i=4096"
  atFirst "count 0" "r=${ours}xyz,s=${salt},i=0"
  atFirst "count 00" "r=${ours}xyz,s=${salt},i=00"
  atFirst "count empty" "r=${ours}xyz,s=${salt},i="
  atFirst "count -1" "r=${ours}xyz,s=${salt},i=-1"
  atFirst "count +5" "r=${ours}xyz,s=${salt},i=+5"
  atFirst "count in full-width digits" "r=${ours}xyz,s=${salt},i=４０９６"
  atFirst "count 1" "r=${ours}xyz,s=${salt},i=1"
  atFirst "count one under the least" "r=${ours}xyz,s=${salt},i=4095"
  atFirst "count over the limit" "r=${ours}xyz,s=${salt},i=1000001"
  atFirst "count of 19 digits" "r=${ours}xyz,s=${salt},i=1000000000000000000"
  atFirst "count 2^64" "r=${ours}xyz,s=${salt},i=18446744073709551616"
  atFirst "m= first" "m=x,r=${ours}xyz,s=${salt},i=4096"
  atFirst "e= as first" "e=other-error"
  atFirst "r twice" "r=${ours}xyz,r=${ours}abc,s=${salt},i=4096"
  atFirst "s twice" "r=${ours}xyz,s=${salt},s=${salt},i=4096"
  atFirst "reordered" "s=${salt},r=${ours}xyz,i=4096"
  atFirst "i missing" "r=${ours}xyz,s=${salt}"
  atFirst "empty" ""
  atFirst "truncated" "r=${ours}xyz,s=${salt},i"
  run "not UTF-8" desk [
    { hears = startup, does = [Net.Step.Says (Postgres.Tests.Scram.asks ["SCRAM-SHA-256"])] },
    { hears = initial, does = [Net.Step.Says (Postgres.Tests.Scram.auth 11 (Bytes.fromNats [114, 61, 255, 254]))] }
  ]
  run "asks SASL again instead of first" desk [
    { hears = startup, does = [Net.Step.Says (Postgres.Tests.Scram.asks ["SCRAM-SHA-256"])] },
    { hears = initial, does = [Net.Step.Says (Postgres.Tests.Scram.asks ["SCRAM-SHA-256"])] }
  ]
  run "cleartext asked after SCRAM began" desk [
    { hears = startup, does = [Net.Step.Says (Postgres.Tests.Scram.asks ["SCRAM-SHA-256"])] },
    { hears = initial, does = [Net.Step.Says (Postgres.Tests.Scram.auth 3 Bytes.empty)] }
  ]
  run "accepted after our first" desk [
    { hears = startup, does = [Net.Step.Says (Postgres.Tests.Scram.asks ["SCRAM-SHA-256"])] },
    { hears = initial, does = [Net.Step.Says ok] }
  ]
  run "final instead of first" desk [
    { hears = startup, does = [Net.Step.Says (Postgres.Tests.Scram.asks ["SCRAM-SHA-256"])] },
    { hears = initial, does = [Net.Step.Says (Postgres.Tests.Scram.auth 12 "v=AAAA".utf8)] }
  ]
  atLast "signature one byte short" good (s => [v (s.take 31) ++ ok])
  atLast "signature one byte long" good (s => [v (s ++ Bytes.fromNats [0]) ++ ok])
  atLast "signature empty" good (_ => [Postgres.Tests.Scram.auth 12 "v=".utf8 ++ ok])
  atLast "signature last bit flipped" good (s => [v (Crypto.xor s (Bytes.fromNats (List.replicate 31 0 ++ [1]))) ++ ok])
  atLast "final empty" good (_ => [Postgres.Tests.Scram.auth 12 Bytes.empty ++ ok])
  atLast "final with v second" good (s => [Postgres.Tests.Scram.auth 12 "x=1,v=${Base64.encode s}".utf8 ++ ok])
  atLast "accepted before final" good (s => [ok])
  atLast "accepted, then the right final" good (s =>
    [Postgres.Tests.bare 82 |> (_ => Postgres.Tests.Scram.auth 0 Bytes.empty) |> (accepted => accepted ++ v s)])
  atLast "first message repeated" good (_ => [Postgres.Tests.Scram.auth 11 good.utf8])
  atLast "right final twice" good (s => [v s ++ v s ++ ok])
  atLast "right final, no 'accepted', then ready" good (s => [v s ++ ok.drop 9])
  atLast "right final, then cleartext asked" good (s => [v s ++ Postgres.Tests.Scram.auth 3 Bytes.empty])
  atLast "right final, then SASL asked again" good (s => [v s ++ Postgres.Tests.Scram.asks ["SCRAM-SHA-256"]])
  atLast "right final, then error" good (s => [v s ++ Postgres.Tests.erred "28P01"])
  atLast "right final, then hangs up" good (s => [v s])
  atLast "final truncated" good (s => [(v s).take 20])
  run "clear allowed: SCRAM begun then accepted unproven"
    { Postgres.Tests.desk | signIn = PasswordSentInTheClear (Secret.of "hunter2") }
    [
      { hears = startup, does = [Net.Step.Says (Postgres.Tests.Scram.asks ["SCRAM-SHA-256"])] },
      { hears = initial, does = [Net.Step.Says ok] }
    ]
  atLast "nonce exactly ours (server adds nothing)" "r=${ours},s=${salt},i=4096" (s => [v s ++ ok])
  atLast "empty salt" "r=${ours}xyz,s=,i=4096" (s => [v s ++ ok])
  atLastWith
    { desk | scramRoundsAtLeast = 1 }
    "count 1, where the settings accept it"
    "r=${ours}xyz,s=${salt},i=1"
    (s => [v s ++ ok])
  atLast "i twice" "r=${ours}xyz,s=${salt},i=4096,i=1" (s => [v s ++ ok])
  atLast "leading zeros" "r=${ours}xyz,s=${salt},i=0004096" (s => [v s ++ ok])
  atLast "m= after i" "r=${ours}xyz,s=${salt},i=4096,m=must" (s => [v s ++ ok])
