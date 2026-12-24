-- Experiment for service-words.md, §3: what a program can and can't do with
-- Vault's `Secret`. What it can't is in ../refused.sw.txt.
namespace App

import Std (Http, Json, Nat, Result, Text)
import Vault (Secret)

type Config = { port: Nat, proxySecret: Secret }

@[json]
type Login = { user: Text, password: Secret }

def config: Config := { port = 8080, proxySecret = Secret.of "hunter2" }

test "a record holding a secret prints the mask" := "${config}" == "{ port = 8080, proxySecret = *** }"

def login: Result Login Json.Error := Json.decodeText "{\"user\":\"ada\",\"password\":\"hunter2\"}"

test "a password is read from a body" := login.map (l => l.password.reveal) == Ok "hunter2"

test "and is never written" := login.map Json.encodeText == Ok "{\"user\":\"ada\",\"password\":\"***\"}"

test "and prints masked" := login.map (l => "${l}") == Ok "{ user = \"ada\", password = *** }"

-- The leaks of today, kept as passing tests so the note's claims stay checked.

type PlainLogin = { user: Text, password: Text }

test "today: a password typed as Text prints" :=
  "${({ user = "ada", password = "hunter2" }: PlainLogin)}" == "{ user = \"ada\", password = \"hunter2\" }"

test "today: a printed request shows its token" :=
  "${(Http.Test.get "/x").withHeader "authorization" "Bearer abc123"}"
    == "{ method = Get, path = [\"x\"], query = [], headers = { entries = [authorization: Bearer abc123] }, body = Bytes.fromNats [] }"
