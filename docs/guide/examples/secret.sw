-- The guide's "A type that is never shown" (chapter 6): a wrapper whose
-- contents can't be printed or read by accident, and std's `Secret`.
namespace Keys

import Std (Env, Nat, Option, Secret, Show, Text)

-- begin api-key
--| A customer's API key. It prints as `<api key>`, has no
--| `==`, and outside `Keys` only `ApiKey.reveal` reads it.
abstract type ApiKey = new Text

def ApiKey.of (text: Text): ApiKey := ApiKey text

def ApiKey.reveal (key: ApiKey): Text := key.value

instance ApiKey.instShow: Show ApiKey := Show.fromText (_ => "<api key>")
-- end api-key

-- begin secret
type Settings = { port: Nat, signingKey: Secret, partner: ApiKey }

def Settings.read (): {Env} Option Settings :=
  (Secret.fromEnv "SIGNING_KEY").map (signingKey => { port = 8080, signingKey, partner = ApiKey.of "pk_live_7f3a9" })

test "printed settings show neither" :=
  Env.fixed [("SIGNING_KEY", "hunter2")] (() => "${Settings.read ()}")
    == "Some { port = 8080, signingKey = ***, partner = <api key> }"

test "the one way to read each" :=
  Env.fixed [("SIGNING_KEY", "hunter2")] (() => (Settings.read ()).map (.signingKey.reveal)) == Some "hunter2"
-- end secret
