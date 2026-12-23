-- A service that wants a signed-in caller, a sign-in that checks a token,
-- and a test that needs no key at all.
namespace Service.Demo

import Std (IO, Result, Text)
import Crypto.Claims (Claims, Clock, Instant, TokenError)
import Crypto.Token (HmacKey, Secret, Token, Verified)

--| Who is calling. `who` gives a `Verified Claims`, which only a token check
--| builds, so a handler of `Caller` can't answer with a caller it made up.
ability Caller where
  who: () → {Caller} Verified Claims

def greet (): {Caller} Text :=
  let caller := (Caller.who ()).claims
  "hello ${caller.subject} (${caller.role})"

--| Sign-in: the bearer token is checked once, here, and the service inside
--| reads the result.
def signedIn (key: HmacKey) (bearer: Text) (prog: () → {Caller | e} a): {Clock | e} Result a TokenError :=
  match Token.check key bearer with
    | Err refused => Err refused
    | Ok verified =>
      handle prog() with
        | return result => Ok result
        | Caller.who _, resume => resume verified

def answer (key: HmacKey) (now: Nat) (bearer: Text): Text :=
  match Clock.fixed (Instant now) (() => signedIn key bearer greet) with
    | Ok text => "200 ${text}"
    | Err refused => "401 ${refused}"

def good: Text :=
  "eyJhbGciOiJIUzI1NiIsInR5cCI6IkpXVCJ9.eyJzdWIiOiJhZGEiLCJyb2xlIjoic3RhZmYiLCJleHAiOjIwMDB9.MFCkNcoARTuRw3PpZKmp4RRjF3Igw5DlN5qzL5bwi_o"

def key: HmacKey := HmacKey.forTest "a-test-key-of-32-bytes-or-more!!"

test "signed in" := answer key 1999 good == "200 hello ada (staff)"

test "too late" := answer key 2001 good == "401 expired at 2000, now 2001"

--| What a listener does before it opens its port.
def startUp (key: HmacKey): Text :=
  if key.isForTests then "refusing to start: the signing key is a test key" else "listening with ${key}"

def main(): {IO} () :=
  IO.print (answer key 1999 good)
  IO.print (answer key 2001 good)
  IO.print (answer key 1999 "${good}x")
  IO.print (startUp key)
  match HmacKey.fromSecret (Secret.fromSetting "a-production-key-from-the-environment") with
    | Some real => IO.print (startUp real)
    | None => IO.print "the secret is too short to be a key"
