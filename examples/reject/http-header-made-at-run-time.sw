-- expect-error: E-AUTO-STUCK
-- A header's value is checked as the program is compiled. A signature is made
-- while it runs, so the check can't be decided: the hash of a text nobody knows
-- stays a call. The error is about the header, at the call, and the library
-- says what to write instead.

import Std (Crypto, Http, Text)
import Std.Http (Request)

def signed (key body: Text): Request :=
  let signature := Crypto.hex (Crypto.hmacSha256 key.utf8 body.utf8)
  (Http.Test.postText "/payment-events" body).withHeader "pay-signature" signature
