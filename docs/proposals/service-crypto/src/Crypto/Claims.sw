-- The plain types of a token check. They live outside `Crypto.Token`, the
-- home of the abstract types, whose definitions are all sealed.
namespace Crypto.Claims

import Std (Nat, Show, Text)

--| A moment, in seconds since 1970 (a token's `exp` is in seconds).
type Instant = new Nat

--| What SW-7670 is building, in its sketch's shape.
ability Clock where
  now: () → {Clock} Instant

def Clock.fixed (at: Instant) (prog: () → {Clock | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Clock.now _, resume => resume at

type Claims = { subject: Text, role: Text, expires: Instant }

type TokenError =
  | Malformed
  | BadSignature
  | WrongAlgorithm (claimed: Text)
  | MissingClaim (name: Text)
  | Expired (at: Nat) (now: Nat)

instance TokenError.instShow: Show TokenError :=
  Show.fromText (match
    | Malformed => "malformed"
    | BadSignature => "bad signature"
    | WrongAlgorithm claimed => "wrong algorithm '${claimed}'"
    | MissingClaim name => "no '${name}' claim"
    | Expired at now => "expired at ${at}, now ${now}")
