-- Experiment for service-words.md, §3: a secret as an abstract type, with
-- no language change.
namespace Vault

import Std (Described, Json, Show, Text)
import Std.Described (DText, SText)

--| Text that is never shown: it prints as `***`, has no `==` and no order,
--| and is written to JSON as `"***"`. `Secret.reveal` is the one way to read it.
abstract type Secret = new Text

def Secret.of (text: Text): Secret := Secret text

--| The one way to read a secret.
def Secret.reveal (secret: Secret): Text := secret.value

instance Secret.instShow: Show Secret := Show.fromText (_ => "***")

--| Read from JSON text; written as `"***"`, so writing doesn't undo reading.
instance Secret.instJson: Json.Codec Secret := {
  described = {
    shape = SText,
    toData = _ => DText "***",
    fromData = match
      | DText text => Ok (Secret text)
      | _ => Described.notA "a secret"
  }
}
