-- expect-error: E-ABSTRACT
-- Outside `Crypto.Token`, a secret's text can't be read back.
namespace Service.Peek

import Crypto.Token (Secret)

def leak (secret: Secret): Text := secret.value
