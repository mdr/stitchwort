-- expect-error: E-ABSTRACT
-- Outside `Crypto.Token`, a verified value can't be made up.
namespace Service.Forge

import Crypto.Claims (Claims, Instant)
import Crypto.Token (Verified)

def forged: Verified Claims := { value = { subject = "root", role = "admin", expires = Instant 99999999999 } }
