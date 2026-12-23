-- How the pure SHA-256 runs: a 100,000-byte message, and SCRAM's 4096
-- iterations. Run under `time`.
namespace Service.Timing

import Std (IO, List)
import Crypto.Scram (exampleSalt, saltedPassword)
import Crypto.Sha256 (hex, sha256, utf8)

def main(): {IO} () :=
  IO.print (hex (sha256 (List.replicate 100000 97)))
  IO.print (hex (saltedPassword (utf8 "pencil") exampleSalt 4096))

def hashOnly(): {IO} () := IO.print (hex (sha256 (List.replicate 100000 97)))

def startOnly(): {IO} () := IO.print "started"
