-- `stop`, imported by name, hides the one that `Lexer` brings, and a use whose
-- type is wrong says so where the other's would be right (SW-4037).
namespace App
import Lexer (..)
import Reader (stop)

def onItsOwn: Nat → Nat := stop

def called (n: Nat): Nat := stop n

-- Both calls are of the hidden name, and it is said once.
def nested (n: Nat): Nat := stop (stop n)

-- The other's type is wrong too, so nothing is said of it.
def neither: Nat → Bool := stop

-- `Reader.stop` is written in full.
def inFull (n: Nat): Nat := Reader.stop n
