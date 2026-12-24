-- Gets a pass without writing `Token`: `grab`'s `pass` is worked out from `Pass.shown`.
namespace Out
import Home (Pass)
import Std (Nat)

def grab [pass: Pass] (same: Pass.use pass 0 = Pass.use pass 0): Pass := pass

def viaUnifier: Pass := grab Pass.shown
