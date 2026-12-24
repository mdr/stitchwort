-- The same in a proof, where nothing runs: refused too, so nothing outside the home
-- depends on what a `Pass` is made of (D4212).
namespace Proofs
import Home (Pass)
import Std (Nat)

def grab [pass: Pass] (same: Pass.use pass 0 = Pass.use pass 0): Pass := pass

theorem inProof: 0 = 0 :=
  let pass := grab Pass.shown
  byComputing
