-- expect-error: E-TYPE-MISMATCH
-- The type written says which abilities the record's functions perform, and
-- `say` performs another (SW-7737).
import Std (Effect, Nat, Text)

ability Log where
  log: Text → {Log} ()

type Host (r: Effect.Effects) = {
  elapsed: () → {r} Nat,
  say: Text → {r} ()
}

def hosted (elapsed: () → {r} Nat): Host r := { elapsed, say = Log.log }
