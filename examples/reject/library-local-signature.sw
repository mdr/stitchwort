-- expect-error: E-TYPE-MISMATCH
-- A wrong argument to a local definition of the library says its signature, as
-- one to a program's own does.

import Std (Nat, Postgres)

def spelled (code: Text): Text := Postgres.Scram.shown.hex code
