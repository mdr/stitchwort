-- expect-error: E-ABILITY
-- A handler that reads the clock has another `Sql.outcome`, which the message names.
import Std (Clock, Fail, Http, List, Nat, Sql, Throw)
import Std.Http (ApiError)

type House = { stock: List Nat }

def read (): {Clock, Sql House, Fail, Throw ApiError} Nat :=
  let now := Clock.now ()
  now.toMicros.toNat

theorem readKeeps ∀ (rule: House → Prop) (house: House) (way: Sql.Way) (before: rule house):
    Sql.keeps rule house way (Sql.outcome (() => read ())) :=
  before
