ability Tick where
  get: () → {Tick} Nat

def Tick.always (n: Nat) (prog: () → {Tick | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Tick.get _, resume => resume n

-- A library function with a handler of its own round the caller's code,
-- as `Http.serve` has `Net.real` round the routes' handlers.
def library (callback: () → {e} Nat): {e} Nat := Tick.always 10 (() => Tick.get () + callback ())

def main(): {IO} () := IO.print "${Tick.always 1 (() => library (() => Tick.get ()))}"
