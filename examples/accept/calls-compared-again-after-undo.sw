-- Two calls found different are compared again once solutions have been taken
-- back, since a call's unfolding is then made anew (SW-8710). `choose _ …`
-- against `choose True …` solves the first `_` only from the arguments, so
-- those must unify. There `lastly (four (… _))` is unfolded, and stuck on `_`,
-- before `whole`'s first field says what `_` is. The arguments of `rest` are
-- compared next, and by the stuck unfolding they still differ from `lastly
-- True`. What `ignores`' arguments solve is taken back when `1` meets `2`,
-- and then `rest`'s second field compares the two calls again: equal. The `_`
-- is twenty calls down so that the comparison doesn't see what it waits for.

def one (b: Bool): Bool := match b with
  | True => True
  | False => False

def four (b: Bool): Bool := one (one (one (one b)))

def lastly (b: Bool): Bool := match b with
  | True => True
  | False => False

def ignores (z n: Nat): Bool := True

def rest (x: Bool) (z n: Nat): (Bool, Bool) := (ignores z n, x)

def whole (x b: Bool) (z n: Nat): (Bool, (Bool, Bool)) := (b, rest x z n)

def choose (b: Bool) (p: (Bool, (Bool, Bool))): (Bool, (Bool, Bool)) := match b with
  | True => p
  | False => p

theorem lem ∀ (c b: Bool) (z: Nat):
    choose c (whole (lastly (four (four (four (four (four b)))))) b z 1) = (b, (True, b)) ∧ z = z :=
  match c, b with
    | True, True => Both byComputing byComputing
    | True, False => Both byComputing byComputing
    | False, True => Both byComputing byComputing
    | False, False => Both byComputing byComputing

theorem use: choose True (whole (lastly True) True 3 2) = (True, (True, True)) ∧ 3 = 3 := lem _ _ _
