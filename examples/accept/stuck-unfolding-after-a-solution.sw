-- A call unfolded while an unknown in it was unsolved is unfolded again once
-- the unknown is solved, however deep in the call it is (SW-8755). `lem _`
-- compares `whole`'s arguments first, and so unfolds `lastly (one … _)`, stuck.
-- Its first field then says that `_` is `True`, and the second compares the
-- same call with `True`: it was refused, as the unfolding was still the stuck
-- one, and the comparison looks only three calls down for a solved unknown.

def one (b: Bool): Bool := match b with
  | True => True
  | False => False

def four (b: Bool): Bool := one (one (one (one b)))

def lastly (b: Bool): Bool := match b with
  | True => True
  | False => False

def whole (x b: Bool): (Bool, Bool) := (b, x)

theorem lem ∀ (b: Bool): whole (lastly (one (one (one (one b))))) b = (b, b) := match b with
  | True => byComputing
  | False => byComputing

theorem explicit: whole (lastly True) True = (True, True) := lem True

theorem use: whole (lastly True) True = (True, True) := lem _
