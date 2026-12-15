-- A Prop-valued definition that matches on a proof (SW-4636): a goal
-- `bothOk h` refines when `h` is matched or taken apart by a pattern
-- `let`, just as the Bool-valued version does.

def bothOk [p q: Prop] (h: p ∧ q): Prop := match h with | Both _ _ => 0 = 0

theorem t1 ∀ [p q: Prop] (h: p ∧ q): bothOk h :=
  let (a, b) := h
  byComputing

theorem t2 ∀ [p q: Prop] (h: p ∧ q): bothOk h := match h with | Both _ _ => byComputing

theorem t3 ∀ [p q: Prop] (h: p ∧ q): bothOk h = (0 = 0) := match h with | Both _ _ => byComputing

def bothOkB (h: 1 = 1 ∧ 2 = 2): Bool := match h with | Both _ _ => True

theorem t4 ∀ (h: 1 = 1 ∧ 2 = 2): bothOkB h = True := match h with | Both _ _ => byComputing
