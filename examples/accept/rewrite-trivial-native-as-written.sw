-- A `rewrite` by a rule whose left side is a native's call that computes to
-- its right side: `0 * values.size + start` is kept as written, since
-- `values.size` is a glued call (docs/proposals/lazy-natives.md), but
-- computes to `start`. The visible `start` on the goal's right is no copy
-- hidden inside a call, so the rewrite is made as written and the goal
-- keeps `root.pow 0` as a call for the next rule to find. It used to be
-- taken for a hidden copy, the goal was searched unfolded instead, and
-- `root.pow 0` came back computed (`1 % Mod.size n`), so `Mod.powZero`
-- found nothing (E-REWRITE-NOTHING; SW-6136, AoC 2026 day 4).
import Std (Array, Mod, Nat)

theorem keepsTheCall ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n)) (start: Nat):
    values.getOr (0 * values.size + start) Mod.zero * Mod.pow root 0 = values.getOr start Mod.zero :=
  let first: 0 * values.size + start = start := arithmetic
  rewrite first, Mod.powZero root, Mod.mulOne (values.getOr start Mod.zero)
