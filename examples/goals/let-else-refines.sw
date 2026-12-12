-- In a proof, `let p := e else x` is the `match` it stands for, so the
-- goal is refined as that `match` refines it: below the line `o` is
-- `Some x`, and the `else` sees what a `match`'s `_` arm sees, the goal as
-- stated (docs/proposals/early-exit.md §6).
import Std (Exists, Nat, Option)

theorem someOrNone ∀ (o: Option Nat): o = None ∨ (∃ (x: Nat) => o = Some x) :=
  let Some x := o else ?
  ?
