-- expect-error: E-PARTIAL
import Std (Throw)
import Std.Effect (Effects)

def Kept [e: Effects] (run: () → {Throw Text | e} Nat): Prop := run = run

-- The statement needs `e` total, so the theorem isn't about a partial `run`.
theorem kept ∀ (run: () → {Throw Text | e} Nat): Kept run := byComputing

def spin (n: Nat): {Throw Text, Partial} Nat := spin (n + 1)

theorem ofPartial: True := match kept (() => spin 0) with | _ => byComputing
