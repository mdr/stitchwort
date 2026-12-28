-- A statement that needs its row variable total: `Kept` declares its row, so a
-- `run` in `{Throw Text | e}` fits it only where `e` can't be partial. The
-- statement is read again with `e` total, as a definition whose body needs it is.
import Std (Fail, Nat, Throw)
import Std.Effect (Effects)

def Kept [e: Effects] (holds: (() → {Throw Text | e} Nat) → Prop) (run: () → {Throw Text | e} Nat): Prop := holds run

theorem law ∀ [e: Effects] (holds: (() → {Throw Text | e} Nat) → Prop)
    (run: () → {Throw Text | e} Nat) (given: holds run):
    Kept holds run :=
  given

-- `e` in the statement alone, bound by itself.
theorem inConclusion ∀ (holds: (() → {Throw Text | e} Nat) → Prop) (run: () → {Throw Text | e} Nat) (given: holds run):
    Kept holds run :=
  law holds run given

theorem inParameter ∀ (holds: (() → {Throw Text | e} Nat) → Prop) (run: () → {Throw Text | e} Nat)
    (kept: Kept holds run):
    holds run :=
  kept

-- The one with `e` declared is the same statement: each proves the other.
theorem declared ∀ [e: Effects] (holds: (() → {Throw Text | e} Nat) → Prop) (run: () → {Throw Text | e} Nat)
    (kept: Kept holds run):
    holds run :=
  inParameter holds run kept

theorem bare ∀ (run: () → {e} Nat) (same: Kept (_ => True) (() => run ())): True := byComputing

-- A definition's signature, with a default beside it.
def counted (run: () → {Throw Text | e} Nat)
    (kept: Kept (_ => True) run)
    (start: Nat := 2) (step: Nat := start + 1):
    Nat :=
  start + step

test "its defaults" := counted (() => 1) byComputing == 5
test "one given" := counted (() => 1) byComputing (start := 4) == 9

-- `e` may be partial in a statement that doesn't need it total.
def runs (run: () → {Throw Text | e} Nat): Prop := run = run

theorem maybePartial ∀ (run: () → {Throw Text | e} Nat): runs run := byComputing

def spin (n: Nat): {Throw Text, Partial} Nat := spin (n + 1)

theorem ofPartial: runs (() => spin 0) := maybePartial (() => spin 0)
