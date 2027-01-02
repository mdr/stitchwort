-- Two programs that make the same calls, one naming the call's result by a
-- `let` and the other using it inside an expression, aren't equal by computing.
-- The error says that this is all they differ in, and what to write (SW-9399).
-- expect-error: E-TYPE-MISMATCH
-- expect-error: E-REFL
import Std (Int, Nat, Option)

ability Asks where
  ask: () → {Asks} Nat

def named (item: () → {Asks} Nat): {Asks} Option Int :=
  let n := item()
  Some (-n.toInt)

def inline (item: () → {Asks} Nat): {Asks} Option Int := Some (-item().toInt)

def Good (program: () → {Asks} Option Int): Prop := program = program

theorem carried ∀ (item: () → {Asks} Nat) (good: Good (() => named item)): Good (() => inline item) := good

theorem equal ∀ (item: () → {Asks} Nat): (() => named item) = (() => inline item) := byComputing

-- Programs that compute different things aren't said to differ only in that.
def positive (item: () → {Asks} Nat): {Asks} Option Int := Some item().toInt

theorem same ∀ (item: () → {Asks} Nat): (() => inline item) = (() => positive item) := byComputing
