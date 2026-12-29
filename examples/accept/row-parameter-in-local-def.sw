-- A row parameter is found from the program given in a local definition too,
-- which is lifted out before the rest of the body is finished; and where a
-- handler runs a part that performs nothing besides what the handler names
-- (SW-8760).
import Std (Emit, Fail, Function, Nat, Text)
import Std.Effect (Effects)

def Open [e: Effects] (prog: () → {Fail | e} a): Prop := prog = prog

theorem anyOpen ∀ [e: Effects] (prog: () → {Fail | e} a): Open prog := byComputing

def Twice (prog: () → {Fail, Emit Text} Nat): Prop :=
  def Goal (extra: Nat): Prop := Open (() => prog () + extra)
  Goal 1 ∧ Goal 2

theorem twiceHolds ∀ (prog: () → {Fail, Emit Text} Nat): Twice prog :=
  Both (anyOpen (() => prog () + 1)) (anyOpen (() => prog () + 2))

-- Used later in the body, as a type.
theorem inProof ∀ (prog: () → {Fail, Emit Text} Nat): Open (() => prog ()) :=
  def Goal: Prop := Open (() => prog ())
  let done: Goal := anyOpen (() => prog ())
  done

def fails (_n: Nat): {Fail} Nat := Fail.fail "no"

-- `fails 3` performs only `Fail`, so `Fail.context` needs no more there.
def Beside (prog: () → {Fail, Emit Text} Nat): Prop :=
  Open (() => (let x := Fail.context "part" (() => fails 3); let y := prog (); x + y))
def After (prog: () → {Fail, Emit Text} Nat): Prop :=
  Open (() => (let y := prog (); let x := Fail.context "part" (() => fails 3); x + y))

theorem besideHolds ∀ (prog: () → {Fail, Emit Text} Nat): Beside prog := byComputing

-- `prog` and `() => prog ()` don't compute to the same value, so what is
-- proved of one takes a step to be used for the other.
opaque def Sealed [e: Effects] (prog: () → {Fail | e} a): Prop := prog = prog

theorem sealedEta ∀ [e: Effects] (prog: () → {Fail | e} a) (its: Sealed prog): Sealed (() => prog ()) :=
  rewrite Function.thunkEta prog then its
