-- `byComputing` at a local proposition, in brackets with its type and as a
-- `let` with one: the proposition's row parameter is found from the program
-- it is given, before `byComputing` asks what it is to prove (SW-9109).
import Std (Emit, Fail, List, Nat, Text)
import Std.Effect (Effects)

def Open [e: Effects] (prog: () → {Fail | e} a): Prop := prog = prog

theorem ascribed ∀ (prog: () → {Fail, Emit Text} Nat): Open (() => prog ()) :=
  def Goal (extra: Nat): Prop := Open (() => prog () + extra)
  let done := (byComputing: Goal 3)
  byComputing

theorem annotated ∀ (prog: () → {Fail, Emit Text} Nat): Open (() => prog ()) :=
  def Goal (extra: Nat): Prop := Open (() => prog () + extra)
  let done: Goal 3 := byComputing
  byComputing

theorem noArgument ∀ (prog: () → {Fail, Emit Text} Nat): Open (() => prog ()) :=
  def Goal: Prop := Open (() => prog ())
  let done: Goal := byComputing
  done

theorem anyRow ∀ [e: Effects] (prog: () → {Fail | e} Nat): Open prog :=
  def Goal (extra: Nat): Prop := Open (() => prog () + extra)
  let done: Goal 3 := byComputing
  byComputing

-- With no row.
theorem plain ∀ (xs: List Nat): xs.length + 0 = xs.length :=
  def Goal (extra: Nat): Prop := extra + 0 = extra
  let done: Goal 3 := byComputing
  let again := (byComputing: Goal 4)
  byComputing
