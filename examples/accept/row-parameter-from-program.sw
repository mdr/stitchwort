-- A row parameter, the `e` of `Open` below, is found from the program given:
-- it is what the program performs besides the abilities `Open` names, in a
-- row's order, whichever way the program is written.
import Std (Clock, Emit, Fail, List, Nat, Text)
import Std.Effect (Effects)

def Open [e: Effects] (prog: () → {Fail | e} a): Prop := prog = prog

theorem anyOpen ∀ [e: Effects] (prog: () → {Fail | e} a): Open prog := byComputing

-- By name, and as a lambda.
theorem named ∀ (prog: () → {Fail, Emit Text} Nat): Open prog := anyOpen prog
theorem inLambda ∀ (prog: () → {Fail, Emit Text} Nat): Open (() => prog ()) := anyOpen (() => prog ())

-- Two more abilities, given one at a time and not in a row's order.
def TwoMore (say: Text → {Emit Text} ()) (time: () → {Clock} Nat): Prop := Open (() => (say "a"; time ()))

-- A row that names an ability between those the program has.
def OpenClock [e: Effects] (prog: () → {Clock | e} a): Prop := prog = prog
def Between (prog: () → {Fail, Clock, Emit Text} a): Prop := OpenClock (() => prog ())

-- No ability named besides `e`.
def AnyRow [e: Effects] (prog: () → {e} a): Prop := prog = prog
def All (prog: () → {Fail, Emit Text} a): Prop := AnyRow (() => prog ())

-- An operation, a loop, and a handler inside.
def Operation: Prop := Open (() => Emit.emit "a")
def Loop (work: Text → {Fail, Emit Text} ()) (xs: List Text): Prop := Open (() => xs.forEach (x => work x))
def Handler (prog: () → {Fail, Emit Text} Nat): Prop := OpenClock (() => Fail.context "worker" (() => prog ()))

-- Two programs: `e` has what either performs.
def Both [e: Effects] (p q: () → {Fail | e} a): Prop := p = p ∧ q = q
def EmitAndClock (p: () → {Fail, Emit Text} a) (q: () → {Fail, Clock} a): Prop := Both (() => p ()) (() => q ())

-- In the arms of a recursive definition, whose body is checked twice.
def InArms (n: Nat) (prog: () → {Fail, Emit Text} Nat): Prop := match n with
  | 0 => Open (() => prog ())
  | Succ m => Open (() => prog ()) ∧ InArms m prog

-- None besides: `e` is the empty row.
def NoMore (prog: () → {Fail} a): Prop := Open (() => prog ())
