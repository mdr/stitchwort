-- expect-error: E-UNSOLVED
-- `e` isn't found from a program whose own row isn't known. Nothing says
-- what else `anyRow 3` may perform, and `prog` performs `Emit Text` beside
-- it, so `f` can be `{Emit Text}` or no more than `anyRow` needs.
import Std (Emit, Fail, Nat, Text)
import Std.Effect (Effects)

def Open [e: Effects] (prog: () → {Fail | e} a): Prop := prog = prog

def anyRow [f: Effects] (n: Nat): {Fail | f} Nat := n

def use (prog: () → {Fail, Emit Text} Nat): Prop := Open (() => (let x := prog (); let y := anyRow 3; x + y))
