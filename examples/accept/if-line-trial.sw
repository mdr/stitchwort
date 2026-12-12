-- A branch that fits `Empty` only because its type picks an instance is
-- checked at `Empty`, never at the block's type: the line fails, and the
-- block can't return the `Nat` instance's 3 from it.
import Std (Empty, Fail, Nat, Option, Text)

interface Pick (t: Type) = { pick: Text → {Fail} t }

instance pickEmpty: Pick Empty := { pick = (s => Fail.fail s) }

instance pickNat: Pick Nat := { pick = (s => s.length) }

def choose [t: Type] [auto p: Pick t] (s: Text): {Fail} t := p.pick s

def picked (b: Bool): {Fail} Nat :=
  if b then choose "abc"
  7

test "the line fails, and never returns the branch's value" :=
  Fail.toOption (() => picked True) == None && Fail.toOption (() => picked False) == Some 7

-- What the condition decides about an earlier unknown isn't the branch's
-- doing: `x`'s type is settled by `x = 0`, and `Fail.fail` still makes the
-- line a check, so the lines below have `h: ¬(x = 0)`.
def guarded (n: Nat): {Fail} Nat :=
  let f := x =>
    if h: x = 0 then Fail.fail "zero"
    let ok: ¬(x = 0) := h
    x
  f n

test "a condition typing an earlier unknown" :=
  Fail.toOption (() => guarded 0) == None && Fail.toOption (() => guarded 4) == Some 4
