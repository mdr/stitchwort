-- The two shapes said to move, in a form the unfixed compiler accepts.
namespace Probe.Moves

import Std (Fail, Nat)
import Std.Effect (Effects)
import Probe.Kept (Job, MkJob, runJob, seven, Box)

-- (i) a default that captures a parameter with the row variable in its type; every call names it.
def capturing (n: Nat) (f: () → {Fail | e} Nat) (again: () → {Fail | e} Nat := f): {e} Nat := match n with
  | 0 => runJob (MkJob f) + runJob (MkJob again)
  | Succ k => capturing k f (again := again) + 1

def useCapturing: Nat := capturing 2 seven (again := seven)

-- (ii) the result of a dot call that leaves a default out, bound whole.
def Box.twice (box: Box) (body: () → {Fail} Nat) (tries: Nat := 3): {Fail} (Nat, Box) :=
  if tries == 0 then Fail.fail "no tries" else (body () * 2, { n = box.n + tries })

def byDot (box: Box): {Fail} Nat :=
  let pair := box.twice seven
  pair.fst + pair.snd.n

theorem useCapturingIs: useCapturing = 16 := byComputing
