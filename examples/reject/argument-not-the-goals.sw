-- expect-error: E-TYPE-MISMATCH
-- A proof that repeats a program's test, written another way: the test is the
-- error, not `before`, whose type then has unknowns in it (SW-8600).
import Std (Bool, Nat, Text)

--| What a program leaves keeps the rule.
def Keeps (rule: Nat → Prop) (run: () → Nat): Prop := rule (run ())

theorem testing ∀ [rule: Nat → Prop] (asks: Bool) (ifSo ifNot: () → Nat)
    (so: asks = True → Keeps rule ifSo)
    (no: asks = False → Keeps rule ifNot):
    Keeps rule (() => if asks then ifSo () else ifNot ()) :=
  match asks with
    | True => so byComputing
    | False => no byComputing

def Small (n: Nat): Prop := n ≤ 9

def handler (start: Nat) (reason: Text): Nat := if reason.trim.isEmpty then start else 3

theorem anotherTest ∀ (start: Nat) (reason: Text) (before: Small start): Keeps Small (() => handler start reason) :=
  testing (reason.trim == "") _ _ (_ => before) (_ => (byComputing: 3 ≤ 9))

-- The same in a proof inside another's argument.
def twice (start: Nat) (reason: Text): Nat :=
  if reason.isEmpty then start
  else if reason.trim.isEmpty then start
  else 3

theorem inside ∀ (start: Nat) (reason: Text) (before: Small start): Keeps Small (() => twice start reason) :=
  testing reason.isEmpty _ _ (_ => before) (_ =>
    testing (reason.trim == "") _ _ (_ => before) (_ => (byComputing: 3 ≤ 9)))

-- The test is as the program has it, so the argument that is wrong is the error.
theorem wrongFact ∀ (start: Nat) (reason: Text) (before: Small 4): Keeps Small (() => handler start reason) :=
  testing reason.trim.isEmpty _ _ (_ => before) (_ => (byComputing: 3 ≤ 9))
