-- A list's functions get the abilities of them all where one of them is a
-- call that is refused for another of its arguments, or whose own abilities
-- come from its arguments and aren't all known yet (SW-9208).
import Std (List, Nat, Text)

ability Zed where
  zed: () → {Zed} Nat

ability Amb where
  amb: () → {Amb} Nat

def zedding (prog: () → {Zed | e} a): {e} a :=
  handle prog() with
    | return r => r
    | zed (), resume => resume 5

def ambing (prog: () → {Amb | e} a): {e} a :=
  handle prog() with
    | return r => r
    | amb (), resume => resume 70

def onlyZed (n: Nat): {Zed} Nat := zed() + n

def ambText (t: Text): {Amb} Text := "${t}${amb()}"

def after [r: Std.Effect.Effects] (first: Text → {r} Text) (next: Nat → {r} Nat) (n: Nat): {r} Nat :=
  (first "").length + next n

def before [r: Std.Effect.Effects] (next: Nat → {r} Nat) (last: Text → {r} Text) (n: Nat): {r} Nat :=
  next n + (last "").length

def total (fs: List (Nat → {Amb, Zed} Nat)): {Amb, Zed} Nat := fs.sumBy (f => f 1)

def firstArgument (): {Amb, Zed} Nat :=
  let fs := [onlyZed, after ambText onlyZed]
  total fs

def lastArgument (): {Amb, Zed} Nat :=
  let fs := [onlyZed, before onlyZed ambText]
  total fs

def lambdaArgument (): {Amb, Zed} Nat :=
  let fs := [onlyZed, after (t => ambText t) onlyZed]
  total fs

def branches (b: Bool): {Amb, Zed} Nat :=
  let f := if b then onlyZed else after ambText onlyZed
  f 1

def run (prog: () → {Amb, Zed} Nat): Nat := zedding (() => ambing prog)

test "each function runs" := run firstArgument = 14 ∧ run lastArgument = 14 ∧ run lambdaArgument = 14

test "the branches of an if" := run (() => branches True) = 6 ∧ run (() => branches False) = 8

test "called on" := [onlyZed, after ambText onlyZed].length = 2
