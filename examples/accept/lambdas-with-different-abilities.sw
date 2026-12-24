-- A lambda after a function with fewer abilities, in a list, an `if` or a
-- `match` with no type written: the whole has the lambda's too (SW-8194).
import Std (Emit, IO, List, Nat, Text)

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

def double (n: Nat): Nat := n * 2

def inList (): {Amb, Zed} Nat :=
  let fs := [onlyZed, (n: Nat) => amb() + n]
  fs.sumBy (f => f 1)

def untyped (): {Amb, Zed} Nat :=
  let fs := [double, n => zed() + n, n => amb() * zed() + n]
  fs.sumBy (f => f 1)

def inIf (b: Bool): {Amb, Zed} Nat :=
  let f := if b then onlyZed else n => amb() + n
  f 1

def inMatch (n: Nat): {Amb, Zed} Nat :=
  let f := match n with
    | 0 => onlyZed
    | _ => m => amb() + m
  f 1

-- An ability with a type of its own, which the lambda's body says.
def telling (): {Emit Text, Zed} Nat :=
  let fs := [
    onlyZed,
    (n: Nat) =>
      Emit.emit "telling"
      n
  ]
  fs.sumBy (f => f 1)

def run (prog: () → {Amb, Zed} Nat): Nat := zedding (() => ambing prog)

test "a list" := run inList = 77 ∧ run untyped = 359

test "an if and a match" :=
  run (() => inIf True) = 6 ∧ run (() => inIf False) = 71 ∧ run (() => inMatch 0) = 6 ∧ run (() => inMatch 1) = 71

test "an ability with an argument" := zedding (() => Emit.toListIn telling) = (["telling"], 7)

def main (): {IO} () := IO.print "${run inList} ${run untyped} ${run (() => inIf False)} ${run (() => inMatch 1)}"
