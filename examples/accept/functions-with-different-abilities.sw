-- Functions with different abilities in a list, an `if` or a `match` with
-- no type written: the whole has the abilities of all of them, whatever the
-- order (SW-8109).
import Std (IO, List, Nat)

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

def onlyAmb (n: Nat): {Amb} Nat := amb() + n

def wide (n: Nat): {Amb, Zed} Nat := amb() * zed() + n

def pure (n: Nat): Nat := n * 2

def total (fs: List (Nat → {Amb, Zed} Nat)): {Amb, Zed} Nat := fs.sumBy (f => f 1)

def narrowFirst (): {Amb, Zed} Nat :=
  let fs := [onlyZed, wide]
  total fs

def wideFirst (): {Amb, Zed} Nat :=
  let fs := [wide, onlyZed]
  total fs

-- Neither has the other's ability.
def apart (): {Amb, Zed} Nat :=
  let fs := [onlyZed, onlyAmb]
  let gs := [onlyAmb, onlyZed]
  total fs + total gs

def everyKind (): {Amb, Zed} Nat :=
  let fs := [pure, onlyZed, onlyAmb, wide]
  total fs

def ofIf (b: Bool): {Amb, Zed} Nat :=
  let f := if b then onlyZed else onlyAmb
  f 1

def ofMatch (n: Nat): {Amb, Zed} Nat :=
  let f := match n with
    | 0 => pure
    | 1 => onlyZed
    | _ => wide
  f 1

-- A list inside an `if` inside a list.
def nested (b: Bool): {Amb, Zed} Nat :=
  let fss := [if b then [onlyZed, onlyAmb] else [pure], [wide]]
  fss.sumBy total

-- A list a method is called on, one passed where any list goes, and one that
-- ends in another.
def counted (): Nat :=
  [
    onlyZed,
    match [onlyZed, onlyAmb].length with
      | 0 => onlyZed
      | _ => onlyAmb
  ].length
    + List.length [pure, onlyAmb]

def spreading (fs: List (Nat → {Amb, Zed} Nat)): {Amb, Zed} Nat :=
  let all := [pure, onlyZed, ..fs]
  total all

-- With the caller's own abilities in the rows.
def open (f: Nat → {Amb | e} Nat) (g: Nat → {Zed | e} Nat): {Amb, Zed | e} Nat :=
  let fs := [f, g]
  fs.sumBy (h => h 1)

def run (prog: () → {Amb, Zed} Nat): Nat := zedding (() => ambing prog)

test "each function runs, in the order written" := run narrowFirst = 357 ∧ run wideFirst = 357 ∧ run apart = 154

test "a pure function among them" := run everyKind = 430

test "the branches of an if and the arms of a match" :=
  run (() => ofIf True) = 6
    ∧ run (() => ofIf False) = 71
    ∧ run (() => ofMatch 0) = 2
    ∧ run (() => ofMatch 1) = 6
    ∧ run (() => ofMatch 2) = 351

test "nested, and in an open row" :=
  run (() => nested True) = 428 ∧ run (() => nested False) = 353 ∧ run (() => open onlyAmb onlyZed) = 77

test "called on, passed and spread" := counted () = 4 ∧ run (() => spreading [wide]) = 359

def main (): {IO} () :=
  IO.print "${run narrowFirst} ${run apart} ${run everyKind} ${run (() => nested True)} ${counted ()}"
