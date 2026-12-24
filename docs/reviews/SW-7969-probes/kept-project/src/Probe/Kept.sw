-- Programs the unfixed compiler accepts that avoid the two shapes said to move: every hash here must be the same after the fixes.
namespace Probe.Kept

import Std (Fail, List, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

type Box = { n: Nat }

-- Retyped total, with a default, and every call gives it.
def given (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 2): {e} Nat := match n with
  | 0 => runJob (MkJob f) + start
  | Succ k => given k f (start := start) + 1

def useGiven: Nat := given 3 seven (start := 4)

-- Retyped total, a default nothing leaves out because nothing calls it.
def uncalled (f: () → {Fail | e} Nat) (start: Nat := 2) (step: Nat := start + 1): {e} Nat :=
  runJob (MkJob f) + start + step

-- Retyped, no defaults.
def bare (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f)
  | Succ k => bare k f + 1

-- Not retyped, defaults left out: recursive, mutual, from earlier parameters, with a row in the default's type.
def plain (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := n + 2): {Fail | e} Nat := match n with
  | 0 => f () + start
  | Succ k => plain k f + 1

def ping (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 1): {Fail | e} Nat := match n with
  | 0 => start
  | Succ k => pong k f + 1

def pong (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 2) (other: () → {Fail | e} Nat := f): {Fail | e} Nat :=
  match n with
    | 0 => f () + other () + start
    | Succ k => ping k f (start := start)

def middle (n: Nat) (scale: Nat := 2) (f: () → {Fail | e} Nat): {Fail | e} Nat := n + scale * f ()

def decreasingPlain (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 2): {Fail | e} Nat
    decreasing n
:=
  if h: n == 0 then f () + start else decreasingPlain (n - 1) f (start := start) + 1

-- Methods and dot calls that give every default, or have none; pipes; method values.
def Box.bump (box: Box) (by: Nat := 1): Box := { n = box.n + by }

def Box.add (box: Box) (f: () → {Fail} Nat) (by: Nat := 1): {Fail} Box := { n = box.n + f () + by }

def Box.plainAdd (box: Box) (f: () → {Fail} Nat): {Fail} Box := { n = box.n + f () }

def dots (box: Box): {Fail} Nat :=
  let a := box.add seven (by := 2)
  let { n } := box.plainAdd seven
  let c := Box.add box seven
  let (x, y) := (box.bump.n, (box |> .bump (by := 3)).n)
  a.n + n + c.n + x + y + (box |> .plainAdd seven |> .n) + (box.bump |> .bump).n

def values (boxes: List Box): List Nat := boxes.map (.bump) |> .map (.n)

def partials (box: Box): (() → {Fail} Nat) → {Fail} Box := box.plainAdd

def inHandler (n: Nat): Nat := Fail.orElse 99 (() => plain n seven + pong n seven + middle n seven + (dots { n }))

theorem useGivenIs: useGiven = 14 := byComputing

theorem inHandlerOne: inHandler 0 = 76 := byComputing

test "values" :=
  values [{ n = 1 }] == [2] ∧ Fail.orElse 0 (() => (partials { n = 1 } seven).n + decreasingPlain 2 seven) == 19
