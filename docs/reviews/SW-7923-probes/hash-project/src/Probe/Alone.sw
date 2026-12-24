-- Programs both binaries accept, whose hashes must be the same on each: a
-- function alone that is retyped total, one with a local definition, a
-- group that needs no retyping, and theorems that cite each other.
namespace Probe.Alone

import Std (Fail, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def alone (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f)
  | Succ k =>
    alone k f
      + (match k + 1 with
        | 0 => 4
        | Succ j => j)

def withLocal (n: Nat) (f: () → {Fail | e} Nat): {e} Nat :=
  def go: Nat → {e} Nat
    | 0 => runJob (MkJob f)
    | Succ k => go k + 1
  go n + 1

def isEven (n: Nat): Bool := match n with
  | 0 => True
  | Succ m => isOdd m

def isOdd (n: Nat): Bool := match n with
  | 0 => False
  | Succ m => isEven m

def ping (n: Nat) (f: () → {Fail | e} Nat): {Fail | e} Nat := match n with
  | 0 => f ()
  | Succ k => pong k f + 1

def pong (n: Nat) (f: () → {Fail | e} Nat): {Fail | e} Nat := match n with
  | 0 => 0
  | Succ k => ping k f + 1

theorem evenTwice ∀ (n: Nat): isEven (n + n) = True := match n with
  | 0 => byComputing
  | Succ m => oddTwice m

theorem oddTwice ∀ (n: Nat): isOdd (Succ (n + n)) = True := evenTwice n
