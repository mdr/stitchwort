-- expect-error: E-TYPE-MISMATCH
-- A law about a program of `{Store, Timer}`, used for one written for
-- `{Store}` and moved there: the move isn't printed, so the note says it, from
-- which abilities to which (SW-8690). `atItsOwn` and `written`, where nothing is
-- moved, check.
import Std (Bool, Nat)

ability Store where
  put: Nat → {Store} ()

ability Timer where
  tick: () → {Timer} Nat

def Fits (rule: Nat → Prop) (prog: () → {Store} Nat): Prop := ∀ (n: Nat) => rule n → prog = prog

def FitsTimed (rule: Nat → Prop) (prog: () → {Store, Timer} Nat): Prop := ∀ (n: Nat) => rule n → prog = prog

theorem FitsTimed.ifElse ∀ [rule: Nat → Prop] [asked: Bool] [yes no: () → {Store, Timer} Nat]
    (whenTrue: FitsTimed rule yes) (whenFalse: FitsTimed rule no):
    FitsTimed rule (() => if asked then yes () else no ()) :=
  n kept => byComputing

theorem Fits.ifElse ∀ [rule: Nat → Prop] [asked: Bool] [yes no: () → {Store} Nat]
    (whenTrue: Fits rule yes) (whenFalse: Fits rule no):
    Fits rule (() => if asked then yes () else no ()) :=
  n kept => byComputing

def stored (n: Nat): {Store} Nat :=
  put n
  n

def keep (asked: Bool) (n: Nat): {Store} Nat := if asked then n else stored n

def keepTimed (asked: Bool) (n: Nat): {Store, Timer} Nat := if asked then n else stored n

theorem moved ∀ (rule: Nat → Prop) (asked: Bool) (n: Nat): FitsTimed rule (() => keep asked n) :=
  FitsTimed.ifElse (n kept => byComputing) (n kept => byComputing)

theorem atItsOwn ∀ (rule: Nat → Prop) (asked: Bool) (n: Nat): Fits rule (() => keep asked n) :=
  Fits.ifElse (n kept => byComputing) (n kept => byComputing)

theorem written ∀ (rule: Nat → Prop) (asked: Bool) (n: Nat): FitsTimed rule (() => keepTimed asked n) :=
  FitsTimed.ifElse (n kept => byComputing) (n kept => byComputing)
