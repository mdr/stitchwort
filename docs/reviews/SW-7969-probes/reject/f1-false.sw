-- expect-error: E-REFL
-- False statements about what the fixes newly accept: each must be refused.
import Std (Fail, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

type Box = { n: Nat }

def alone (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 2): {e} Nat := match n with
  | 0 => runJob (MkJob f) + start
  | Succ k => alone k f + 1

def Box.bump (box: Box) (by: Nat := 1): {Fail} Box := if by == 0 then Fail.fail "no bump" else { n = box.n + by }

def bumped (box: Box): Nat := Fail.orElse 0 (() => (let { n } := box.bump; n))

theorem defaultIgnored: alone 2 seven = 9 := byComputing

theorem defaultWrong: alone 0 seven = alone 0 seven (start := 3) := byComputing

theorem bumpedWrong: bumped { n = 1 } = 1 := byComputing

theorem right: alone 2 seven = 11 ∧ alone 0 seven (start := 3) = 10 ∧ bumped { n = 1 } = 2 :=
  Both byComputing (Both byComputing byComputing)
