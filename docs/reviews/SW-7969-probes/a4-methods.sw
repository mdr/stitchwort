-- (a) Defaults on methods given a total row: by dot, through a pipe, by name, with the default given.
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def refuse(): {Fail} Nat := Fail.fail "no job"

type Box = { n: Nat }

def Box.bump (box: Box) (f: () → {Fail | e} Nat) (by: Nat := 1): {e} Box := { n = box.n + runJob (MkJob f) + by }

def Box.grow (box: Box) (times: Nat) (f: () → {Fail | e} Nat) (by: Nat := 1): {e} Box := match times with
  | 0 => box
  | Succ k => (box.bump f (by := by)).grow k f

def piped (box: Box): Nat := (box |> .bump seven |> .grow 2 refuse (by := 3)).n

def dotted (box: Box): Nat := (box.bump seven).n + (box.bump refuse (by := 5)).n + (Box.bump box seven).n

test "piped" := piped { n = 0 } == 12
test "dotted" := dotted { n = 1 } == 9 + 6 + 9

def main(): {IO} () := IO.print "${piped { n = 0 }} ${dotted { n = 1 }}"
