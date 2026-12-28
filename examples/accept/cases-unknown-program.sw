-- Proofs about any program: `cases` splits what the program does, and what is left of
-- it after each question. Those splits have no end for most programs, so `cases` looks
-- elsewhere early, but these proofs need several of them and are still found.
import Std (Bool, Nat)

ability Ask where
  ask: () → {Ask} Nat

--| Lets a program ask twice; its third question ends it.
def twice (prog: () → {Ask} Nat): Nat :=
  let run: Nat → Nat :=
    handle prog() with
      | return _ => _ => 0
      | ask _, k =>
        match
          | 0 => 0
          | Succ rest => k 1 rest
  run 2

theorem alwaysNought ∀ (prog: () → {Ask} Nat): twice prog = 0 := cases

type Way = { on: Bool, size: Nat }

def either (way: Way) (prog: () → {Ask} Nat): {Ask} Nat := match way with
  | { on = True, .. } => prog ()
  | _ => 0

-- Here the look inside finds a proof, by splitting `read 0`, which the kernel refuses:
-- `fitting read 0` is a proof about `read 0` as it is. So the proof is made without it.
type Fits (way: Way): Prop = | MkFits (small: way.size ≤ way.size + 1)

theorem fitting ∀ (read: Nat → Way) (n: Nat): Fits (read n) := MkFits arithmetic

theorem noughtInside ∀ (read: Nat → Way) (use: (way: Way) → Fits way → Nat → Nat) (prog: () → {Ask} Nat):
    use (read 0) (fitting read 0) (twice (() => either (read 0) prog)) = use (read 0) (fitting read 0) 0 :=
  cases

-- Here the look splits `read 0` and comes to a case that `t` closes by the theorem
-- itself, at no smaller argument, which can't be shown to terminate. The tries after it
-- never need `t`. The two after it are the same, each by the other.
theorem itself ∀ (use: Nat → Nat) (read: Nat → Way) (prog: () → {Ask} Nat):
    use (twice (() => either (read 0) prog)) = use 0 :=
  cases then itself use (_ => { on = True, size = 0 }) prog

theorem byOther ∀ (use: Nat → Nat) (read: Nat → Way) (prog: () → {Ask} Nat):
    use (twice (() => either (read 0) prog)) = use 0 :=
  cases then byOne use (_ => { on = True, size = 0 }) prog

theorem byOne ∀ (use: Nat → Nat) (read: Nat → Way) (prog: () → {Ask} Nat):
    use (twice (() => either (read 1) prog)) = use 0 :=
  cases then byOther use (_ => { on = True, size = 0 }) prog
