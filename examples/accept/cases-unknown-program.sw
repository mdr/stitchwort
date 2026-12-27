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
