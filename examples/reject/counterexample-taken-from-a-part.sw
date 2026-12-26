-- expect-error: E-REFL
-- A parameter that is in a list known only in part, `x ∈ [a, ..f xs]`, or
-- that one part of a hypothesis says is in a computed list, `x ∈ f xs ∧ p x`,
-- is taken from that list, as from `x ∈ f xs` alone
-- (counterexample-taken-from-a-list.sw): these jobs are too large for one
-- made at random to be in the list (SW-8458). Nothing compares two `Tree`s, so
-- those are only ever taken.
import Std (Bool, List, Nat, Option)

type Job = { id: Nat, done: Bool, after: Nat, next: Nat }

def moved (jobs: List Job): List Job :=
  jobs.map (job => { id = job.id + 38, done = job.done, after = job.id + 37, next = job.next + 39 })

theorem partlyKnown ∀ (first: Job) (jobs: List Job) (job: Job) (h: job ∈ [first, ..moved jobs]): job = first :=
  byComputing

theorem allKnown ∀ (a b job: Job)
    (h: job ∈ [{ a | id = a.id + 38, next = b.id + 39 }, { b | id = b.id + 37, next = a.id + 39 }]):
    job.id = a.id + 38 :=
  byComputing

theorem insideAnd ∀ (jobs: List Job) (job: Job) (h: job ∈ moved jobs ∧ job.done = True): job.next = 39 := byComputing

theorem partlyKnownInsideAnd ∀ (first: Job) (jobs: List Job) (job: Job)
    (h: first.id < job.id ∧ job ∈ [first, ..moved jobs]):
    job.next = 39 :=
  byComputing

theorem twoInAnd ∀ (jobs: List Job) (one other: Job) (h: one ∈ moved jobs ∧ other ∈ moved jobs): one = other :=
  byComputing

type Tree = | Leaf (n: Nat) | Node (kids: Nat → Tree)

def Tree.size (tree: Tree): Nat := match tree with
  | Leaf n => n
  | Node _ => 0

def grown (n: Nat): Option Tree := Some (Leaf (n + 1))

theorem bothParts ∀ (n m: Nat) (one other: Tree)
    (h: grown n = Some one ∧ grown m = Some other):
    one.size = other.size :=
  byComputing

theorem eitherPart ∀ (n m: Nat) (tree: Tree) (h: grown n = Some tree ∨ grown m = Some tree): tree.size = n + 1 :=
  byComputing
