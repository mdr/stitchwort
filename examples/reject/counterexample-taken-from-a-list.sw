-- expect-error: E-REFL
-- A parameter that a hypothesis says is in a computed list, `x ∈ f xs`, is
-- taken from the list, not made and looked for there: a whole element, a
-- part of one, one of a list computed from a parameter taken before, and one
-- after the first (SW-8424).
import Std (Bool, List, Nat, Option)

type Job = { id: Nat, done: Bool, after: Nat }

def waitingFor (id: Nat) (jobs: List Job): List Job := jobs.filter (job => job.id == id)

theorem element ∀ (jobs: List Job) (id: Nat) (job: Job) (h: job ∈ waitingFor id jobs): job.after = id := byComputing

def large (xs: List Nat): List (Option Nat) := xs.map (x => Some (x + 700))

theorem partOfAnElement ∀ (xs: List Nat) (n: Nat) (h: Some n ∈ large xs): n = 700 := byComputing

def upTo (n: Nat): List Nat := List.range 900 (900 + n)

theorem twoInTurn ∀ (n m k: Nat) (h: m ∈ upTo n) (i: k ∈ upTo (m - 899)): k = 900 := byComputing

def longOnly (xs: List Nat): List Nat := match xs with
  | [_, y, z] => [y + 500, z + 501]
  | _ => []

theorem laterElement ∀ (xs: List Nat) (n: Nat) (h: n ∈ longOnly xs): n = 500 := byComputing
