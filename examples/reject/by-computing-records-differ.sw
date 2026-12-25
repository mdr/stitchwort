-- expect-error: E-REFL
-- `byComputing` on two records that differ says first in which field, with
-- the two values, and shows the records whole only where they are short. A
-- field inside a list, a tuple or an `Option` is named by its path (SW-8457).
import Std (Bool, Float, List, Nat, Option, Text)

type Clock = { hour: Nat, minute: Nat }

type Job = { id: Nat, owner: Text, done: Bool, notes: List Text, at: Clock }

type Shop = { jobs: List Job, last: Option Job, till: (Nat, Clock), nextJob: Nat, closed: Bool }

def job (id: Nat): Job := { id, owner = "Ada Lovelace", done = False, notes = ["bring a ladder", "ring first"], at = { hour = 9, minute = 0 } }

def before: Shop := { jobs = [job 1, job 2, job 3], last = Some (job 3), till = (5, { hour = 9, minute = 0 }), nextJob = 4, closed = False }

def finish (id: Nat) (shop: Shop): Shop :=
  { shop | jobs = shop.jobs.map (j => if j.id == id then { j | done = True } else j) }

theorem oneField: finish 2 before = { finish 2 before | nextJob = 5 } := byComputing

-- Written whole, and in one element of a list.
theorem writtenOut:
    finish 2 before = { jobs = [job 1, job 2, job 3], last = Some (job 3), till = (5, { hour = 9, minute = 0 }), nextJob = 4, closed = False } :=
  byComputing

theorem inList (n: Nat): [job 1, job n, job 3] = [job 1, { job n | at = { hour = 9, minute = 30 } }, job 3] := byComputing

theorem shorter: finish 2 before = { finish 2 before | jobs = [job 1, { job 2 | done = True }] } := byComputing

theorem inOption: before = { before | last = Some { job 3 | at = { hour = 10, minute = 0 } } } := byComputing

theorem several:
    before = { before | till = (6, { hour = 9, minute = 5 }), nextJob = 7, closed = True } :=
  byComputing

theorem open ∀ (shop: Shop): { shop | nextJob = 5 } = { shop | nextJob = 6 } := byComputing

-- Short ones are shown.
theorem small: ({ hour = 1, minute = 2 }: Clock) = { hour = 1, minute = 3 } := byComputing

-- No record: as before.
theorem numbers: [1, 2, 3] = [1, 2, 4] := byComputing

theorem option: Some 3 = Some 4 := byComputing

-- A number whose own record no message shows, and one in a record.
theorem float: (0.1 + 0.2: Float) = 0.3 := byComputing

type Reading = { at: Clock, celsius: Float }

theorem inside (clock: Clock): ({ at = clock, celsius = 0.5 }: Reading) = { at = clock, celsius = 1.5 } := byComputing
