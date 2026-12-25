-- expect-error: E-TYPE-MISMATCH
-- Two sides that name the functions which make two records: the message
-- says in which fields the records differ, and how. Not where the message
-- shows the records, or two calls of one function (SW-8425).
import Std (Bool, List, Nat, Option, Text)

type Clock = { hour: Nat, minute: Nat }

type Job = { id: Nat, done: Bool, after: Nat, at: Clock }

def newJob (after: Nat) (other: Job): Job := { id = other.id + 1, done = False, after, at = { hour = 9, minute = 0 } }

def meant (other: Job): Job := { id = other.id + 1, done = False, after = other.id, at = { hour = 9, minute = 0 } }

def later (other: Job): Job := { id = other.id, done = True, after = other.id + 2, at = { hour = 9, minute = 30 } }

-- A function by its name, and a lambda.
theorem oneField ∀ (after: Nat) (jobs: List Job)
    (kept: (jobs.map (newJob after)).length = 3):
    (jobs.map (other => meant other)).length = 3 :=
  kept

def halfPast (other: Job): Job := { meant other | at = { hour = 9, minute = 30 } }

-- A field of a field.
theorem inside ∀ (p: Job → Prop) (job: Job) (holds: p (halfPast job)): p (meant job) := holds

-- Several fields.
theorem several ∀ (p: Job → Prop) (job: Job) (holds: p (later job)): p (meant job) := holds

-- One function, two arguments: the message says so already.
theorem sameFunction ∀ (p: Job → Prop) (job: Job) (holds: p (newJob 1 job)): p (newJob 2 job) := holds

-- Records written out: nothing to unfold.
theorem written ∀ (p: Clock → Prop) (n: Nat) (holds: p { hour = n, minute = 0 }): p { hour = 1, minute = 0 } := holds
