-- expect-error: E-REFL
-- What follows a statement's `let` is a `Bool` where it can be one, so the
-- `=`s are tests. The note says so, and how to state the equations, as
-- `finishStates` does.
namespace Probe

type Job = { id: Nat, owner: Text }

def finish (id: Nat): Job := { id, owner = "ada" }

theorem finishLeaves (id: Nat):
    let job := finish id
    (job.id = id) ∧ (job.owner = "ada") :=
  Both byComputing byComputing

theorem finishStates (id: Nat):
    (let job := finish id; (job.id = id) ∧ (job.owner = "ada"): Prop) :=
  Both byComputing byComputing

theorem finishPair (id: Nat):
    let (job, next) := (finish id, id + 1)
    (job.id = id) ∧ (next = id + 1) :=
  Both byComputing byComputing
