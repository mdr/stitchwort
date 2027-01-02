-- Every rota that the plan comes to keeps every rule, whichever way its choices go.
namespace Rota.Planned
import Rota (..)
import Rota.Adding (..)
import Rota.Answers (..)
import Rota.Plan (..)
import Rota.Proofs (..)
import Rota.Spec (..)
import Std (List, Nat, Pair)

theorem peopleOnSame ∀ (shift: Shift) (person: Person) (rota: Rota):
    Rota.peopleOn [{ shift, person }, ..rota] shift = [person, ..rota.peopleOn shift] :=
  let is: shift = shift := byComputing
  let same: (shift == shift) = True := is
  rewrite same

theorem peopleOnOther ∀ (shift other: Shift) (person: Person) (rota: Rota)
    (differ: other ≠ shift):
    Rota.peopleOn [{ shift, person }, ..rota] other = rota.peopleOn other :=
  let no: (shift == other) = False := same => differ (rewrite same)
  rewrite no

-- `result` is `rota` with `needs` more people on the shift.
type Manned (problem: Problem) (shift: Shift) (needs: Nat) (rota result: Rota): Prop = {
  allowed: Allowed problem result,
  here: (result.peopleOn shift).length = (rota.peopleOn shift).length + needs,
  elsewhere: ∀ (other: Shift) => other ≠ shift → result.peopleOn other = rota.peopleOn other
}

theorem memWithLater ∀ (people later: List a) (person: a)
    (member: (person, later) ∈ withLater people):
    person ∈ people ∧ later ⊆ people :=
  match people with
    | [x, ..rest] =>
      match member with
        | Inl is =>
          let first: x = person := Pair.mkInjectiveFst is
          let others: rest = later := Pair.mkInjectiveSnd is
          Both (Inl (rewrite first)) (y m => Inr (rewrite others then m))
        | Inr further =>
          let (one, others) := memWithLater rest later person further
          (Inr one, (y m => Inr (others y m)))

def Problem.willing (problem: Problem) (shift: Shift) (people: List Person) (rota: Rota): List (Person, List Person) :=
  withLater people |> .filter ((person, _) => (problem.rules.objections rota shift person).isEmpty)

theorem teamStep ∀ (problem: Problem) (shift: Shift) (needs: Nat) (people: List Person) (rota: Rota):
    answers (() => problem.team shift (Succ needs) people rota)
      = (problem.willing shift people rota).flatMap ((person, later) =>
        answers (() => problem.team shift needs later [{ shift, person }, ..rota])) :=
  match found: problem.willing shift people rota with
    | [] => byComputing
    | [first, ..others] => answersPick [first, ..others] (choice =>
      problem.team shift needs choice.snd [{ shift, person = choice.fst }, ..rota])

theorem fillStep ∀ (problem: Problem) (shift: Shift) (rest: List Shift) (rota: Rota):
    answers (() => problem.fill [shift, ..rest] rota)
      = (answers (() => problem.team shift shift.needs (problem.people.sortOn (reluctance rota shift)) rota))
        |> .flatMap (rota => answers (() => problem.fill rest rota)) :=
  answersBind _ (problem.fill rest)

theorem teamManned ∀ (problem: Problem) (shift: Shift) (needs: Nat) (people: List Person) (rota: Rota)
    (allowed: Allowed problem rota)
    (real: shift ∈ problem.shifts)
    (known: people ⊆ problem.people) (result: Rota)
    (found: result ∈ answers (() => problem.team shift needs people rota)):
    Manned problem shift needs rota result :=
  match needs with
    | 0 =>
      match found with
        | Inl same => rewrite <- same then { allowed, here = arithmetic, elsewhere = other differ => byComputing }
        | Inr none => cases
    | Succ less =>
      rewrite teamStep problem shift less people rota at found then
        let ((person, later), chosen, inside) := List.memFlatMap.forward found
        let (offered, fine) := List.memFilterElim _ _ chosen
        let (here, others) := memWithLater people later person offered
        let free := (free problem.rules rota shift person).forward fine
        let rest :=
          teamManned problem shift less later
            [{ shift, person }, ..rota]
            (allowedMore problem rota shift person allowed real (known person here) free)
            real
            (who isLater => known who (others who isLater))
            result
            inside
        {
          allowed = rest.allowed,
          here =
            let one := rest.here
            rewrite peopleOnSame shift person rota at one then arithmetic,
          elsewhere = other differ =>
            rewrite rest.elsewhere other differ then peopleOnOther shift other person rota differ
        }

-- Every rota the plan can come to from here: each of the shifts has its people.
theorem fillManned ∀ (problem: Problem) (shifts: List Shift) (rota: Rota)
    (allowed: Allowed problem rota)
    (real: shifts ⊆ problem.shifts)
    (once: shifts.Distinct) (result: Rota)
    (found: result ∈ answers (() => problem.fill shifts rota)):
    Allowed problem result
      ∧ (∀ (shift ∈ shifts) => (result.peopleOn shift).length = (rota.peopleOn shift).length + shift.needs)
      ∧ (∀ (shift: Shift) => shift ∉ shifts → result.peopleOn shift = rota.peopleOn shift) :=
  match shifts with
    | [] =>
      match found with
        | Inl same => rewrite <- same then (allowed, (shift isIn => cases), (shift _ => byComputing))
        | Inr none => cases
    | [first, ..rest] =>
      rewrite fillStep problem first rest rota at found then
        let (between, chosen, inside) := List.memFlatMap.forward found
        let manned :=
          teamManned problem first first.needs
            (problem.people.sortOn (reluctance rota first))
            rota
            allowed
            (real first (Inl byComputing))
            (who isIn => (List.memSortOn _ _ _).forward isIn)
            between
            chosen
        let (done, filled, left) :=
          fillManned problem rest between manned.allowed (s isIn => real s (Inr isIn)) once.right result inside
        (
          done,
          (shift isIn =>
            match isIn with
              | Inl same => rewrite <- same then (rewrite left first once.left then manned.here)
              | Inr later =>
                let other: shift ≠ first := same => once.left (rewrite <- same then later)
                rewrite filled shift later, manned.elsewhere shift other),
          (shift none =>
            rewrite left shift (isIn => none (Inr isIn)) then
              manned.elsewhere shift (same => none (Inl (rewrite same))))
        )

-- Every rota the plan can come to keeps every rule.
theorem planKeeps ∀ (problem: Problem) (once: problem.shifts.Distinct) (rota: Rota)
    (found: rota ∈ answers (() => problem.plan)):
    Keeps problem rota :=
  let spare := shift => (problem.candidates shift).length - shift.needs
  let (allowed, filled, _) :=
    fillManned problem
      (problem.shifts.sortOn spare)
      []
      (allowedNone problem)
      (s isIn => (List.memSortOn _ _ _).forward isIn)
      (List.distinctPerm _ _ (List.sortOnPerm problem.shifts spare) once)
      rota
      found
  { allowed, filled = shift isIn => filled shift ((List.memSortOn _ _ _).backward isIn) }
