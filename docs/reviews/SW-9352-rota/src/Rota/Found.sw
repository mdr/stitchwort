-- If some rota keeps every rule, the plan comes to one.
namespace Rota.Found
import Rota (..)
import Rota.Adding (..)
import Rota.Answers (..)
import Rota.Plan (..)
import Rota.Planned (..)
import Rota.Proofs (..)
import Rota.Spec (..)
import Std (List, Nat)

theorem memPeopleOn ∀ (rota: Rota) (shift: Shift) (person: Person):
    person ∈ rota.peopleOn shift ↔ { shift, person } ∈ rota :=
  {
    forward = member =>
      let (duty, kept, same) := List.memMapElim _ _ _ member
      let (here, which) := List.memFilterElim _ _ kept
      let whole: duty = { shift, person } := rewrite <- which.read, <- same
      rewrite <- whole then here,
    backward = here =>
      let is: shift = shift := byComputing
      List.memMapIntro _ _ (List.memFilterIntro _ (duty => duty.shift == shift) here is) (.person)
  }

theorem shiftsOfDistinct ∀ (rota: Rota) (person: Person) (once: rota.Distinct): (rota.shiftsOf person).Distinct :=
  List.distinctMapOn _ _ (List.distinctFilter _ _ once) (one other oneIn otherIn same =>
    let (_, who) := List.memFilterElim _ _ oneIn
    let (_, whoToo) := List.memFilterElim _ _ otherIn
    match one, other with
      | { shift = a, person = b }, { shift = c, person = d } =>
        rewrite (same: a = c), (who.read: b = person), (whoToo.read: d = person))

theorem peopleOnDistinct ∀ (rota: Rota) (shift: Shift) (once: rota.Distinct): (rota.peopleOn shift).Distinct :=
  List.distinctMapOn _ _ (List.distinctFilter _ _ once) (one other oneIn otherIn same =>
    let (_, which) := List.memFilterElim _ _ oneIn
    let (_, whichToo) := List.memFilterElim _ _ otherIn
    match one, other with
      | { shift = a, person = b }, { shift = c, person = d } =>
        rewrite (same: b = d), (which.read: a = shift), (whichToo.read: c = shift))

-- Nothing stands against a duty of an allowed rota while only other duties of
-- that rota have been given out.
theorem freeWithin ∀ (problem: Problem) (target rota: Rota) (shift: Shift) (person: Person)
    (ok: Allowed problem target)
    (within: rota ⊆ target) (once: rota.Distinct)
    (isIn: { shift, person } ∈ target)
    (new: { shift, person } ∉ rota):
    Free problem.rules rota shift person :=
  let more: Rota := [{ shift, person }, ..rota]
  let same: more.shiftsOf person = [shift, ..rota.shiftsOf person] := shiftsOfSame { shift, person } rota
  let moreWithin: more ⊆ target := duty member =>
    match member with
      | Inl is => rewrite <- is then isIn
      | Inr before => within duty before
  let own: more.shiftsOf person ⊆ target.shiftsOf person := other member =>
    let (duty, here, facts) := (memShiftsOf more person other).forward member
    (memShiftsOf target person other).backward (duty, moreWithin duty here, facts)
  {
    skilled = ok.skilled _ isIn,
    present = ok.present _ isIn,
    new = on =>
      let (duty, here, who, which) := (memShiftsOf rota person shift).forward on
      let whole: duty = { shift, person } := rewrite <- who, <- which
      new (rewrite <- whole then here),
    enough =
      let distinct: (more.shiftsOf person).Distinct := shiftsOfDistinct more person (Both new once)
      let fewer := List.distinctLength _ _ distinct own
      let most := ok.notTooMany person
      (rewrite same at fewer then arithmetic),
    rested = other member differ =>
      let (duty, here, who, which) := (memShiftsOf rota person other).forward member
      (rewrite <- which then
        ok.rested { shift, person } isIn duty (within duty here) (rewrite who) (same =>
          differ (rewrite <- which, <- same))),
    nights = notTrue (yes =>
      let (first, _, all) := yes.read
      let (later, near, off) := ok.nights person first
      let night := (all.read (first + later) (List.memRangeOf _ _ _ (arithmetic, arithmetic))).read
      let (duty, here, facts) := (worksNightIff more person (first + later)).backward (rewrite same then night)
      off (duty, moreWithin duty here, facts)),
    apart = duty member overlap =>
      ok.apart { shift, person } isIn duty (within duty member) (same => new (rewrite same then member)) (
        overlap.right,
        overlap.left
      )
  }

theorem earliest ∀ (people wanted: List Person)
    (some: wanted ≠ [])
    (known: wanted ⊆ people):
    ∃ (person: Person) (later: List Person) => (person, later) ∈ withLater people
      ∧ person ∈ wanted
      ∧ (∀ (other ∈ wanted) => other ≠ person → other ∈ later) :=
  match people with
    | [] =>
      match wanted with
        | [] => (some byComputing).impossible
        | [one, .._] => (known one (Inl byComputing)).impossible
    | [first, ..rest] =>
      if isIn: first ∈ wanted then
        (
          first,
          rest,
          Inl byComputing,
          isIn,
          (other member differ =>
            match known other member with
              | Inl same => (differ (rewrite same)).impossible
              | Inr later => later)
        )
      else
        let (person, later, among, facts) := earliest rest wanted some (other member =>
          match known other member with
            | Inl same => (isIn (rewrite same then member)).impossible
            | Inr later => later)
        (person, later, Inr among, facts)

-- The plan can give the shift to `wanted`, whose duties are all the target's.
theorem teamFinds ∀ (problem: Problem) (target: Rota)
    (ok: Allowed problem target)
    (shift: Shift) (needs: Nat) (people wanted: List Person) (rota: Rota)
    (within: rota ⊆ target) (once: rota.Distinct)
    (known: wanted ⊆ people) (different: wanted.Distinct)
    (enough: wanted.length = needs)
    (new: ∀ (person ∈ wanted) => { shift, person } ∈ target ∧ { shift, person } ∉ rota):
    ∃ (result ∈ answers (() => problem.team shift needs people rota)) => result ⊆ target :=
  match needs with
    | 0 => (rota, Inl byComputing, within)
    | Succ less =>
      let some: wanted ≠ [] := none => (rewrite none at enough then cases)
      let (person, later, among, chosen, others) := earliest people wanted some known
      let (isIn, fresh) := new person chosen
      let clear := freeWithin problem target rota shift person ok within once isIn fresh
      let offered :=
        List.memFilterIntro _
          (choice => (problem.rules.objections rota shift choice.fst).isEmpty)
          among
          ((free problem.rules rota shift person).backward clear)
      let perm := List.permRemoveFirst wanted person chosen
      let (gone, still) := List.distinctPerm _ _ perm different
      let back: wanted.removeFirst person ⊆ wanted := other member => List.memPermElim _ _ perm other (Inr member)
      let (result, found, done) :=
        teamFinds problem target ok shift less later
          (wanted.removeFirst person)
          [{ shift, person }, ..rota]
          (duty member =>
            match member with
              | Inl is => rewrite <- is then isIn
              | Inr before => within duty before)
          (Both fresh once)
          (other member => others other (back other member) (same => (rewrite same at member then gone member)))
          still
          (let size := List.permLength _ _ perm; arithmetic)
          (other member =>
            let (isToo, notYet) := new other (back other member)
            (
              isToo,
              (match
                | Inl same => (let is: person = other := cases; (rewrite <- is at member then gone member))
                | Inr before => notYet before)
            ))
      (
        result,
        (rewrite teamStep problem shift less people rota then
          List.memFlatMap.backward ((person, later), offered, found)),
        done
      )

theorem fillFinds ∀ (problem: Problem) (target: Rota)
    (keeps: Keeps problem target)
    (shifts: List Shift) (rota: Rota)
    (allowed: Allowed problem rota)
    (within: rota ⊆ target)
    (real: shifts ⊆ problem.shifts) (once: shifts.Distinct)
    (empty: ∀ (shift ∈ shifts) => rota.peopleOn shift = []):
    ∃ (result: Rota) => result ∈ answers (() => problem.fill shifts rota) :=
  match shifts with
    | [] => (rota, Inl byComputing)
    | [shift, ..rest] =>
      let people := problem.people.sortOn (reluctance rota shift)
      let here := real shift (Inl byComputing)
      let (between, chosen, done) :=
        teamFinds problem target keeps.allowed shift shift.needs people
          (target.peopleOn shift)
          rota
          within
          allowed.once
          (person member =>
            (List.memSortOn _ _ _).backward (keeps.allowed.known _ ((memPeopleOn _ _ _).forward member)).right)
          (peopleOnDistinct _ _ keeps.allowed.once)
          (keeps.filled shift here)
          (person member =>
            (
              (memPeopleOn _ _ _).forward member,
              on =>
                let none := (memPeopleOn rota shift person).backward on
                rewrite empty shift (Inl byComputing) at none then cases
            ))
      let manned :=
        teamManned problem shift shift.needs people rota allowed here
          (who isIn => (List.memSortOn _ _ _).forward isIn)
          between
          chosen
      let (result, found) :=
        fillFinds problem target keeps rest between manned.allowed done
          (s isIn => real s (Inr isIn))
          once.right
          (other isIn =>
            rewrite manned.elsewhere other (same => once.left (rewrite <- same then isIn)) then empty other (Inr isIn))
      (result, (rewrite fillStep problem shift rest rota then List.memFlatMap.backward (between, chosen, found)))

theorem planFinds ∀ (problem: Problem) (once: problem.shifts.Distinct) (target: Rota)
    (keeps: Keeps problem target):
    answers (() => problem.plan) ≠ [] :=
  none =>
    let spare := shift => (problem.candidates shift).length - shift.needs
    let (result, found) :=
      fillFinds problem target keeps
        (problem.shifts.sortOn spare)
        []
        (allowedNone problem)
        (duty member => cases)
        (s isIn => (List.memSortOn _ _ _).forward isIn)
        (List.distinctPerm _ _ (List.sortOnPerm problem.shifts spare) once)
        (shift isIn => byComputing)
    let found: result ∈ answers (() => problem.plan) := found
    rewrite none at found then cases
