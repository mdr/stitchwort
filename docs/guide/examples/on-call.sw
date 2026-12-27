-- Chapter 15: a hospital where a doctor may go off call only if another stays
-- on. That somebody is on call is proved for any number of requests at once.
-- The same handler without its transaction is the textbook case of write
-- skew: two doctors go off at one moment, and nobody is left.
import Std (Bool, Fail, Http, List, Nat, Option, Result, Sql, Text, Throw, Void)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Get, Post)
import Std.Sql.Turn (Arrives, GoesOn)
import Std.Sql.Way (Kept)

-- begin tables
@[sql]
type Doctor = { id: Nat, name: Text, oncall: Bool }

type Hospital = { doctors: List Doctor }

def Doctors.table: Sql.Table Hospital Doctor := Sql.table .doctors (key := .id)
-- end tables

-- begin handlers
def doctorById (id: Nat): Sql.Query Hospital Doctor := Doctors.table.all |> .whereIs .id id

def onCall: Sql.Query Hospital Doctor := Doctors.table.all |> .whereIs .oncall True

def howMany: Sql.One Hospital Nat := onCall.total Sql.count

def goOff (id: Nat): Sql.Write Hospital := Doctors.table.set [Sql.to .oncall False] .id (Sql.is id)
def goOn (id: Nat): Sql.Write Hospital := Doctors.table.setExisting [Sql.to .oncall True] .id (Sql.is id)

--| Takes a doctor off call, unless nobody else is on.
def leaving (id: Nat): {Sql Hospital, Fail, Throw ApiError} Response :=
  let Some doctor := (doctorById id).first.fetch
    else Http.refuse Status.notFound "no_such_doctor" "no doctor has that number"
  if !doctor.oncall then Http.noContent
  else if howMany.fetch < 2 then Http.refuse Status.conflict "last_on_call" "nobody else is on call"
  else
    match (goOff id).save with
      | Ok _ => Http.noContent
      | Err _ => Http.refuse Status.conflict "not_changed" "the doctor could not go off call"

def wentOff (id: Nat): {Sql Hospital, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() => leaving id)

def wentOn (id: Nat): {Sql Hospital, Fail, Throw ApiError} Response := match (goOn id).save with
  | Ok _ => Http.noContent
  | Err _ => Http.refuse Status.notFound "no_such_doctor" "no doctor has that number"

def listed: {Sql Hospital, Fail} Response := Http.ok ((onCall.orderBy .id).fetch.map .name)

def Paths.doctor: Path Nat := Path.from "doctors" |> .hole (Hole.nat "id")
def Paths.off: Path Nat := Paths.doctor |> .at "off"
def Paths.on: Path Nat := Paths.doctor |> .at "on"

def respond (request: Request): {Throw ApiError, Fail, Sql Hospital} Response :=
  Http.Routes.respond
    [
      Route.on Post Paths.off wentOff,
      Route.on Post Paths.on wentOn,
      Route.fixed Get (Path.from "on-call") (() => listed)
    ]
    request
-- end handlers

--| Alice and Bob are on call, and Carol is not.
def tonight: Hospital := {
  doctors = [
    { id = 1, name = "Alice", oncall = True },
    { id = 2, name = "Bob", oncall = True },
    { id = 3, name = "Carol", oncall = False }
  ]
}

def off (id: Nat): {Fail} Request := Http.Test.to Post Paths.off id
def on (id: Nat): {Fail} Request := Http.Test.to Post Paths.on id

--| What the service answers to `requests` in turn.
def answers (requests: List Request): List (Nat, Text) :=
  (Sql.onModel tonight Kept (() =>
    requests.map (request =>
      let response := Http.answer respond request
      (response.status.code, response.body.toText.getOr "")))).snd

test "the last doctor can't go off until another is on" :=
  (answers [off 1, off 2, on 3, off 2, Http.Test.get "/on-call"]).map .fst == [204, 409, 204, 204, 200]
    ∧ (answers [off 1, on 3, Http.Test.get "/on-call"]).drop 2 == [(200, "[\"Bob\",\"Carol\"]")]

test "going off twice is going off once, and nobody has number 9" :=
  (answers [off 3, off 1, off 1, off 9, on 9]).map .fst == [204, 204, 204, 404, 404]

-- begin at-once
def served (request: Request): () → {Sql Hospital} Nat := () => (Http.answer respond request).status.code

test "both go off at one moment: in every order one of them is refused" :=
  (Sql.everyOrder served tonight [off 1, off 2]).all (after => (after.answered.map .answer).sort == [204, 409])
-- end at-once

-- begin rule
--| Somebody is on call; and no two doctors have one number.
type Covered (hospital: Hospital): Prop = {
  somebody: ∃ (doctor ∈ hospital.doctors) => doctor.oncall = True,
  keyed: Doctors.table.Keyed hospital
}
-- end rule

-- begin writes-keep
--| 1 for a doctor who is on call, so that a sum over the doctors counts them.
def counts (doctor: Doctor): Nat := if doctor.oncall then 1 else 0

--| The database's count is that sum.
theorem howManyIs ∀ (hospital: Hospital): howMany.value hospital = hospital.doctors.sumBy counts :=
  Doctors.table.all.countWhere ((Sql.is True).on .oncall) .oncall hospital (doctor => cases)

--| A count that isn't 0 has counted somebody.
theorem somebodyCounted ∀ (doctors: List Doctor)
    (some: doctors.sumBy counts > 0):
    ∃ (doctor ∈ doctors) => doctor.oncall = True :=
  match found: doctors.any .oncall with
    | True => (List.anyReads doctors .oncall).forward found
    | False =>
      let none := List.sumByZeroIntro doctors counts (doctor there =>
        rewrite (List.anyReadsFalse doctors .oncall).forward found doctor there)
      arithmetic

--| Where two were on call, one of them going off leaves one.
theorem goOffCovered ∀ (hospital after: Hospital) (doctor: Doctor)
    (before: Covered hospital)
    (there: doctor ∈ hospital.doctors)
    (two: (howMany.value hospital < 2) = False)
    (done: (goOff doctor.id).apply hospital = Ok after):
    Covered after :=
  let changed := Doctors.table.setSum .id counts before.keyed there byComputing byComputing done
  let once: counts doctor ≤ 1 := cases
  { somebody = somebodyCounted after.doctors (arithmetic [howManyIs hospital]), keyed = Sql.Table.setKeyed done }

--| A doctor going on call leaves everybody else as they were.
theorem goOnCovered ∀ (hospital after: Hospital) (id: Nat)
    (before: Covered hospital)
    (done: (goOn id).apply hospital = Ok after):
    Covered after :=
  let (doctor, there, isOn) := before.somebody
  let mark := (each: Doctor) => if ((Sql.is id).on .id).holds each then { each | oncall = True } else each
  let stillOn: (mark doctor).oncall = True := match ((Sql.is id).on .id).holds doctor with
    | True => byComputing
    | False => isOn
  {
    somebody = rewrite (goOn id).savedIs hospital after done then
      (mark doctor, List.memMap _ doctor there mark, stillOn),
    keyed = Sql.Table.setExistingKeyed done
  }
-- end writes-keep

-- begin handlers-keep
--| The doctor that `doctorById` finds is one of the hospital's, with that number.
theorem doctorFound ∀ (hospital: Hospital) (way: Sql.Way) (id: Nat) (doctor: Doctor)
    (found: (doctorById id).first.means way hospital = Some doctor):
    doctor ∈ hospital.doctors ∧ doctor.id = id :=
  Doctors.table.all.firstWhereIs .id id way hospital doctor found

--| Going off call keeps somebody on, whatever others do meanwhile.
theorem wentOffKeeps ∀ (hospital: Hospital) (way: Sql.Way) (id: Nat)
    (before: Covered hospital):
    Sql.keeps (hospital => Covered hospital) hospital way (Sql.outcome (() => wentOff id)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match found: (doctorById id).first.means way hospital with
      | None => before
      | Some doctor =>
        match doctor.oncall with
          | False => before
          | True =>
            match two: howMany.value hospital < 2 with
              | True => before
              | False =>
                match saved: (goOff id).apply hospital with
                  | Err _ => before
                  | Ok after =>
                    let (there, its) := doctorFound hospital way id doctor found
                    goOffCovered hospital after doctor before there two (rewrite its then saved)

theorem wentOnKeeps ∀ (hospital: Hospital) (way: Sql.Way) (id: Nat)
    (before: Covered hospital):
    Sql.keeps (hospital => Covered hospital) hospital way (Sql.outcome (() => wentOn id)) :=
  match saved: (goOn id).apply hospital with
    | Err _ => before
    | Ok after => goOnCovered hospital after id before saved
-- end handlers-keep

-- begin service
theorem everyRequestKeeps ∀ (hospital: Hospital) (way: Sql.Way) (request: Request)
    (before: Covered hospital):
    Sql.keeps (hospital => Covered hospital) hospital way (Sql.outcome (() => respond request)) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps (hospital => Covered hospital) hospital way (Sql.outcome (() => answer ())))
    (error => before)
    (
      Route.handles (id => wentOffKeeps hospital way id before),
      Route.handles (id => wentOnKeeps hospital way id before),
      Route.fixedHandles before,
      ()
    )

--| However many requests come, and however what they do to the database falls
--| between one another, somebody is on call after every step.
theorem alwaysCovered ∀ (hospital: Hospital) (turns: List (Sql.Turn Request))
    (before: Covered hospital):
    ∃ (doctor ∈ (Sql.mixed (request => Sql.outcome (() => respond request)) hospital turns).now.doctors) =>
      doctor.oncall = True :=
  Sql.everyMixtureKeeps
    (hospital => Covered hospital) _
    hospital
    turns
    (request way now => everyRequestKeeps now way request)
    before
    |> .somebody

--| There is such a hospital: tonight's.
theorem tonightCovered: Covered tonight := { somebody = (_, Inl byComputing, byComputing), keyed = byComputing }
-- end service

-- begin skew
--| Alice and Bob ask at one moment, and there is no transaction round what
--| `leaving` does: each looks, each counts two, and each goes off.
def skew: List (Sql.Turn Nat) := [
  Arrives 1 Kept,
  Arrives 2 Kept,
  GoesOn 0, -- Alice is on call
  GoesOn 1, -- Bob is on call
  GoesOn 0, -- for Alice, two are on call
  GoesOn 1, -- for Bob, two are on call
  GoesOn 0, -- Alice goes off
  GoesOn 0 -- Bob goes off: his is the one request left
]

def skewed: Sql.Mixture Nat Hospital (Result (Result Response ApiError) Text) :=
  Sql.mixed (id => Sql.outcome (() => leaving id)) tonight skew

test "without the transaction both go off, and nobody is on call" :=
  skewed.now.doctors.filter .oncall == []
    ∧ skewed.answered.map .answer == [Ok (Ok Http.noContent), Ok (Ok Http.noContent)]
-- end skew

--| So `leaving` by itself doesn't keep the rule.
theorem leavingDoesNot: ¬(∀ (hospital: Hospital) (way: Sql.Way) (id: Nat) => Covered hospital
      → Sql.keeps (hospital => Covered hospital) hospital way (Sql.outcome (() => leaving id))) :=
  claimed =>
    let kept: Covered skewed.now :=
      Sql.everyMixtureKeeps
        (hospital => Covered hospital) _
        tonight
        skew
        (id way now => claimed now way id)
        tonightCovered
    Void.impossible (Bool.falseNotTrue ((List.anyReads skewed.now.doctors .oncall).backward kept.somebody))
