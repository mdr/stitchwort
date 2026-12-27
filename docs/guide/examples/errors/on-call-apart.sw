import Std (Fail, Http, List, Nat, Option, Result, Sql, Text, Throw)
import Std.Http (ApiError, Response, Status)

@[sql]
type Doctor = { id: Nat, name: Text, oncall: Bool }

type Hospital = { doctors: List Doctor }

def Doctors.table: Sql.Table Hospital Doctor := Sql.table .doctors (key := .id)

def doctorById (id: Nat): Sql.Query Hospital Doctor := Doctors.table.all |> .whereIs .id id

def onCall: Sql.Query Hospital Doctor := Doctors.table.all |> .whereIs .oncall True

def howMany: Sql.One Hospital Nat := onCall.total Sql.count

def goOff (id: Nat): Sql.Write Hospital := Doctors.table.set [Sql.to .oncall False] .id (Sql.is id)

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
