--| Who is asking, and what they may do.
namespace Billing.Access

import Billing.Model (Agency, Member, Role, Staff)
import Billing.Model.Role (Admin, Editor, Reader)
import Std (Bool, Bytes, Crypto, Entropy, Fail, Http, Json, List, Nat, Option, Result, Secret, Sql, Text, Throw)
import Std.Http (ApiError, Request, Response, Status)
import Std.Sql.Clash (Taken)

def memberBy (token: Secret): Sql.Query Agency Member :=
  Staff.table.all |> .whereIs .tokenHash (Crypto.sha256Hex token.reveal)

--| Answers with `handler` for a caller whose token is somebody's and whose
--| role `allowed` is true of: 401 without one, 403 for another role. The
--| look-up and the handler are one transaction.
def asked (allowed: Role → Bool) (request: Request) (handler: () → {Sql Agency, Fail, Throw ApiError} Response):
    {Sql Agency, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    let Some token := request.bearer else Throw.throw request.notSignedIn
    let Some member := (memberBy token).first.fetch else Throw.throw request.notSignedIn
    if !(allowed member.role) then Http.refuse Status.forbidden "not_allowed" "your role may not do this"
    handler ())

def reading (request: Request) (handler: () → {Sql Agency, Fail, Throw ApiError} Response):
    {Sql Agency, Fail, Throw ApiError} Response :=
  asked (_ => True) request handler

def writing (request: Request) (handler: () → {Sql Agency, Fail, Throw ApiError} Response):
    {Sql Agency, Fail, Throw ApiError} Response :=
  asked (role => role != Reader) request handler

def hiring (request: Request) (handler: () → {Sql Agency, Fail, Throw ApiError} Response):
    {Sql Agency, Fail, Throw ApiError} Response :=
  asked (role => role == Admin) request handler

def newToken (): {Entropy, Fail} Text := Crypto.hex ((Entropy.bytes 32).orFail "the system gives no random bytes")

@[json]
type NewMember = { name: Text, role: Role }

@[json]
type Hired = { @[json.digits] id: Nat, token: Text }

def newMember (name: Text) (role: Role) (tokenHash: Text): Sql.Add Agency :=
  Staff.table.add (id => { id, name, role, tokenHash })

--| Takes somebody on. The answer is the only time the token is shown.
def hired (token tokenHash: Text) (new: NewMember) (): {Sql Agency, Fail, Throw ApiError} Response :=
  match (newMember new.name new.role tokenHash).save with
    | Ok id => Http.created ({ id, token }: Hired)
    | Err _ => Http.refuse Status.conflict "not_hired" "they could not be added"
