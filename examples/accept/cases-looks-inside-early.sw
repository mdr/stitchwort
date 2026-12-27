-- What a request's handler answers is decided by a field of the row it read, which
-- the first try of `cases` doesn't split under the call it is in: it takes the call
-- apart as data, and then what is left of the program, again and again. At the
-- second such split it stops, and looks inside the call.
-- (docs/syntax.md, "cases".)
import Std (Fail, Http, List, Nat, Option, Sql, Text, Throw)
import Std.Http (ApiError, Status)

@[sql]
type Place = { id: Nat, pay: Option Text }

type Course = { places: List Place }

def Places.table: Sql.Table Course Place := Sql.table .places (key := .id)

def shown (id: Nat): {Sql Course, Fail, Throw ApiError} Text :=
  match (Places.table.all |> .whereIs .id id).first.fetch with
    | Some { pay = Some pay, .. } => pay
    | _ => Http.refuse Status.notFound "no_address" "that place has no address to pay at"

theorem shownReads ∀ (id: Nat): Sql.OnlyReads (() => shown id) := rule => cases
