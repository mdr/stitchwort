namespace Book.Tests

import Std (Clock, Crypto, Date, Entropy, Http, Instant, Json, List, Nat, Option, Pair, Result, SafeNat, Sql, Text)
import Std.Http (ApiError, Request, Response)
import Std.Http.Method (Delete, Get, Patch, Post)
import Std.Sql.Way (Kept, Reversed)
import Book.Data (..)
import Book.Service (respond)
import Book.Wire (..)

def morning: Instant := Instant.at (Date.of 2026 12 25) 9 0 0
def noon: Instant := Instant.at (Date.of 2026 12 25) 12 0 0

def contact (id team: Nat) (name: Text) (email: Option Text) (changed: Instant): Contact :=
  { id, team, name, folded = fold name, email, phone = None, note = "", made = morning, changed, version = 1 }

--| Ada owns team 1 and reads team 2, which is Bob's.
def db: Db := {
  people = [
    { id = 1, name = "Ada", token = Crypto.sha256Hex "ada" },
    { id = 2, name = "Bob", token = Crypto.sha256Hex "bob" }
  ],
  teams = [{ id = 1, name = "Tools" }, { id = 2, name = "Boats" }],
  members = [
    { id = 1, team = 1, person = 1, role = Owner },
    { id = 2, team = 2, person = 2, role = Owner },
    { id = 3, team = 2, person = 1, role = Reader }
  ],
  contacts = [
    contact 1 1 "Zoe" (Some "zoe@x.org") morning,
    contact 2 1 "adam" None noon,
    contact 3 1 "Bea" (Some "bea@x.org") morning,
    contact 4 2 "Cy" None morning
  ],
  addresses = [
    { id = 1, contact = 1, label = "home", street = "1 Low St", city = "Leith", postcode = None, country = "UK" }
  ]
}

def ada (request: Request): Request := request.withHeader "authorization" "Bearer ada"
def bob (request: Request): Request := request.withHeader "authorization" "Bearer bob"

def get (target: Text) [auto served: Http.Target.served target = True]: Request := Http.Test.get target
def send (method: Http.Method) (target body: Text) [auto served: Http.Target.served target = True]: Request :=
  Http.Test.request method target body.utf8

--| The answers to the requests in turn, at noon, and the database afterwards.
def servedAs (way: Sql.Way) (requests: List Request): (Db, List (Nat, Text)) := Sql.onModel db way (() =>
  Clock.fixed noon (() =>
    Entropy.predictable 0 (() =>
      requests.map (request =>
        let response := Http.answer respond request
        (response.status.code, response.body.toText.getOrElse "")))))

def served (requests: List Request): (Db, List (Nat, Text)) := servedAs Kept requests

def statuses (requests: List Request): List Nat := (served requests).snd.map .fst

--| The names on a page, and the address of the next.
def page (request: Request): (List Text, Option Text) := match (servedAs Reversed [request]).snd with
  | [(_, body)] =>
    match (Json.decodeText body: Result Page Json.Error) with
      | Ok page => (page.contacts.map .name, page.next)
      | Err error => ([error.message], None)
  | _ => ([], None)

test "who may do what" :=
  statuses [
    get "/contacts/1",
    ada (get "/contacts/1"),
    bob (get "/contacts/1"),
    ada (get "/contacts/99"),
    ada (send Patch "/contacts/4" "{\"version\":1,\"name\":\"X\"}"),
    ada (send Delete "/contacts/4" ""),
    bob (get "/teams/1/contacts"),
    bob (send Post "/teams/1/members" "{\"person\":2,\"role\":\"owner\"}"),
    ada (send Post "/teams/2/members" "{\"person\":2,\"role\":\"owner\"}"),
    ada (get "/health")
  ]
    == [401, 200, 404, 404, 403, 403, 404, 404, 403, 200]

test "a person signs up, makes a team and lets somebody in" :=
  let (after, answers) := served [
    send Post "/people" "{\"name\":\"Cat\"}",
    ada (send Post "/teams" "{\"name\":\"New\"}"),
    ada (send Post "/teams/1/members" "{\"person\":2,\"role\":\"editor\"}"),
    ada (send Post "/teams/1/members" "{\"person\":2,\"role\":\"editor\"}"),
    ada (send Post "/teams/1/members" "{\"person\":77,\"role\":\"editor\"}")
  ]
  answers.map .fst == [201, 201, 204, 409, 422] ∧ after.members.length == 5 ∧ after.people.length == 3

test "a patch changes what it gives, clears what is null and keeps the rest" :=
  let (after, answers) := served [
    ada (send Patch "/contacts/1" "{\"version\":1,\"phone\":\"123\"}"),
    ada (send Patch "/contacts/1" "{\"version\":2,\"email\":null}"),
    ada (send Patch "/contacts/1" "{\"version\":2,\"phone\":null}"),
    ada (send Patch "/contacts/1" "{\"version\":3,\"name\":null}"),
    ada (send Patch "/contacts/1" "{\"version\":3,\"email\":\"bea@x.org\"}"),
    ada (send Patch "/contacts/1" "{\"version\":3,\"addresses\":[]}")
  ]
  answers.map .fst == [200, 200, 409, 422, 409, 200]
    ∧ (after.contacts.filter (.id == 1)).map (row => (row.name, row.email, row.phone, row.version, row.changed == noon))
      == [("Zoe", None, Some "123", 4, True)]
    ∧ after.addresses == []

test "pages by name, whatever its capitals, and by change" :=
  page (ada (get "/teams/1/contacts?limit=2"))
    == (["adam", "Bea"], Some "/teams/1/contacts?limit=2&after=name%3A3%3Abea")
    ∧ page (ada (get "/teams/1/contacts?limit=2&after=name:3:bea")) == (["Zoe"], None)
    ∧ (page (ada (get "/teams/1/contacts?sort=changed&limit=1"))).fst == ["adam"]
    ∧ (page (ada (get "/teams/1/contacts?q=E&hasEmail=true"))).fst == ["Bea", "Zoe"]
    ∧ (page (ada (get "/teams/1/contacts?hasEmail=false"))).fst == ["adam"]

test "an import is all or nothing, and says which rows are wrong" :=
  let (after, answers) := served [
    ada
      (send Post "/teams/1/contacts/import"
          "[{\"name\":\"A\",\"email\":\"a@x.org\"},{\"name\":\" \"},{\"name\":3},{\"name\":\"B\",\"email\":\"a@x.org\"},{\"name\":\"C\",\"email\":\"zoe@x.org\"}]")
  ]
  answers
    == [
      (
        422,
        "{\"code\":\"not_valid\",\"message\":\"the request isn't right: see details\",\"details\":[{\"row\":1,\"field\":\"name\",\"why\":\"must not be blank\"},{\"row\":2,\"field\":\"\",\"why\":\"name: expected text, found 3\"},{\"row\":3,\"field\":\"email\",\"why\":\"row 0 has the same address\"},{\"row\":4,\"field\":\"email\",\"why\":\"a contact of the team has that address\"}]}"
      )
    ]
    ∧ after == db

test "an import saves every row" :=
  let (after, answers) := served [
    ada
      (send Post "/teams/1/contacts/import"
          "[{\"name\":\"A\",\"email\":\"a@x.org\"},{\"name\":\"B\",\"addresses\":[{\"label\":\"home\",\"street\":\"s\",\"city\":\"c\",\"country\":\"k\"}]}]")
  ]
  answers.map .fst == [201] ∧ after.contacts.length == 6 ∧ after.addresses.length == 2

test "the report" :=
  (served [ada (get "/report")]).snd
    == [
      (
        200,
        "[{\"team\":1,\"name\":\"Tools\",\"contacts\":3,\"withEmail\":2,\"latest\":{\"id\":2,\"name\":\"adam\",\"changed\":\"2026-12-25T12:00:00Z\"}},{\"team\":2,\"name\":\"Boats\",\"contacts\":1,\"withEmail\":0,\"latest\":{\"id\":4,\"name\":\"Cy\",\"changed\":\"2026-12-25T09:00:00Z\"}}]"
      )
    ]
