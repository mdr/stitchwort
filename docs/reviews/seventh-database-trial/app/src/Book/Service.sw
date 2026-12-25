namespace Book.Service

import Std (
  Env,
  IO,
  Net,
  Postgres,
  Duration,
  Bytes,
  Clock,
  Crypto,
  Entropy,
  Fail,
  FieldOf,
  Http,
  Instant,
  Json,
  List,
  Map,
  Nat,
  Option,
  Pair,
  Result,
  SafeNat,
  Sql,
  Text,
  Throw
)
import Std.Either (Left, Right)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Get, Patch, Post, Delete)
import Std.Sql.Clash (Missing, NoSuchRow, Taken)
import Book.Data (..)
import Book.Data (Addresses, Contacts, Members, People, Tables, Teams)
import Book.Schema (Schema)
import Book.Wire (..)

def Refuse.contact: {Throw ApiError} a :=
  Http.refuse Status.notFound "no_such_contact" "no contact of yours has that number"

--| The refusal of a body that reads but isn't right, with each fault.
def Refuse.faulty [auto codec: Json.Codec a] (faults: List a): {Throw ApiError} () :=
  if !faults.isEmpty then
    Http.refuseWith Status.unprocessable "not_valid" "the request isn't right: see details" (Json.encode faults)
  else ()

--| Who makes the request: the person whose token is in `authorization`.
def signedIn (request: Request): {Sql Db, Fail, Throw ApiError} Person :=
  let bearer := (request.headers.get "authorization").flatMap (.stripPrefix "Bearer ")
  let Some person := bearer.flatMap (token => (personByToken (Crypto.sha256Hex token)).first.fetch)
    else Http.refuse Status.unauthorized "not_signed_in" "this needs a header: authorization: Bearer TOKEN"
  person

--| What a person may do in a team: the 404 for a team that isn't theirs is
--| the one for a team there isn't.
def roleIn (me: Person) (team: Nat): {Sql Db, Fail, Throw ApiError} Role :=
  let Some member := (membership team me.id).first.fetch
    else Http.refuse Status.notFound "no_such_team" "no team of yours has that number"
  member.role

def mayEdit (role: Role): {Throw ApiError} () :=
  if role == Reader then Http.refuse Status.forbidden "read_only" "a reader of the team can't change its contacts"
  else ()

--| The contact, if it is of a team of the person's, and what they may do with it.
def contactOf (me: Person) (id: Nat): {Sql Db, Fail, Throw ApiError} (Contact, Role) :=
  let Some contact := (contactById id).first.fetch else Refuse.contact
  let Some member := (membership contact.team me.id).first.fetch else Refuse.contact
  (contact, member.role)

def addressesFor (contacts: List Nat): {Sql Db, Fail} List Address := (addressesOf contacts).flatMap .fetch

def shown (contact: Contact): {Sql Db, Fail} ContactOut := contact.out (addressesFor [contact.id])

-- People and teams

def newToken (): {Entropy, Fail} Text := Crypto.hex ((Entropy.bytes 32).orFail "the system gives no random bytes")

--| Takes a person on. The answer is the only time the token is shown.
def signUp (new: NewPerson): {Entropy, Sql Db, Fail, Throw ApiError} Response :=
  Refuse.faulty [..blank "name" new.name, ..tooLong "name" 200 new.name]
  signUpWith (newToken ()) new

def signUpWith (token: Text) (new: NewPerson): {Sql Db, Fail, Throw ApiError} Response :=
  match (newPerson (Crypto.sha256Hex token) new).save with
    | Ok id => Http.created ({ id, name = new.name, token }: SignedUp)
    | Err _ => Fail.fail "a new token was taken"

def newPerson (hash: Text) (new: NewPerson): Sql.Add Db :=
  People.table.add (id => { id, name = new.name, token = hash })

def newTeam (me: Person) (new: NewTeam): {Sql Db, Fail, Throw ApiError} Response :=
  Refuse.faulty [..blank "name" new.name, ..tooLong "name" 200 new.name]
  Sql.transaction (busy := Http.busy) (() =>
    let refused := (_: Sql.Clash) =>
      ({
        status = Status.conflict,
        code = "not_made",
        message = "the team could not be made",
        details = Json.JNull
      }: ApiError)
    let team := (Teams.table.add (id => { id, name = new.name })).saveOr refused
    let _ := (Members.table.add (id => { id, team, person = me.id, role = Owner })).saveOr refused
    Http.created ({ id = team, name = new.name, role = Owner }: TeamOut))

def myTeams (me: Person): {Sql Db, Fail} Response :=
  Http.ok
    ((teamsOf me.id).fetch.map (row => ({ id = row.right.id, name = row.right.name, role = row.left.role }: TeamOut)))

def teamMembers (me: Person) (team: Nat): {Sql Db, Fail, Throw ApiError} Response :=
  let _ := roleIn me team
  Http.ok
    ((membersOf team).fetch.map (row =>
      ({ person = row.right.id, name = row.right.name, role = row.left.role }: MemberOut)))

--| Lets a person into a team, which its owners may.
def letIn (me: Person) (team: Nat) (new: NewMember): {Sql Db, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    if roleIn me team != Owner then Http.refuse Status.forbidden "not_owner" "only an owner lets people in"
    match (Members.table.add (id => { id, team, person = new.person.toNat, role = new.role })).save with
      | Ok _ => Http.noContent
      | Err (Taken _) => Http.refuse Status.conflict "already_in" "that person is in the team"
      | Err _ => Http.refuse Status.unprocessable "no_such_person" "no person has that number")

-- Contacts

def emailTaken: {Throw ApiError} a :=
  Http.refuse Status.conflict "email_taken" "a contact of the team has that e-mail address"

def rowOf (new: NewContact) (team: Nat) (now: Instant) (id: Nat): Contact := {
  id,
  team,
  name = new.name,
  folded = fold new.name,
  email = new.email,
  phone = new.phone,
  note = new.note,
  made = now,
  changed = now,
  version = 1
}

def newContact (new: NewContact) (team: Nat) (now: Instant): Sql.Add Db := Contacts.table.add (rowOf new team now)

--| Saves a contact's addresses, one after another.
def saveAddresses (contact: Nat) (addresses: List AddressBody): {Sql Db, Fail, Throw ApiError} () :=
  addresses.forEach (body =>
    let add := Addresses.table.add (id =>
      {
        id,
        contact,
        label = body.label,
        street = body.street,
        city = body.city,
        postcode = body.postcode,
        country = body.country
      })
    match add.save with
      | Ok _ => ()
      | Err _ => Fail.fail "an address could not be saved")

--| Saves a new contact's addresses, and answers the contact.
def createdWith (contact: Contact) (addresses: List AddressBody): {Sql Db, Fail, Throw ApiError} Response :=
  saveAddresses contact.id addresses
  Http.created (shown contact)

--| Saves a contact made at `now`, and answers it.
def addContactAt (now: Instant) (me: Person) (team: Nat) (new: NewContact): {Sql Db, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    mayEdit (roleIn me team)
    match (newContact new team now).save with
      | Err (Taken _) => emailTaken
      | Err _ => Http.refuse Status.conflict "not_saved" "the contact could not be saved"
      | Ok id => createdWith (rowOf new team now id) new.addresses)

def addContact (me: Person) (team: Nat) (new: NewContact): {Clock, Sql Db, Fail, Throw ApiError} Response :=
  Refuse.faulty new.faults
  addContactAt (Clock.now ()) me team new

def showContact (me: Person) (id: Nat): {Sql Db, Fail, Throw ApiError} Response := Http.ok (shown (contactOf me id).fst)

--| The contact with the changes a patch asks for, as if given anew.
def ContactPatch.over (patch: ContactPatch) (contact: Contact): NewContact := {
  -- A name can't be cleared: an empty one is refused as blank.
  name = (patch.name.on (Some contact.name)).getOrElse "",
  email = patch.email.on contact.email,
  phone = patch.phone.on contact.phone,
  note = (patch.note.on (Some contact.note)).getOrElse "",
  addresses = match patch.addresses with
    | Set addresses => addresses
    | _ => []
}

@[json]
type Stale = { @[json.digits] version: Nat }

--| Puts a changed contact's addresses in the place of its old ones, if the
--| patch has any, and answers the contact.
def changedWith (row: Contact) (asked: Change (List AddressBody)) (addresses: List AddressBody):
    {Sql Db, Fail, Throw ApiError} Response :=
  match asked with
    | Keep => Http.ok (shown row)
    | _ =>
      match (Addresses.table.delete .contact (Sql.is row.id)).save with
        | Err _ => Fail.fail "the old addresses could not be deleted"
        | Ok _ =>
          saveAddresses row.id addresses
          Http.ok (shown row)

--| Changes a contact at `now`, if it is still the version the patch was made from.
def editContactAt (now: Instant) (me: Person) (id: Nat) (patch: ContactPatch):
    {Sql Db, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    let (old, role) := contactOf me id
    mayEdit role
    if patch.version.toNat != old.version then
      Http.refuseWith Status.conflict "changed_since" "somebody changed the contact after that version"
        (Json.encode ({ version = old.version }: Stale))
    let new := patch.over old
    Refuse.faulty new.faults
    let row: Contact := { rowOf new old.team now id | made = old.made, version = old.version + 1 }
    match (Contacts.table.change row).save with
      | Err (Taken _) => emailTaken
      | Err _ => Http.refuse Status.conflict "not_saved" "the contact could not be saved"
      | Ok _ => changedWith row patch.addresses new.addresses)

def editContact (me: Person) (id: Nat) (patch: ContactPatch): {Clock, Sql Db, Fail, Throw ApiError} Response :=
  editContactAt (Clock.now ()) me id patch

def dropContact (me: Person) (id: Nat): {Sql Db, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    mayEdit (contactOf me id).snd
    let drop := Addresses.table.delete .contact (Sql.is id) |> .then (Contacts.table.delete .id (Sql.is id))
    match drop.save with
      | Ok _ => Http.noContent
      | Err _ => Fail.fail "the contact could not be deleted")

-- Lists

def Sort.read: Text → Option Sort := match some
  | "name" => ByName
  | "changed" => ByChange

def Sort.name: Sort → Text
  | ByName => "name"
  | ByChange => "changed"

--| A cursor as an address holds it: `name:7:ada` or `changed:7:2026-12-24T14:08:01Z`.
def Cursor.text: Cursor → Text
  | AfterName folded id => "name:${id}:${folded}"
  | AfterChange changed id => "changed:${id}:${changed.text}"

def Cursor.read (text: Text): Option Cursor :=
  let (kind, rest) <- text.splitOnce ":"
  let (id, value) <- rest.splitOnce ":"
  let id <- id.toNat
  match kind with
    | "name" => Some (AfterName value id)
    | "changed" => (Instant.read value).map (changed => AfterChange changed id)
    | _ => None

def Contact.cursor (contact: Contact): Sort → Cursor
  | ByName => AfterName contact.folded contact.id
  | ByChange => AfterChange contact.changed contact.id

--| What the address of a list says after its `?`.
type Asked = {
  sort: Option Sort,
  part: Option Text,
  hasEmail: Option Bool,
  limit: Option Nat,
  after: Option Cursor
}

def Paths.contacts: Path Nat := Path.from "teams" |> .hole (Hole.nat "id") |> .at "contacts"

def Paths.list: Path (((((Nat, Option Sort), Option Text), Option Bool), Option Nat), Option Cursor) :=
  Paths.contacts
    |> .query ((Hole.text "sort").refine "Sort" Sort.read Sort.name)
    |> .query (Hole.text "q")
    |> .query (Hole.bool "hasEmail")
    |> .query (Hole.nat "limit")
    |> .query ((Hole.text "after").refine "Cursor" Cursor.read Cursor.text)

def listContacts (me: Person) (team: Nat) (sort: Option Sort) (part: Option Text) (hasEmail: Option Bool)
    (limit: Option Nat) (after: Option Cursor):
    {Sql Db, Fail, Throw ApiError} Response :=
  let _ := roleIn me team
  let order := sort.getOrElse ByName
  let most := limit.getOrElse 20
  if most == 0 ∨ most > 100 then Http.refuse Status.badRequest "bad_limit" "limit is from 1 to 100"
  let fits := match (order, after) with
    | (ByName, Some (AfterChange _ _)) => False
    | (ByChange, Some (AfterName _ _)) => False
    | _ => True
  if !fits then Http.refuse Status.badRequest "bad_cursor" "that `after` is from a list in another order"
  -- One more than the page holds, to know whether there is a next one.
  let found := ((contactsIn { team, part, hasEmail, after } order).limit (most + 1)).fetch
  let page := found.take most
  let addresses := addressesFor (page.map .id)
  let next :=
    if found.length > most then
      page.last.map (contact =>
        Paths.list.link (((((team, sort), part), hasEmail), limit), Some (contact.cursor order)))
    else None
  Http.ok ({ contacts = page.map (contact => contact.out (addresses.filter (.contact == contact.id))), next }: Page)

-- The import

--| The rows, read one by one, so that each that doesn't read is said.
def readRows (rows: List Json): (List RowFault, List (Nat, NewContact)) :=
  rows.withIndex.partitionMap (match
    | (row, json) =>
      match (Json.decode json: Result NewContact Json.Error) with
        | Ok new => Right (row, new)
        | Err error => Left { row, field = "", why = error.message })

--| The rows whose e-mail address an earlier row has.
def repeated (rows: List (Nat, NewContact)): List RowFault :=
  let firsts := (rows.reverse.filterMap ((row, new) => new.email.map (email => (email, row)))).toMap
  rows.filterMap ((row, new) =>
    let email <- new.email
    let first <- firsts.get email
    if first < row then Some { row, field = "email", why = "row ${first} has the same address" } else None)

--| The rows whose e-mail address a contact of the team has.
def alreadyThere (team: Nat) (rows: List (Nat, NewContact)): {Sql Db, Fail, Throw ApiError} List RowFault :=
  let emails := rows.filterMap ((_, new) => new.email)
  let there := (emails.chunksOf 100).flatMap (some =>
    match isOneOf (.email: FieldOf Contact (Option Text)) (some.map Some) with
      | None => []
      | Some among => (Contacts.table.all |> .whereIs .team team |> .whereThat among).fetch.filterMap .email)
  let there := there.toSet
  rows.filterMap ((row, new) =>
    let email <- new.email
    if email ∈ there then Some { row, field = "email", why = "a contact of the team has that address" } else None)

--| Saves one row of an import, and gives the contact's number.
def importRow (now: Instant) (team row: Nat) (new: NewContact): {Sql Db, Fail, Throw ApiError} Nat :=
  match (newContact new team now).save with
    | Err _ => Http.refuse Status.conflict "not_saved" "row ${row} could not be saved"
    | Ok id =>
      saveAddresses id new.addresses
      id

--| Saves the rows if nothing is wrong with any.
def importRows (now: Instant) (team: Nat) (faults: List RowFault) (rows: List (Nat, NewContact)):
    {Sql Db, Fail, Throw ApiError} Response :=
  Refuse.faulty (faults.sortOn .row)
  let ids := rows.map ((row, new) => importRow now team row new)
  Http.created ({ ids }: Imported)

def checkedImport (now: Instant) (team: Nat) (faults: List RowFault) (rows: List (Nat, NewContact)):
    {Sql Db, Fail, Throw ApiError} Response :=
  let there := alreadyThere team rows
  importRows now team [..faults, ..repeated rows, ..there] rows

def importAt (now: Instant) (me: Person) (team: Nat) (faults: List RowFault) (rows: List (Nat, NewContact)):
    {Sql Db, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    mayEdit (roleIn me team)
    checkedImport now team faults rows)

--| Saves all the contacts, or none and says what is wrong with which row.
def importContacts (me: Person) (team: Nat) (given: List Json): {Clock, Sql Db, Fail, Throw ApiError} Response :=
  if given.length > 1000 then Http.refuse Status.unprocessable "too_many" "an import holds at most 1000 contacts"
  let (unread, rows) := readRows given
  let wrong :=
    rows.flatMap ((row, new) => new.faults.map (fault => ({ row, field = fault.field, why = fault.why }: RowFault)))
  importAt (Clock.now ()) me team [..unread, ..wrong] rows

-- The report

def report (me: Person): {Sql Db, Fail, Throw ApiError} Response := Sql.transaction (busy := Http.busy) (() =>
  let teams := (teamsOf me.id).fetch.map .right
  match isOneOf (.team: FieldOf Contact Nat) (teams.map .id) with
    | None => Http.ok ([]: List TeamReport)
    | Some among =>
      let counts := ((countsOf among).fetch.map (group => (group.key, group.total))).toMap
      let emails := ((emailCountsOf among).fetch.map (group => (group.key, group.total))).toMap
      let latest := latestOf.fetch me.id |> Map.indexBy .team
      Http.ok
        (teams.map (team =>
          ({
            team = team.id,
            name = team.name,
            contacts = counts.getOr team.id 0,
            withEmail = emails.getOr team.id 0,
            latest = (latest.get team.id).map (last => { id = last.id, name = last.name, changed = last.changed })
          }: TeamReport))))

--| Whether the service can answer: 503 when its database can't.
def health (): {Sql Db, Throw ApiError} Response := match Fail.toResult (() => People.table.all.any.fetch) with
  | Ok _ => Http.ok "ok"
  | Err why => Throw.throw {
    status = Status.serviceUnavailable,
    code = "no_database",
    message = "the database doesn't answer",
    details = Json.JNull,
    reason = Some why
  }

-- Routes

def Paths.contact: Path Nat := Path.from "contacts" |> .hole (Hole.nat "id")
def Paths.members: Path Nat := Path.from "teams" |> .hole (Hole.nat "id") |> .at "members"

@[allow "split-transaction"] -- a person is never deleted, and each handler that writes asks for the role again in its transaction
--| Anybody may sign up and ask how the service is; the rest needs a token,
--| which is asked for before anything else is said about the request.
def respond (request: Request): {Clock, Entropy, Sql Db, Fail, Throw ApiError} Response := match request.path with
  | ["health"] => Http.Routes.respond [Route.fixed Get (Path.from "health") health] request
  | ["people"] => Http.Routes.respond [Route.on Post (Path.from "people" |> .body NewPerson) signUp] request
  | _ =>
    let me := signedIn request
    Http.Routes.respond
      [
        Route.on Post (Path.from "teams" |> .body NewTeam) (newTeam me),
        Route.fixed Get (Path.from "teams") (() => myTeams me),
        Route.on Get Paths.members (teamMembers me),
        Route.on Post (Paths.members |> .body NewMember) ((team, new) => letIn me team new),
        Route.on Get Paths.list ((((((team, sort), part), hasEmail), limit), after) =>
          listContacts me team sort part hasEmail limit after),
        Route.on Post (Paths.contacts |> .body NewContact) ((team, new) => addContact me team new),
        Route.on Post (Paths.contacts |> .at "import" |> .body (List Json)) ((team, rows) =>
          importContacts me team rows),
        Route.on Get Paths.contact (showContact me),
        Route.on Patch (Paths.contact |> .body ContactPatch) ((id, patch) => editContact me id patch),
        Route.on Delete Paths.contact (dropContact me),
        Route.fixed Get (Path.from "report") (() => report me)
      ]
      request

-- The program

--| Answers a request, and prints a line about it: when, what was asked, the
--| answer's status, how long it took, and the reason of a failure.
def logged (request: Request): {Clock, Entropy, Sql Db, Fail, Throw ApiError, IO} Response :=
  let began := Clock.elapsed ()
  let outcome := Http.outcome respond request
  let took := (Clock.elapsed ()).toMillis - began.toMillis
  let why := (outcome.failure.orElse outcome.refusal).map (why => " ${why}")
  IO.print
    "${(Clock.now ()).text} ${Http.Serve.requestLine request} ${outcome.response.status.code} ${took}ms${why.getOrElse ""}"
  outcome.response

type Settings = { database: Postgres.Settings, port: Nat }

--| The database from `BOOK_DB_HOST`, `_PORT`, `_USER`, `_NAME` and
--| `_PASSWORD`, and the port to listen on from `BOOK_PORT`.
def Settings.read (): {Env, Fail} Settings :=
  let written := Env.getOr "BOOK_PORT" "8080"
  {
    database = Postgres.Settings.fromEnv "BOOK_DB",
    port = (written.toNat.filter (n => n ≤ 65535)).orFail "BOOK_PORT: expected a number up to 65535, got '${written}'"
  }

def noted (notes: List Text): {IO} () := notes.forEach (note => IO.printError "the database: ${note}")

--| An import of 1,000 contacts with addresses passes the usual 1 MiB.
def limits: Http.Serve.Settings := { limits = { body = 8 * 1024 * 1024 } }

def main (): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        let settings := Settings.read ()
        Sql.overPostgres settings.database Schema.current (tables := Tables.all) (notes := noted) (() =>
          Http.serveWith (port := settings.port) logged (settings := limits))))))
