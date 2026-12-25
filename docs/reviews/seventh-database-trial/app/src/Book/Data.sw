namespace Book.Data

import Std (Bool, FieldOf, Instant, Json, List, Nat, Option, Result, Sql, Text, byDecision)
import Std.Sql.Piece (Hole, Raw)
import Std.Sql.Value (Words)
import Book.Schema (Schema)

--| What a person may do in a team: an owner lets people in, an editor
--| changes contacts, and a reader looks.
type Role = | Owner | Editor | Reader

def Role.name: Role → Text
  | Owner => "owner"
  | Editor => "editor"
  | Reader => "reader"

def Role.read: Text → Option Role := match some
  | "owner" => Owner
  | "editor" => Editor
  | "reader" => Reader

instance Role.json: Json.Codec Role :=
  Json.Codec.via .name (text => (Role.read text).toResult "expected \"owner\", \"editor\" or \"reader\"")

-- A column of a type of the program's own must take every text, so a role
-- nobody knows is read as the one that may do least.
instance Role.stored: Sql.Stored Role :=
  Sql.Stored.through .name (text => (Role.read text).getOrElse Reader) (match
    | Owner => byComputing
    | Editor => byComputing
    | Reader => byComputing)

@[sql]
type Person = { id: Nat, name: Text, token: Text }

@[sql]
type Team = { id: Nat, name: Text }

@[sql]
type Member = { id: Nat, team: Nat, person: Nat, role: Role }

@[sql]
type Contact = {
  id: Nat,
  team: Nat,
  name: Text,
  folded: Text,
  email: Option Text,
  phone: Option Text,
  note: Text,
  made: Instant,
  changed: Instant,
  version: Nat
}

@[sql]
type Address = {
  id: Nat,
  contact: Nat,
  label: Text,
  street: Text,
  city: Text,
  postcode: Option Text,
  country: Text
}

type Db = {
  people: List Person,
  teams: List Team,
  members: List Member,
  contacts: List Contact,
  addresses: List Address
}

def Db.empty: Db := { people = [], teams = [], members = [], contacts = [], addresses = [] }

def Db.memberTeam: Sql.Link Db Member Team := Sql.link .members .team (to := .teams) (key := .id)
def Db.memberPerson: Sql.Link Db Member Person := Sql.link .members .person (to := .people) (key := .id)
def Db.contactTeam: Sql.Link Db Contact Team := Sql.link .contacts .team (to := .teams) (key := .id)
def Db.addressContact: Sql.Link Db Address Contact := Sql.link .addresses .contact (to := .contacts) (key := .id)

def People.table: Sql.Table Db Person :=
  Sql.table .people (key := .id) |> .withMade .id |> .withUnique .token |> .referredToBy Db.memberPerson

def Teams.table: Sql.Table Db Team :=
  Sql.table .teams (key := .id) |> .withMade .id |> .referredToBy Db.memberTeam |> .referredToBy Db.contactTeam

def Members.table: Sql.Table Db Member :=
  Sql.table .members (key := .id)
    |> .withMade .id
    |> .withUniqueAll (.team, .person)
    |> .refersBy Db.memberTeam
    |> .refersBy Db.memberPerson

def Contacts.table: Sql.Table Db Contact :=
  Sql.table .contacts (key := .id)
    |> .withMade .id
    |> .withUniqueAll (.team, .email)
    |> .refersBy Db.contactTeam
    |> .referredToBy Db.addressContact

def Addresses.table: Sql.Table Db Address :=
  Sql.table .addresses (key := .id) |> .withMade .id |> .refersBy Db.addressContact

def Tables.all: List Sql.Described := [
  People.table.described,
  Teams.table.described,
  Members.table.described,
  Contacts.table.described,
  Addresses.table.described
]

theorem tablesFit: Schema.current.faults Tables.all = [] := byDecision

--| The name as it is sorted and searched: in small letters.
def fold (name: Text): Text := name.toAsciiLower

def personByToken (token: Text): Sql.Query Db Person := People.table.all |> .whereIs .token token

def membership (team person: Nat): Sql.Query Db Member :=
  Members.table.all |> .whereIs .team team |> .whereIs .person person

def membersOf (team: Nat): Sql.Ordered Db (Sql.Joined Member Person) (Sql.Joined Member Person) :=
  (Members.table.all |> .whereIs .team team).join People.table.all Db.memberPerson.toTarget
    |> .ordered (Sql.ofRight .id).ascending

def teamsOf (person: Nat): Sql.Ordered Db (Sql.Joined Member Team) (Sql.Joined Member Team) :=
  (Members.table.all |> .whereIs .person person).join Teams.table.all Db.memberTeam.toTarget
    |> .ordered (Sql.ofRight .id).ascending

def contactById (id: Nat): Sql.Query Db Contact := Contacts.table.all |> .whereIs .id id

--| The rows whose field is one of `xs`. The library has no `in`, so this is
--| a row of `or`s.
def isOneOf [auto stored: Sql.Stored a] [auto same: DecEq a] (field: FieldOf row a) (xs: List a):
    Option (Sql.Condition row) :=
  match xs with
    | [] => None
    | [x, ..rest] => Some (rest.foldLeft ((Sql.is x).on field) (sofar y => sofar.or ((Sql.is y).on field)))

def addressesOf (contacts: List Nat): List (Sql.Ordered Db Address Address) :=
  match isOneOf (.contact: FieldOf Address Nat) contacts with
    | None => []
    | Some among => [Addresses.table.all |> .whereThat among |> .orderBy .id]

--| How a list of contacts is put in order: by name, or the last changed first.
type Sort = | ByName | ByChange

--| Where a page ends: the sorted value and the number of its last contact.
type Cursor =
  | AfterName (folded: Text) (id: Nat)
  | AfterChange (changed: Instant) (id: Nat)

--| The contacts that come after the cursor in its order.
def Cursor.rest: Cursor → Sql.Condition Contact
  | AfterName folded id =>
    ((Sql.byCodePoint .folded).moreThan folded).or (((Sql.is folded).on .folded).and ((Sql.moreThan id).on .id))
  | AfterChange changed id =>
    ((Sql.lessThan changed).on .changed).or (((Sql.is changed).on .changed).and ((Sql.lessThan id).on .id))

--| The field holds `part` somewhere. The library has no such test, so its
--| SQL is written here by hand, beside what it means on the model.
def holding (part: Text): Sql.Test Text := {
  pieces = subject => [Raw "strpos(${subject}, ", Hole (Words part), Raw ") > 0"],
  truth = text => Some (text.contains part)
}

--| What a list of contacts is narrowed to.
type Filter = {
  team: Nat,
  part: Option Text,
  hasEmail: Option Bool,
  after: Option Cursor
}

def contactsIn (filter: Filter) (sort: Sort): Sql.Ordered Db Contact Contact :=
  let all := Contacts.table.all |> .whereIs .team filter.team
  let named := match filter.part with
    | None => all
    | Some part => all |> .where .folded (holding (fold part))
  let reachable := match filter.hasEmail with
    | None => named
    | Some True => named |> .where .email Sql.notNull
    | Some False => named |> .where .email Sql.isNull
  let rest := match filter.after with
    | None => reachable
    | Some cursor => reachable |> .whereThat cursor.rest
  match sort with
    | ByName => rest |> .ordered (Sql.byCodePoint .folded).ascending |> .thenBy (Sql.ascending .id)
    | ByChange => rest |> .ordered (Sql.descending .changed) |> .thenBy (Sql.descending .id)

--| How many contacts each of these teams has. A team with none isn't in it.
def countsOf (teams: Sql.Condition Contact): Sql.Groups Db Nat Nat :=
  Contacts.table.all |> .whereThat teams |> .groupBy (Sql.the .team) Sql.count

--| How many of each team's contacts have an e-mail address.
def emailCountsOf (teams: Sql.Condition Contact): Sql.Groups Db Nat Nat :=
  Contacts.table.all |> .whereThat teams |> .groupBy (Sql.the .team) (Sql.the .email).counted

type Latest = { team: Nat, id: Nat, name: Text, changed: Instant }

--| The contact changed last in each of a person's teams. Pipes can't take the
--| first row of each group, so this is SQL.
def latestText: Sql.Checked Schema.current Nat Latest := {
  written = Sql.written "select distinct on (c.team) c.team, c.id, c.name, c.changed from contacts c join members m on m.team = c.team where m.person = $1 order by c.team, c.changed desc, c.id desc"
    (Sql.Shape.of (team id name changed => { team, id, name, changed })
      |> .column "team" .team
      |> .column "id" .id
      |> .column "name" .name
      |> .column "changed" .changed),
  fits = byDecision
}

def latestOf: Sql.Meant Schema.current Db Nat Latest := latestText.meaning (person way db =>
  (db.members.filter (member => member.person == person)).filterMap (member =>
    (db.contacts.filter (contact => contact.team == member.team)).maxBy (contact => (contact.changed, contact.id))
      |> .map (contact => { team = contact.team, id = contact.id, name = contact.name, changed = contact.changed })))
