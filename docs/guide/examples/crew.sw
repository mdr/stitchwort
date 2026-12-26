-- Chapters 12 and 14: a closed set of words, written once for JSON, a column,
-- a query parameter and the service's description.
import Std (Fail, Http, Json, List, Nat, Option, Result, Spelling, Sql, Throw, byDecision)
import Std.Http (Hole, Path, Route)
import Std.Http.Method (Get)
import Std.Sql.Way (Kept)

-- begin role
--| What somebody may do in the workshop.
type Role = | Owner | Mechanic | Visitor

--| The word for each role.
def Role.spelling: Spelling Role :=
  Spelling.of (match
    | Owner => "owner"
    | Mechanic => "mechanic"
    | Visitor => "visitor")
-- end role

-- begin json
instance Role.json: Json.Codec Role := Role.spelling.json

@[json]
type Invitation = { name: Text, role: Role }

test "a role is its word in JSON, and another word is refused" :=
  Json.encodeText ({ name = "ada", role = Mechanic }: Invitation) == "{\"name\":\"ada\",\"role\":\"mechanic\"}"
    ∧ (Json.decodeText "{\"name\":\"ada\",\"role\":\"boss\"}": Result Invitation Json.Error).mapError (.message)
      == Err "role: expected \"owner\", \"mechanic\" or \"visitor\", found \"boss\""
-- end json

-- begin column
instance Role.stored: Sql.Stored Role := Role.spelling.stored

--| In the migration: `role text not null check (role in ('owner', 'mechanic', 'visitor'))`.
@[sql]
type Member = { id: Nat, name: Text, role: Role }

type Crew = { members: List Member }

def Members.table: Sql.Table Crew Member := Sql.table .members (key := .id)
-- end column

--| As `Sql.Migrate` writes it from that migration.
def schema: Sql.Schema := {
  tables = [
    {
      name = "members",
      columns = [
        { name = "id", kind = Sql.Kind.IntegerKind, nullable = False },
        { name = "name", kind = Sql.Kind.TextKind, nullable = False },
        { name = "role", kind = Sql.Kind.TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [],
      checks = ["CHECK ((role = ANY (ARRAY['owner'::text, 'mechanic'::text, 'visitor'::text])))"]
    }
  ]
}

theorem tablesFit: schema.faults [Members.table.described] = [] := byDecision

-- begin query
def Paths.members: Path (Option Role) := Path.from "members" |> .query (Hole.spelled "role" Role.spelling)

def membersWith (role: Option Role): {Sql Crew, Fail} List Member :=
  let all := Members.table.all
  let wanted := match role with
    | None => all
    | Some role => all |> .where .role (Sql.is role)
  (wanted |> .orderBy .id).fetch
-- end query

-- begin some
--| Whether somebody with this role has a key to the workshop.
def Role.hasKey: Role → Bool
  | Owner => True
  | Mechanic => True
  | Visitor => False

def keyHolders: Sql.Ordered Crew Member Member :=
  Members.table.all |> .where .role (Sql.isIn (Role.spelling.values.filter .hasKey)) |> .orderBy .id
-- end some

test "a visitor has no key" :=
  let held := { crew | members = [..crew.members, { id = 3, name = "cy", role = Visitor }] }
  (Sql.onModel held Kept (() => keyHolders.fetch)).snd.map .name == ["ada", "bob"]

def names (request: Http.Request): {Throw Http.ApiError, Fail, Sql Crew} Http.Response :=
  Http.Routes.respond [Route.on Get Paths.members (role => Http.ok ((membersWith role).map .name))] request

def crew: Crew := { members = [{ id = 1, name = "ada", role = Owner }, { id = 2, name = "bob", role = Mechanic }] }

-- begin query-test
test "the members with a role, and a role there isn't" :=
  let answers :=
    (Sql.onModel crew Kept (() =>
      [Http.Test.get "/members?role=mechanic", Http.Test.get "/members", Http.Test.get "/members?role=boss"].map
        (request => (Http.answer names request).body.toText.getOr ""))).snd
  answers
    == ["[\"bob\"]", "[\"ada\",\"bob\"]",
      "{\"code\":\"bad_query\",\"message\":\"role: expected \\\"owner\\\", \\\"mechanic\\\" or \\\"visitor\\\", got 'boss'\"}"]
-- end query-test
