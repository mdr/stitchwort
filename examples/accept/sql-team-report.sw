-- A report by team in two statements: several totals of each group at once
-- (`Sql.Totals`), and the first row of each group in an order
-- (`firstOfEach`), with what a proof can say of each.
import Std (Eq, Fail, Instant, Int, List, Map, Nat, Option, Sql, Text)
import Std.Sql.Way (Kept)

@[sql]
type Contact = {
  id: Nat,
  team: Nat,
  name: Text,
  email: Option Text,
  changed: Instant
}

type Book = { contacts: List Contact }

def Contacts.table: Sql.Table Book Contact := Sql.table .contacts (key := .id) |> .withMade .id

--| What the report counts of a team, and the first of its names by code
--| point.
type Counts = { contacts: Nat, withEmail: Nat, first: Option Text }

def counts: Sql.Total Contact Counts :=
  Sql.Totals.of (contacts withEmail first => { contacts, withEmail, first })
    |> .with .contacts Sql.count
    |> .with .withEmail (Sql.the .email).counted
    |> .with .first (Sql.byCodePoint .name).least
    |> .total

--| All of them for each team, in one statement.
def perTeam: Sql.Groups Book Nat Counts := Contacts.table.all |> .groupBy (Sql.the .team) counts

--| The teams with an address or more, the largest first.
def reachable: Sql.Ordered Book (Sql.Group Nat Counts) (Sql.Group Nat Counts) :=
  perTeam.having .total.withEmail (Sql.atLeast 1)
    |> .ordered (Sql.descending .total.contacts)
    |> .thenBy Sql.byKey.ascending

--| The teams whose first name is before `m`.
def early: Sql.Groups Book Nat Counts := perTeam.havingThat ((Sql.byCodePoint .total.first).lessThan (Some "m"))

--| The contact changed last in each team, and of two changed at once the
--| later added.
def latest: Sql.Query Book Contact :=
  Contacts.table.all |> .firstOfEach (Sql.the .team) [Sql.descending .changed, Sql.descending .id]

type Line = { team: Nat, contacts: Nat, withEmail: Nat, latest: Option Text }

def report (): {Sql Book, Fail} List Line :=
  let last := latest.fetch |> Map.indexBy .team
  (perTeam.ordered Sql.byKey.ascending).fetch.map (group =>
    {
      team = group.key,
      contacts = group.total.contacts,
      withEmail = group.total.withEmail,
      latest = (last.get group.key).map .name
    })

--| A total that counts a column counts the rows with a value in it.
theorem hasEmail ∀ (contact: Contact): !((Sql.Stored.write contact.email).isNull) = contact.email.isSome :=
  match contact.email with
    | None => byComputing
    | Some _ => byComputing

--| What the report says of a team: its contacts are all of the team's, and
--| `withEmail` those of them with an address.
theorem countsAre ∀ (book: Book) (group: Sql.Group Nat Counts)
    (found: group ∈ perTeam.rows book):
    group.total.contacts = (book.contacts.filter (contact => contact.team == group.key)).length
      ∧ group.total.withEmail
        = (book.contacts.filter (contact => contact.team == group.key)).count (contact => contact.email.isSome) :=
  let all := Contacts.table.all.asFrom.groupIsAll (Sql.the .team) counts book group found
  (Eq.cong .contacts all, Eq.trans (Eq.cong .withEmail all) (List.countCong _ _ _ hasEmail))

--| The contact shown for a team is one of the book's, and no other of that
--| team was changed after it.
theorem latestIsLast ∀ (book: Book) (shown other: Contact)
    (found: shown ∈ latest.rows book)
    (inBook: other ∈ book.contacts)
    (sameTeam: other.team = shown.team):
    shown ∈ book.contacts ∧ other.changed.sinceEpoch ≤ shown.changed.sinceEpoch :=
  let (there, before) :=
    Contacts.table.all.firstOfEachSound (Sql.the .team) [Sql.descending .changed, Sql.descending .id] book shown found
  (
    there,
    Sql.descendingFirst shown other .changed
      [Sql.descending .id] .sinceEpoch
      (_ => byComputing)
      (before other inBook sameTeam)
  )

def day (n: Int): Instant := Instant.ofMicros (n * 86400000000)

def book: Book := {
  contacts = [
    { id = 1, team = 1, name = "Zoë", email = Some "zoe@example.org", changed = day 3 },
    { id = 2, team = 1, name = "abe", email = None, changed = day 5 },
    { id = 3, team = 2, name = "mo", email = None, changed = day 1 },
    { id = 4, team = 1, name = "Una", email = Some "una@example.org", changed = day 5 }
  ]
}

test "the report, two changed at one moment included" :=
  Fail.toResult (() => (Sql.onModel book Kept report).snd)
    == Ok [
      { team = 1, contacts = 3, withEmail = 2, latest = Some "Una" },
      { team = 2, contacts = 1, withEmail = 0, latest = Some "mo" }
    ]

test "a bound on one of the totals, and on a text" :=
  (reachable.run book).map .key == [1] ∧ (early.run book).map .key == [1]

test "one statement each" :=
  perTeam.statement.text
    == "select \"team\", count(*), count(\"email\"), min(\"name\" collate \"C\") from \"contacts\" group by \"team\""
    ∧ latest.statement.text.startsWith
        "select \"id\", \"team\", \"name\", \"email\", \"changed\" from (select distinct on (\"team\") "
