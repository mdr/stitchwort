import Sql.Kind (TextKind, IntegerKind, BooleanKind, InstantKind)

-- The checks' texts are PostgreSQL's own (docs/reviews/SW-8441/forms-output.txt).

--| A table with a column of each kind, some that may be null, and names a
--| field can't have.
def Sql.CheckText.Tests.trips: Sql.Schema.Table :=
  let column := (kind: Sql.Kind) (nullable: Bool) (name: Text) => ({ name, kind, nullable }: Sql.Schema.Column)
  {
    name = "trips",
    columns = [
      ..["m", "i", "load.grams", "test", "Odd Name"].map (column IntegerKind False),
      ..["n", "o", "row"].map (column IntegerKind True),
      ..["tx", "code"].map (column TextKind False),
      column TextKind True "role",
      column InstantKind False "began",
      column InstantKind True "ended",
      column BooleanKind False "flag"
    ],
    key = [],
    unique = [],
    references = []
  }

--| What is suggested for the check, without the table's name and the call:
--| what a function of a `row` answers, or else the section that is the function.
def Sql.CheckText.Tests.code (check: Text): Option Text :=
  let line <- Sql.CheckText.Tests.trips.suggestion "c" check
  let function <- line.stripPrefix "trips: |> .withCheck \"c\" "
  match function.stripPrefix "(row => " with
    | Some body => body.stripSuffix ")"
    | None => Some function

test "Sql.Schema.Table.suggestion: comparisons of a column with a number, a text or a column, and several at once" :=
  [
    ("CHECK ((m > 0))", "row.m > 0"),
    ("CHECK ((0 < m))", "0 < row.m"),
    ("CHECK ((m <> 13))", "row.m != 13"),
    ("CHECK ((m > '-5'::integer))", "row.m > -5"),
    ("CHECK ((m < '3000000000'::bigint))", "row.m < 3000000000"),
    ("CHECK ((m > (5)::smallint))", "row.m > 5"),
    ("CHECK ((i < m))", "row.i < row.m"),
    ("CHECK (((m >= 1) AND (m <= 10)))", "row.m ≥ 1 && row.m ≤ 10"),
    (
      "CHECK (((m > 0) AND (m < 10) AND ((i > 2) AND (tx = 'a'::text))))",
      "row.m > 0 && row.m < 10 && row.i > 2 && row.tx == \"a\""
    ),
    ("CHECK ((\"load.grams\" > 3))", "row.load.grams > 3"),
    ("CHECK ((tx <> 'x AND \"y\"'::text))", "row.tx != \"x AND \\\"y\\\"\""),
    ("CHECK ((tx <> (code)::text))", "row.tx != row.code"),
    ("CHECK (((code)::text <> ''::text))", "row.code != \"\"")
  ].all
    ((check, code) => Sql.CheckText.Tests.code check == Some code)

test "Sql.Schema.Table.suggestion: a check that reads the number the database makes says so" :=
  let columns := Sql.CheckText.Tests.trips.columns.map (column => { column | made = column.name == "m" })
  let suggested := { Sql.CheckText.Tests.trips | columns }.suggestion "c"
  suggested "CHECK (((i > 0) AND (m <= 999)))"
    == Some "trips: |> .withCheck \"c\" (row => row.i > 0 && row.m ≤ 999) (readsNumber := True)"
    ∧ suggested "CHECK ((i > 0))" == Some "trips: |> .withCheck \"c\" (row => row.i > 0)"

test "Sql.Schema.Table.suggestion: a comparison with a null passes, as in SQL" :=
  [
    ("CHECK ((n > 0))", "(.n.all (n => n > 0))"),
    ("CHECK ((0 < n))", "(.n.all (n => 0 < n))"),
    ("CHECK ((n < m))", "row.n.all (n => n < row.m)"),
    ("CHECK ((m < n))", "row.n.all (n => row.m < n)"),
    ("CHECK ((n <> o))", "row.n.all (n => row.o.all (o => n != o))"),
    ("CHECK ((began < ended))", "row.ended.all (ended => row.began < ended)"),
    ("CHECK ((role <> 'a'::text))", "(.role.all (role => role != \"a\"))"),
    ("CHECK (((n > 0) AND (m < 10)))", "row.n.all (n => n > 0) && row.m < 10")
  ].all
    ((check, code) => Sql.CheckText.Tests.code check == Some code)

test "Sql.Schema.Table.suggestion: words are for a Spelling, and the check's own name is kept" :=
  let suggested := Sql.CheckText.Tests.trips.suggestion
  suggested "role_check" "CHECK ((role = ANY (ARRAY['owner'::text, 'it''s'::text])))"
    == Some "trips.role: a type with a `Spelling` of \"owner\" or \"it's\""
    ∧ suggested "code_check" "CHECK (((code)::text = 'a'::text))"
      == Some "trips.code: a type with a `Spelling` of \"a\""
    ∧ suggested "the \"odd\"\nname" "CHECK ((m > 0))"
      == Some "trips: |> .withCheck \"the \\\"odd\\\"\\nname\" (row => row.m > 0)"

test "Sql.Schema.Table.suggestion: nothing for a check that isn't read, or whose line might not mean the same or not check" :=
  let suggested := Sql.CheckText.Tests.trips.suggestion "c"
  [ -- Not one of the forms.
    "CHECK (((m > 0) OR (m < 10)))",
    "CHECK ((NOT (m > 0)))",
    "CHECK ((length(tx) > 0))",
    "CHECK (((m % (2)::bigint) = 0))",
    "CHECK (((m + 1) > 3))",
    "CHECK (((- m) > 3))",
    "CHECK (((m > 0) IS TRUE))",
    "CHECK ((m IS NOT NULL))",
    "CHECK ((m = ANY (ARRAY[(1)::bigint, (2)::bigint])))",
    "CHECK (((m)::numeric > 0.5))",
    "CHECK (((m)::numeric > '99999999999999999999'::numeric))",
    "CHECK ((tx ~~ 'a%'::text))",
    "CHECK (flag)",
    "CHECK ((flag = true))",
    -- One part of it isn't, or lists words.
    "CHECK (((m > 0) AND (length(tx) > 0)))",
    "CHECK (((m > 0) AND (tx = ANY (ARRAY['b'::text, 'c'::text]))))",
    -- The order of texts is the database's own; numbers compared as texts aren't in theirs.
    "CHECK ((tx < 'a'::text))",
    "CHECK ((tx > (code)::text))",
    "CHECK (((m)::text < (i)::text))",
    -- A column the table doesn't have or of another kind, and names no field has.
    "CHECK ((gone > 0))",
    "CHECK ((began > m))",
    "CHECK ((test > 0))",
    "CHECK ((\"Odd Name\" > 3))",
    -- Two names in one place, and a comparison with itself.
    "CHECK ((\"row\" < m))",
    "CHECK ((m = m))",
    "CHECK ((1 < 2))"
  ].all
    (check => suggested check == None)

--| The lines suggested above, as a program has them: they check.
@[sql]
type Sql.CheckText.Tests.Trip = {
  id: Nat,
  m: Nat,
  i: Int,
  n: Option Nat,
  o: Option Nat,
  tx: Text,
  role: Option Text,
  began: Instant,
  ended: Option Instant
}

type Sql.CheckText.Tests.Fleet = { trips: List Sql.CheckText.Tests.Trip }

def Sql.CheckText.Tests.declared: Sql.Table Sql.CheckText.Tests.Fleet Sql.CheckText.Tests.Trip :=
  Sql.table .trips (key := .id)
    |> .withCheck "a" (row => row.m ≥ 1 && row.m ≤ 10)
    |> .withCheck "b" (row => row.i > -5)
    |> .withCheck "c" (row => row.n.all (n => row.o.all (o => n != o)))
    |> .withCheck "d" (row => row.ended.all (ended => row.began < ended))
    |> .withCheck "e" (row => row.role.all (role => role != "a") && row.m != 13)
    |> .withCheck "f" (row => row.n.all (n => n > 0) && row.tx != "x AND \"y\"")
    |> .withCheck "g" (.o.all (o => o > 0))

test "Sql.Schema.Table.suggestion: a declared line takes the rows the check takes" :=
  let table := Sql.CheckText.Tests.declared
  let fits := (row: Sql.CheckText.Tests.Trip) => (table.broken row).isNone
  let trip: Sql.CheckText.Tests.Trip :=
    { id = 1, m = 1, i = -4, n = Some 2, o = Some 3, tx = "", role = None, began = Instant.ofSeconds 10, ended = None }
  fits trip
    ∧ fits { trip | n = None }
    ∧ fits { trip | o = None }
    ∧ !(fits { trip | o = Some 2 })
    ∧ !(fits { trip | ended = Some trip.began })
    ∧ !(fits { trip | role = Some "a" })
    ∧ !(fits { trip | m = 11 })
    ∧ !(fits { trip | o = Some 0 })
