import Std (List, Nat, Option, Result, SafeInt, SafeNat, Sql, Text)

-- Columns of types that are not the database's own: numbers that JSON can
-- hold exactly (`SafeNat`, `SafeInt`), and a type of the program's own,
-- held as the number inside it.

type JobId = new Nat

instance JobId.plain: Sql.Plain JobId := Sql.Plain.through (.value) JobId (id => byComputing)

instance JobId.stored: Sql.Stored JobId := Sql.Stored.ofPlain

-- With no column of an `Option Pounds`, one line is enough.
type Pounds = new SafeNat

instance Pounds.stored: Sql.Stored Pounds := Sql.Stored.through (.value) Pounds (price => byComputing)

type Job = {
  id: JobId,
  after: Option JobId,
  price: Pounds,
  minutes: SafeNat,
  drift: SafeInt
}

type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job :=
  Sql.table "jobs"
    (.jobs)
    (Sql.Shape.of (id after price minutes drift => { id, after, price, minutes, drift })
      |> .with (.id)
      |> .with (.after)
      |> .with (.price)
      |> .with (.minutes)
      |> .with (.drift))
    (key := (.id))

test "a value of the program's own type is sent as the number inside it" :=
  (Jobs.table.all |> .whereIs (.id) (JobId 7) |> .where (.after) Sql.notNull).statement
    == {
      text = "select \"id\", \"after\", \"price\", \"minutes\", \"drift\" from \"jobs\" where (\"id\" = $1) and (\"after\" is not null)",
      values = [Sql.Value.Whole 7]
    }

--| What the program reads of a row with these numbers in it, all of them
--| `bigint`.
def readRow (minutes drift: Text): Result (Text, Text) Text :=
  let cell := (name: Text) (text: Option Text) => ({ name, number = 20, text }: Sql.Cell)
  match Jobs.table.read [
    cell "id" (Some "7"),
    cell "after" None,
    cell "price" (Some "12"),
    cell "minutes" (Some minutes),
    cell "drift" (Some drift)
  ] with
    | Ok job => Ok (job.minutes.value.toText, job.drift.value.toText)
    | Err unread => Err unread.words

test "a number outside the type's range is not read, and never read as another" :=
  readRow "9007199254740991" "-9007199254740991" == Ok ("9007199254740991", "-9007199254740991")
    ∧ readRow "9007199254740992" "0" == Err "jobs.minutes: a value outside the range of SafeNat, the type here"
    ∧ readRow "-1" "0" == Err "jobs.minutes: a value outside the range of SafeNat, the type here"
    ∧ readRow "0" "-9007199254740992" == Err "jobs.drift: a value outside the range of SafeInt, the type here"

--| Whatever the job, the cells written for it are read back as it.
theorem Jobs.readBack ∀ (job: Job): Jobs.table.read (Jobs.table.columns.map (.cell job)) = Ok job :=
  Jobs.table.readWritten job
