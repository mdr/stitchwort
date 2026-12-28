-- For crates/cli/tests/tools/audit.rs: what a program's own instance says of
-- the database, and a program that asks the database itself. Each theorem but
-- the last ones is false of PostgreSQL (docs/reviews/SW-8382-instances.md).
import Std (Date, DecEq, Fail, FieldOf, IO, Instant, Int, List, Nat, Option, Ord, Result, Sql, Text)
import Std.Sql.Answer (Broken, Cells, Known)
import Std.Sql.Way (Kept)

type Minutes = new Int

--| Held negated.
instance Minutes.plain: Sql.Plain Minutes :=
  Sql.Plain.through (time => 0 - time.value) (held => Minutes (0 - held)) (time => arithmetic)

instance Minutes.stored: Sql.Stored Minutes := Sql.Stored.ofPlain

type Local = new Instant

instance Local.stored: Sql.Stored Local := Sql.Stored.through (.value) Local (at => byComputing)

type Name = new Text

instance Name.stored: Sql.Stored Name := Sql.Stored.through (.value) Name (name => byComputing)

type Place = new Nat

instance Place.stored: Sql.Stored Place := Sql.Stored.through (.value) Place (place => byComputing)

instance Place.ranked: Sql.Ranked Place := Sql.Ranked.through (.value) (place => byComputing)

@[sql]
type Task = {
  id: Nat,
  took: Minutes,
  rest: Option Minutes,
  began: Local,
  name: Name,
  note: Text,
  aside: Option Text,
  place: Place
}

type Work = { tasks: List Task }

def tasks: Sql.Table Work Task := Sql.table .tasks (key := .id)

def task (id: Nat) (took: Int) (name: Text): Task := {
  id,
  took = Minutes took,
  rest = Some (Minutes took),
  began = Local { sinceEpoch = 84600000000 },
  name = Name name,
  note = name,
  aside = Some name,
  place = Place id
}

def work: Work := { tasks = [task 1 2 "Zoe", task 2 3 "ann"] }

instance Minutes.ranked: Sql.Ranked Minutes := { rank = time => (0, [time.value]) }

theorem ranked: ((tasks.all.orderBy .took).run work).map .id = [1, 2] := byComputing

theorem throughOption: ((tasks.all.orderBy .rest).run work).map .id = [1, 2] := byComputing

instance Minutes.numeric: Sql.Numeric Minutes := { amount = time => Some time.value }

theorem numeric: (tasks.all.total (Sql.the .took).sumOrZero).run work = 5 := byComputing

instance Minutes.extremal: Sql.Extremal Minutes Int := { present = time => Some time.value }

theorem extremal: (tasks.all.total (Sql.the .took).greatest).run work = Some 3 := byComputing

instance Local.dated: Sql.Dated Local Date :=
  { day = at => ({ sinceEpoch = at.value.sinceEpoch + 3600000000 }: Instant).date, onDay = at _ => at }

theorem dated: ((tasks.all.whereThat ((Sql.dayOf .began).passes (Sql.is ({ days = 1 }: Date)))).run work).length = 2 :=
  byComputing

instance Name.worded: Sql.Worded Name := { words = name => Some name.value.toAsciiLower }

theorem worded: ((tasks.all.ordered (Sql.byCodePoint .name).ascending).run work).map .id = [2, 1] := byComputing

--| Greatest first, whatever the type.
def backwards (place: a → Int): Sql.Ranked a := { rank = x => (0, [0 - place x]) }

theorem byName: ((tasks.all.orderBy [ranked := backwards .toInt] .id).run work).map .id = [2, 1] := byComputing

theorem inStatement: ((tasks.all.orderBy [ranked := { rank = id => (0, [0 - id.toInt]) }] .id).run work).map .id
      = [2, 1] :=
  byComputing

-- A text column is sorted by its own collation: under en_US, 2 comes first.
theorem borrowed: ((tasks.all.orderBy [ranked := Sql.Worded.ranked [a := Text]] .note).run work).map .id = [1, 2] :=
  byComputing

def codePoints: Sql.Ranked Text := Sql.Worded.ranked

theorem borrowedByName: ((tasks.all.orderBy [ranked := codePoints] .note).run work).map .id = [1, 2] := byComputing

instance Minutes.addend: Sql.Addend Minutes Int := Sql.Addend.of (.value)

def twice: Sql.Expr Task Int := (Sql.the .took).plus (Sql.the .took)

theorem added: work.tasks.map twice.column.get = [4, 6] := byComputing

--| Says that no note is null, so that the pages leave the nulls out.
def notes: Sql.ByCodePoint Task (Option Text) := { Sql.byCodePoint .aside | nullable = False }

theorem updated: ((tasks.all.ordered notes.ascending).run work).map .id = [1, 2] := byComputing

def count: {Sql Work, Fail} Nat := match Sql.ask { text = "select 1", values = [] } with
  | Known _ _ => 42
  | Cells _ _ => 1
  | Broken why => Fail.fail why

theorem asked: (Sql.onModel work Kept (() => Fail.toResult (() => count))).snd = Ok 42 := byComputing

-- `Minutes` are held negated (`Minutes.stored`), and these say that they aren't.
def straight: Sql.Stored Minutes := Sql.Stored.through (.value) Minutes (time => byComputing)

theorem compared: ((tasks.all.whereIs [stored := straight] .took (Minutes 2)).run work).map .id = [1] := byComputing

def shortFirst: Sql.Ranked Minutes := Sql.Ranked.through [stored := straight] (.value) (time => byComputing)

theorem rankedThrough: ((tasks.all.orderBy [ranked := shortFirst] .took).run work).map .id = [1, 2] := byComputing

def tookTwo: Sql.Query Work Task :=
  let stored: Sql.Stored Minutes := straight
  tasks.all.whereIs .took (Minutes 2)

theorem byLet: (tookTwo.run work).map .id = [1] := byComputing

def straightPlain: Sql.Plain Minutes := Sql.Plain.through (.value) Minutes (time => byComputing)

def restTwo: Sql.Query Work Task :=
  tasks.all.whereIs [stored := Sql.Stored.option [plain := straightPlain]] .rest (Some (Minutes 2))

theorem byPlain: (restTwo.run work).map .id = [1] := byComputing

--| The tasks with a value in a column, whatever its type.
def having [auto stored: Sql.Stored a] [auto eq: DecEq a] (of: FieldOf Task a) (x: a): Sql.Query Work Task :=
  tasks.all.whereIs of x

theorem byGeneric: ((having [stored := straight] .took (Minutes 2)).run work).map .id = [1] := byComputing

-- The compiler keeps the body of an opaque definition in one of its own, which
-- isn't named beside it.
opaque def tookTwoHidden: Sql.Query Work Task := tasks.all.whereIs [stored := straight] .took (Minutes 2)

theorem byOpaque: (tookTwoHidden.run work).map .id = [1] unfolding tookTwoHidden := byComputing

-- `min` and `max` are by the database's own order.
theorem turned: (tasks.all.total ((Sql.the .id).least [ordered := Ord.reverse])).run work = Some 2 := byComputing

--| The greatest of a column, by an order that the caller may give.
def most [auto extremal: Sql.Extremal a b] [auto ordered: Ord b] [auto plain: Sql.Plain b] (of: FieldOf Task a):
    Option b :=
  (tasks.all.total (Sql.the of).greatest).run work

def mostOf [auto extremal: Sql.Extremal a b] [auto ordered: Ord b] [auto plain: Sql.Plain b] (of: FieldOf Task a):
    Option b :=
  let order: Ord b := ordered
  most of

theorem turnedThrough: mostOf [ordered := Ord.reverse] .id = Some 1 := byComputing

-- The library's own instances and reads, and what is said of every instance.
theorem plain: ((tasks.all.orderBy .id).run work).map .id = [1, 2] := byComputing

-- The order of a number, checked, and code points, which the statement names.
theorem checked: ((tasks.all.orderBy .place).run work).map .id = [1, 2] := byComputing

theorem byCodePoint: ((tasks.all.ordered (Sql.byCodePoint .note).ascending).run work).map .id = [1, 2] := byComputing

theorem fetched: ((Sql.onModel work Kept (() => Fail.toResult (() => tasks.all.fetch))).snd.map .length) = Ok 2 :=
  byComputing

theorem stored: ((tasks.all.where .took (Sql.is (Minutes 3))).run work).map .id = [2] := byComputing

-- The instance that is found, whatever calls for it, and one that is any.
theorem generic: ((having .took (Minutes 2)).run work).map .id = [1] := byComputing

def asFound: Sql.Stored Minutes := Minutes.stored

theorem sameByName: ((having [stored := asFound] .took (Minutes 2)).run work).map .id = [1] := byComputing

def havingSome [auto plain: Sql.Plain a] [auto eq: DecEq a] (of: FieldOf Task (Option a)) (x: a): Sql.Query Work Task :=
  tasks.all.whereIs of (Some x)

theorem genericOption: ((havingSome .rest (Minutes 2)).run work).map .id = [1] := byComputing

theorem anyStored ∀ (a: Type) [auto stored: Sql.Stored a] [auto eq: DecEq a] (of: FieldOf Task a) (x: a):
    having of x = tasks.all.whereIs of x :=
  byComputing

theorem anyRanked ∀ (a: Type) [auto ranked: Sql.Ranked a] (x: a): ranked.rank x = ranked.rank x := byComputing

-- The order that is found, by its name too, and one that is any.
theorem least: mostOf .id = Some 2 := byComputing

theorem leastByName: (tasks.all.total ((Sql.the .id).least [ordered := Int.instOrd])).run work = Some 1 := byComputing

-- An order that no database is asked for.
theorem elsewhere: List.minimum [ord := Ord.reverse] [1, 2] = Some 2 := byComputing

def main (): {IO} () :=
  let longest := (tasks.all.total (Sql.the .took).greatest).run work
  let asked := (Sql.onModel work Kept (() => Fail.toResult (() => count))).snd
  IO.print "${((tasks.all.orderBy .took).run work).length}, ${longest}, ${asked.isOk}"
