import Sql.Value (Null, Words, Whole, Flag, Moment, Day)
import Sql.Kind (TextKind, IntegerKind, BooleanKind, InstantKind, DateKind)
import Sql.Piece (Raw, Hole)
import Sql.Clash (Taken, Missing, StillUsed, CantHold, IsMade, NotMade, NoSuchRow, CheckFails)
import Sql.Unheld (OutsideBigint, HasU0000, OutsideYears, WordOfAnother, OwnRule)
import Sql.Wrong (NoColumn, Named, Typed, IsNull, Negative, Unreadable, OutOfReach, OutOfRange, NotAWord, Extra, NotOne)

--| `Sql`: a database's tables, queries and writes as values. Each query
--| and write holds two things: the statement that would be sent (names
--| quoted, values as numbered placeholders, never in the text) and what it
--| means, a pure function on a model of the database, so a test needs no
--| database and a theorem can say what a query answers or what a write
--| keeps true. Nothing here talks to a database: sending a statement is a
--| later step, and that a database agrees with the model is tested, not
--| proved.
--|
--|   import Std (Sql)
--|
--|   @[sql]
--|   type Courier = { id: Nat, name: Text }
--|
--|   type Depot = { couriers: List Courier }
--|
--|   def Couriers.table: Sql.Table Depot Courier := Sql.table .couriers (key := .id)
--|
--|   def named (name: Text): Sql.Ordered Depot Courier Courier :=
--|     Couriers.table.all |> .whereIs (.name) name |> .orderBy (.id)
--|
--|   def depot: Depot := { couriers = [{ id = 8, name = "Hare" }, { id = 7, name = "Swift" }] }
--|
--|   test "what is sent, and what it means" :=
--|     (named "Swift").statement.text == "select \"id\", \"name\" from \"couriers\" where \"name\" = $1 order by \"id\""
--|       ∧ ((named "Swift").run depot).map .id == [7]
--|
--|   test "a key already there is a value, and nothing is saved" :=
--|     (Couriers.table.insert { id = 7, name = "Tortoise" }).leaves depot == depot
--|
--|   test "a row a database sent is read into the record" :=
--|     (named "Swift").answer [("id", 20), ("name", 25)] [[Some "7", Some "Swift"]] == Ok [{ id = 7, name = "Swift" }]
--|
--| **Writing a table.** A column is written as the row's field, `.id`,
--| and nothing is declared for it: its name in the database is the
--| field's, and it is read and replaced as the field is ([`FieldOf`]). A
--| [`Sql.Table`], made with [`Sql.table`], says where its rows are in
--| the model (the model's field, which names the table too) and its key.
--| Its columns are the fields of the row's record, which is marked
--| `@[sql]`, or are written by hand as a shape ([`Sql.Shape.columns`];
--| that making a record from its own columns gives it back is checked, so
--| a shape that lists two in the wrong order is refused). Pipes add
--| unique constraints, a made
--| column and references. Build a query from `table.all`
--| with `where`, `whereIs`, `orderBy`, `thenBy` and `limit`. A condition
--| is a test of one value ([`Sql.Test`]: `Sql.is x`, `Sql.atLeast x`,
--| `Sql.atMost x`, `Sql.lessThan x`, `Sql.moreThan x`, `Sql.isNull`,
--| `Sql.notNull`, `Sql.contains part`, `Sql.startsWith part`, the same
--| ignoring case, and `Sql.isIn xs`, with its `not`) put on a
--| field: `.where (.owner) (Sql.is owner)`, or on its own `(Sql.is
--| owner).on (.owner)`, joined to others with `not`, `and` and `or`. A
--| write is built with `insert`, `change`, `insertOrChange`, `set` and `delete` (the last
--| two take a field and a test as `where` does, or a condition as
--| `setThat` and `deleteThat`), joined by `then`. One of these that
--| matches no row is saved, having changed nothing; `changeExisting`,
--| `setExisting` and `deleteExisting` are refused then.
--| [`Sql.Table.faults`] compares a table with the database's schema.
--|
--| **What the model is honest about.**
--|
--| - *Order.* The model's rows are a list, but a query's meaning is not
--|   that list: it is [`Sql.Query.Allows`], every answer a database may
--|   give, which without `orderBy` is the rows in any order. A theorem
--|   about a query is stated for every allowed answer. `run` gives one of
--|   them, for tests.
--| - *Ties.* With `orderBy`, rows equal in every ordering column may come
--|   either way round (`Sql.Ordered.Allows`), so a `limit` may cut
--|   either of them.
--| - *Nulls.* A column that may be null is an `Option`. A comparison with
--|   a null is unknown, and `where` keeps only rows whose condition is
--|   true, so a null row passes neither a condition nor its `not`.
--| - *Keys.* Rows clash on a key only when their values are equal and not
--|   null: any number of rows may hold a null in a unique column.
--| - *Constraints.* A write is judged on the state it would leave, as a
--|   database judges at a statement's end; a refusal is a value,
--|   [`Sql.Clash`], and a refused `then` saves nothing.
--| - *Rules about one row.* SQL's `check` is a function of the row here
--|   ([`Sql.Table.withCheck`]), which the program itself runs before it writes.
--|   That it says what the database's check says is the author's word.
--|
--| **The other files.** `Sql/Join.sw`: joins of two queries, `whereAny`
--| and `whereNone` along a link, chosen columns (`Sql.Choice`), and
--| order with a limit (`Sql.Ordered`, from `orderBy`). `Sql/Totals.sw`:
--| counts, sums, least and greatest, overall and for each group.
--| `Sql/Paging.sw`: the rows after a place in an order, a page at a time.
--| `Sql/Schema.sw`: a table compared with the database's schema.
--| `Sql/Arithmetic.sw`: the sum and the difference of two numbers of a row.
--| `Sql/WithTotals.sw`: each row with totals of the rows of other tables that
--| go with it (`Sql.WithTotals`).
--| `Sql/Times.sw`: the text of a moment and of a day.
--| `Sql/Made.sw`: an insert whose key the database makes (`Sql.Add`).
--| `Sql/Existing.sw`: a write that must find a row.
--| `Sql/InsertOrChange.sw`: a row added, or put in the place of the one
--| with its key.
--| `Sql/Search.sw`: the tests of a text (contains, starts with, ignoring
--| case) and `Sql.isIn`, with their laws.
--| `Sql/Checked.sw`: a table's rules about one row, as facts for a proof.
--| `Sql/Laws.sw`, `Sql/ComparisonLaws.sw`, `Sql/JoinLaws.sw`,
--| `Sql/MadeLaws.sw`, `Sql/ExistingLaws.sw`, `Sql/InsertOrChangeLaws.sw`,
--| `Sql/PagingLaws.sw` (the
--| pages are the list) and `Sql/PagingKeys.sw` (an order that ends in the
--| table's key leaves no two rows level): the theorems. What a
--| comparison keeps is said by a law named for it and the column's type:
--| `Sql.lessThanHoldsInstant`, and `Sql.notLessThanHoldsInstant` of its
--| opposite.
--|
--| The theorems to lean on by name are in `Sql/Laws.sw`:
--| [`Sql.Query.whereSound`], [`Sql.Query.whereMeans`],
--| `Sql.Ordered.allowedFrom`, [`Sql.Table.insertSaved`],
--| [`Sql.Table.insertTaken`], [`Sql.Write.thenSaved`],
--| [`Sql.Write.refusedLeaves`] and [`Sql.Unique.keptApart`].
-- docs/proposals/sql-library.md is the design; database-approaches.md
-- (approach 3) the evidence. D4201-D4203.

--| A value as a database is sent it: null, text, a whole number, a truth
--| value, a moment or a day. Values travel beside a statement's text, never inside it.
type Sql.Value =
  | Null
  | Words (text: Text)
  | Whole (number: Int)
  | Flag (flag: Bool)
  | Moment (instant: Instant)
  | Day (date: Date)

--| What a column holds: text, whole numbers, truth values, moments
--| ([`Instant`]) or days ([`Date`]).
type Sql.Kind = | TextKind | IntegerKind | BooleanKind | InstantKind | DateKind

--| Every kind there is ([`Sql.Kind.allAre`]).
def Sql.Kind.all: List Sql.Kind := [TextKind, IntegerKind, BooleanKind, InstantKind, DateKind]

--| No kind is missing from [`Sql.Kind.all`].
theorem Sql.Kind.allAre ∀ (kind: Sql.Kind): kind ∈ Sql.Kind.all := cases

--| The kind's name in SQL: `text`, `bigint`, `boolean`, `timestamptz` or
--| `date`.
def Sql.Kind.name: (kind: Sql.Kind) → Text
  | TextKind => "text"
  | IntegerKind => "bigint"
  | BooleanKind => "boolean"
  | InstantKind => "timestamptz"
  | DateKind => "date"

--| The kind's type as PostgreSQL's catalogue spells it, when it holds
--| all that the kind does: a `timestamp(3) with time zone` is of the kind
--| `timestamptz` and holds less.
def Sql.Kind.catalogued: (kind: Sql.Kind) → Text
  | InstantKind => "timestamp with time zone"
  | kind => kind.name

--| A written value as a database sends it back: null, or its text. A
--| whole number comes as its digits, a truth value as `t` or `f`, a moment as
--| `2026-12-24 14:08:01.5+00` and a day as `2026-12-24`.
def Sql.Value.sent: (value: Sql.Value) → Option Text
  | Null => None
  | Words text => Some text
  | Whole number => Some number.toText
  | Flag flag => Some (if flag then "t" else "f")
  | Moment instant => Some (Sql.Times.moment instant)
  | Day date => Some (Sql.Times.day date)

--| What was wrong with a column of a row a database sent. It never holds
--| the value itself, which may be private, but for `NotAWord`: the text
--| `found` in a column that should hold one of `words` ([`Spelling`]).
type Sql.Wrong =
  | NoColumn
  | Named (found: Text)
  | Typed (expected: Sql.Kind) (number: Nat)
  | IsNull
  | Negative
  | Unreadable
  | OutOfReach (kind: Sql.Kind)
  | OutOfRange (held: Text)
  | NotAWord (found: Text) (words: List Text)
  | Extra
  | NotOne (rows: Nat)

--| Why a database can't hold a value in a column:
--|
--| - `OutsideBigint`: a whole number below -2^63 or above 2^63 - 1;
--| - `HasU0000`: a text with the character U+0000 in it;
--| - `OutsideYears`: a moment or a day outside the years 1 to 9999, in UTC;
--| - `WordOfAnother`: `word`, one of the known words of a
--|   [`Spelling.Open`], held by the constructor for the other words
--|   (`Other "pending"`). It would be read back as the known value, so the
--|   value should be made with the spelling's `read`;
--| - `OwnRule`: what a type of a program's own says of the values it
--|   refuses ([`Sql.Plain`]'s `unheld`).
--|
--| It never holds the value itself, which may be private. `word` is one the
--| program lists. A `rule` is shown as it is, so it shouldn't hold the value.
type Sql.Unheld =
  | OutsideBigint
  | HasU0000
  | OutsideYears
  | WordOfAnother (word: Text)
  | OwnRule (rule: Text)

--| The reason in words, as a log has it after the table and the column.
def Sql.Unheld.words: (unheld: Sql.Unheld) → Text
  | OutsideBigint => "a number outside `bigint`, which goes from -2^63 to 2^63 - 1"
  | HasU0000 => "a text with the character U+0000, which no database's text can hold"
  | OutsideYears => "a time outside the years 1 to 9999 in UTC"
  | WordOfAnother word =>
    "${Show.quoteText word} is the word of another value and would be read back as that one: make the value from its word with the spelling's `read`"
  | OwnRule rule => rule

--| Whether a text is one a database can hold: it has no U+0000.
def Sql.fitsText (text: Text): Bool := !(text.any (.toNat == 0))

--| Whether a whole number is one `bigint` holds: from -2^63 to 2^63 - 1.
def Sql.fitsBigint (number: Int): Bool := Int.neg 9223372036854775808 ≤ number && number ≤ 9223372036854775807

--| The reason, unless the value fits: `HasU0000.unless (Sql.fitsText text)`.
def Sql.Unheld.unless (why: Sql.Unheld) (fits: Bool): Option Sql.Unheld := if fits then None else Some why

--| There is no reason exactly when the value fits.
theorem Sql.Unheld.unlessNone ∀ (why: Sql.Unheld) (fits: Bool): (why.unless fits).isNone = fits := match fits with
  | True => byComputing
  | False => byComputing

--| The type number a database gives a column of this kind when the
--| library made it: `text` 25, `bigint` 20, `boolean` 16, `timestamptz`
--| 1184, `date` 1082.
def Sql.Kind.number: (kind: Sql.Kind) → Nat
  | TextKind => 25
  | IntegerKind => 20
  | BooleanKind => 16
  | InstantKind => 1184
  | DateKind => 1082

--| Whether a column with this type number is read as the kind: `text`
--| and `varchar` (25, 1043) as text, `smallint`, `integer` and `bigint`
--| (21, 23, 20) as whole numbers, `boolean` (16) as truth values,
--| `timestamptz` (1184) as moments, `date` (1082) as days. A `timestamp`
--| (1114) is none of them: it is a clock on some wall, and which moment it
--| means depends on where the wall is.
def Sql.Kind.takes: (kind: Sql.Kind) → (number: Nat) → Bool
  | TextKind, number => number == 25 || number == 1043
  | IntegerKind, number => number == 20 || number == 21 || number == 23
  | BooleanKind, number => number == 16
  | InstantKind, number => number == 1184
  | DateKind, number => number == 1082

--| A type a column that is never null can hold: `Text`, `Nat`, `Int`,
--| `Bool`, `Instant` and `Date`. `write` is the value sent and `text` the text a database sends
--| back for it; `read` reads such a text; `unheld` says why a database
--| can't hold the value, and is `None` for one that it can. The laws: what
--| is written comes back as `text`, and reading that gives the value again.
--| Leave the instance to be found, as [`Sql.Stored`] says.
@[audit.given]
interface Sql.Plain (a: Type) = {
  kind: Sql.Kind,
  write: a → Sql.Value,
  text: a → Text,
  read: Text → Result a Sql.Wrong,
  unheld: a → Option Sql.Unheld,
  sentAs: ∀ (x: a) => (write x).sent = Some (text x),
  back: ∀ (x: a) => read (text x) = Ok x
}

--| Whether a database can hold the value.
def Sql.Plain.fits (plain: Sql.Plain a) (x: a): Bool := (plain.unheld x).isNone

--| Text. A database can't hold the character U+0000, so a text with one
--| doesn't fit.
instance Sql.Plain.ofText: Sql.Plain Text := {
  kind = TextKind,
  write = text => Words text,
  text = text => text,
  read = text => Ok text,
  unheld = HasU0000.unless ∘ Sql.fitsText,
  sentAs = text => byComputing,
  back = text => byComputing
}

--| A whole number, as `bigint`.
instance Sql.Plain.ofInt: Sql.Plain Int := {
  kind = IntegerKind,
  write = number => Whole number,
  text = .toText,
  read = text =>
    match text.toInt with
      | Some number => Ok number
      | None => Err Unreadable,
  unheld = OutsideBigint.unless ∘ Sql.fitsBigint,
  sentAs = number => byComputing,
  back = number => rewrite Text.toIntToText number
}

--| A natural number, as `bigint`. A negative number in the column is
--| not read as one.
instance Sql.Plain.ofNat: Sql.Plain Nat := {
  kind = IntegerKind,
  write = n => Whole n.toInt,
  text = .toInt.toText,
  read = text =>
    match text.toInt with
      | Some number =>
        match number.toNatChecked with
          | Some n => Ok n
          | None => Err Negative
      | None => Err Unreadable,
  unheld = n => OutsideBigint.unless (Sql.fitsBigint n.toInt),
  sentAs = n => byComputing,
  back = n => rewrite Text.toIntToText n.toInt
}

--| A truth value, sent back as `t` or `f`.
instance Sql.Plain.ofBool: Sql.Plain Bool := {
  kind = BooleanKind,
  write = flag => Flag flag,
  text = flag => if flag then "t" else "f",
  read = match
    | "t" => Ok True
    | "f" => Ok False
    | _ => Err Unreadable,
  unheld = flag => None,
  sentAs = flag => byComputing,
  back = flag => cases
}

--| A moment, as `timestamptz`, to the microsecond, which is as fine as
--| the database's. Moments of the years 1 to 9999 fit. What else the
--| database can hold (`infinity`, a year before 1 or after 9999) is not
--| read.
instance Sql.Plain.ofInstant: Sql.Plain Instant := {
  kind = InstantKind,
  write = instant => Moment instant,
  text = Sql.Times.moment,
  read = text =>
    match Sql.Times.readMoment text with
      | Some instant => Ok instant
      | None => Err (OutOfReach InstantKind),
  unheld = OutsideYears.unless ∘ Sql.Times.momentFits,
  sentAs = instant => byComputing,
  back = instant => rewrite Sql.Times.readMomentBack instant
}

--| A day, as `date`. Days of the years 1 to 9999 fit, and `infinity` or
--| another year in the column is not read.
instance Sql.Plain.ofDate: Sql.Plain Date := {
  kind = DateKind,
  write = date => Day date,
  text = Sql.Times.day,
  read = text =>
    match Sql.Times.readDay text with
      | Some date => Ok date
      | None => Err (OutOfReach DateKind),
  unheld = OutsideYears.unless ∘ Sql.Times.dayFits,
  sentAs = date => byComputing,
  back = date => rewrite Sql.Times.readDayBack date
}

--| A whole number of at most 2^53 - 1, as `bigint`. A column can hold
--| larger ones and negative ones: such a value is not read
--| (`OutOfRange`), never read as another number.
instance Sql.Plain.ofSafeNat: Sql.Plain SafeNat := {
  kind = IntegerKind,
  write = n => Whole n.value.toInt,
  text = .value.toInt.toText,
  read = text =>
    match text.toInt with
      | Some number =>
        match number.toNatChecked.flatMap SafeNat.ofNat with
          | Some n => Ok n
          | None => Err (OutOfRange "SafeNat")
      | None => Err Unreadable,
  unheld = n => None,
  sentAs = n => byComputing,
  back = n => rewrite Text.toIntToText n.value.toInt, SafeNat.ofNatOfValue n
}

--| A whole number from -(2^53 - 1) to 2^53 - 1, as `bigint`. A value of
--| the column past either end is not read (`OutOfRange`).
instance Sql.Plain.ofSafeInt: Sql.Plain SafeInt := {
  kind = IntegerKind,
  write = n => Whole n.value,
  text = .value.toText,
  read = text =>
    match text.toInt with
      | Some number =>
        match SafeInt.ofInt number with
          | Some n => Ok n
          | None => Err (OutOfRange "SafeInt")
      | None => Err Unreadable,
  unheld = n => None,
  sentAs = n => byComputing,
  back = n => rewrite Text.toIntToText n.value, SafeInt.ofIntOfValue n
}

--| A type of your own over a plain one, held in a column as that one is:
--| [`Sql.Stored.through`], for a column that may be null as well, since
--| an `Option` of the type is a column when the type is `Sql.Plain`.
--|
--|   import Std (Nat, Sql)
--|
--|   type ClubId = new Nat
--|   instance ClubId.plain: Sql.Plain ClubId := Sql.Plain.through (.value) ClubId (id => byComputing)
--|   instance ClubId.stored: Sql.Stored ClubId := Sql.Stored.ofPlain
def Sql.Plain.through [auto plain: Sql.Plain b] (to: a → b) (from: b → a)
    (same: ∀ (x: a) => from (to x) = x):
    Sql.Plain a :=
  {
    kind = plain.kind,
    write = plain.write ∘ to,
    text = plain.text ∘ to,
    read = text => (plain.read text).map from,
    unheld = plain.unheld ∘ to,
    sentAs = x => plain.sentAs (to x),
    back = x => rewrite plain.back (to x) then (rewrite same x)
  }

--| A type a column can hold: a [`Sql.Plain`] type, or an `Option` of one
--| for a column that may be null (so there is no column of an `Option`
--| of an `Option`). `read` reads what a database sends back, a text or
--| null, and `back` is the law that what is written is read back.
--|
--| A table's column is written and read by the instance that is found for its
--| type. Leave `stored` to be found in a query too: `.whereIs [stored :=
--| otherWay] .count 1` sends what `otherWay` writes, which is not what the
--| column holds, while the model still finds the rows with 1. `stitchwort
--| audit` names a definition that gives another than the one found, under the
--| theorems that rest on it. It doesn't list an instance that is found, whose
--| `kind` and `unheld` are your word.
@[audit.given]
interface Sql.Stored (a: Type) = {
  kind: Sql.Kind,
  nullable: Bool,
  write: a → Sql.Value,
  read: Option Text → Result a Sql.Wrong,
  unheld: a → Option Sql.Unheld,
  back: ∀ (x: a) => read (write x).sent = Ok x
}

--| Whether a database can hold the value in a column of its type.
def Sql.Stored.fits (stored: Sql.Stored a) (x: a): Bool := (stored.unheld x).isNone

--| A plain type as a column that is never null: a null there is not read.
def Sql.Stored.ofPlain [auto plain: Sql.Plain a]: Sql.Stored a := {
  kind = plain.kind,
  nullable = False,
  write = plain.write,
  read = match
    | Some text => plain.read text
    | None => Err IsNull,
  unheld = plain.unheld,
  back = x => rewrite plain.sentAs x then plain.back x
}

instance Sql.Stored.text: Sql.Stored Text := Sql.Stored.ofPlain

instance Sql.Stored.nat: Sql.Stored Nat := Sql.Stored.ofPlain

instance Sql.Stored.int: Sql.Stored Int := Sql.Stored.ofPlain

instance Sql.Stored.bool: Sql.Stored Bool := Sql.Stored.ofPlain

instance Sql.Stored.instant: Sql.Stored Instant := Sql.Stored.ofPlain

instance Sql.Stored.date: Sql.Stored Date := Sql.Stored.ofPlain

instance Sql.Stored.safeNat: Sql.Stored SafeNat := Sql.Stored.ofPlain

instance Sql.Stored.safeInt: Sql.Stored SafeInt := Sql.Stored.ofPlain

--| A type of your own held in a column as another type is: a value is
--| written as `to` of it and read as `from` of what the column holds.
--| `same` is the law that the way there and back changes nothing, so that
--| what is written is read back (`back`).
--|
--|   import Std (Nat, Sql)
--|
--|   type JobId = new Nat
--|   instance JobId.stored: Sql.Stored JobId := Sql.Stored.through (.value) JobId (id => byComputing)
--|
--| Every value of the other type must be one of yours. A type that takes
--| only some of them says so in its own `read`, as [`Sql.Plain.ofSafeNat`]
--| does (`OutOfRange`); a closed set of words has [`Spelling.stored`], and words
--| that may grow [`Spelling.Open.stored`]. For an `Option` of the type in a column that may be
--| null, [`Sql.Plain.through`].
def Sql.Stored.through [auto stored: Sql.Stored b] (to: a → b) (from: b → a)
    (same: ∀ (x: a) => from (to x) = x):
    Sql.Stored a :=
  {
    kind = stored.kind,
    nullable = stored.nullable,
    write = stored.write ∘ to,
    read = text => (stored.read text).map from,
    unheld = stored.unheld ∘ to,
    back = x => rewrite stored.back (to x) then (rewrite same x)
  }

instance Sql.Stored.option [auto plain: Sql.Plain a]: Sql.Stored (Option a) := {
  kind = plain.kind,
  nullable = True,
  write = match
    | Some x => plain.write x
    | None => Null,
  read = match
    | Some text => (plain.read text).map Some
    | None => Ok None,
  unheld = match
    | Some x => plain.unheld x
    | None => None,
  back = match
    | Some x => rewrite plain.sentAs x, plain.back x
    | None => byComputing
}

--| A type whose order the database and the program agree on, so that a
--| column of it can be compared and sorted by: numbers, truth values
--| (false first), moments and days (earlier first), and an `Option` of one, where a null comes after every
--| value, as it does in PostgreSQL's ascending order. A value's place is
--| a list of numbers, compared as lists are.
--|
--| `Text` has no instance, on purpose: a database's own order of text is
--| its collation's, which the model doesn't know, and the one order both
--| sides can agree on is not the dictionary's. It is asked for by name,
--| at the call: [`Sql.ByCodePoint`].
--|
--| A type of your own that is held as another type is, such as a
--| `type JobId = new Nat`, has that type's order: [`Sql.Ranked.through`]
--| gives it, and is checked.
--|
--| Any other instance for a type of your own must give the order of the
--| values as they are written in the column ([`Sql.Stored`]'s `write`), and
--| nothing checks that it does. A `Severity` held as the texts `low`, `medium` and
--| `high` can't be ranked from low to high: the database puts `high` first.
--| Hold it as a number whose order is the one you mean. `stitchwort audit`
--| names a program's own instances under the theorems that rest on them.
@[audit.byWord]
interface Sql.Ranked (a: Type) = { rank: a → (Nat, List Int) }

instance Sql.Ranked.nat: Sql.Ranked Nat := { rank = n => (0, [n.toInt]) }

instance Sql.Ranked.int: Sql.Ranked Int := { rank = n => (0, [n]) }

instance Sql.Ranked.safeNat: Sql.Ranked SafeNat := { rank = n => (0, [n.value.toInt]) }

instance Sql.Ranked.safeInt: Sql.Ranked SafeInt := { rank = n => (0, [n.value]) }

instance Sql.Ranked.bool: Sql.Ranked Bool := { rank = flag => (0, [if flag then 1 else 0]) }

instance Sql.Ranked.instant: Sql.Ranked Instant := { rank = instant => (0, [instant.sinceEpoch]) }

instance Sql.Ranked.date: Sql.Ranked Date := { rank = date => (0, [date.days]) }

instance Sql.Ranked.option [auto ranked: Sql.Ranked a]: Sql.Ranked (Option a) := {
  rank = match
    | Some x => ranked.rank x
    | None => (1, [])
}

--| A value's place in an order by [`Sql.Ranked.through`]: that of `to` of it.
-- A definition of its own, given all that `through` is: an order with a name
-- computes to a record of a call of this, which still says what the order was
-- made from, and so `Sql.Ranked.apartThrough` is found for it.
def Sql.Ranked.rankThrough [auto stored: Sql.Stored a] [auto held: Sql.Stored b] [auto ranked: Sql.Ranked b] (to: a → b)
    (same: ∀ (x: a) => (stored.kind, stored.write x) = (held.kind, held.write (to x))) (x: a):
    (Nat, List Int) :=
  ranked.rank (to x)

--| The order of a type of your own that a column holds as it holds another
--| type: that type's order. So a column of `RiderId`s can be sorted and compared
--| as one of numbers is.
--|
--|   import Std (List, Nat, Sql, byComputing)
--|
--|   type RiderId = new Nat
--|   instance RiderId.stored: Sql.Stored RiderId := Sql.Stored.through (.value) RiderId (id => byComputing)
--|   instance RiderId.ranked: Sql.Ranked RiderId := Sql.Ranked.through (.value) (id => byComputing)
--|
--|   @[sql]
--|   type Lap = { id: Nat, rider: RiderId }
--|
--|   type Race = { laps: List Lap }
--|
--|   def Laps.table: Sql.Table Race Lap := Sql.table .laps (key := .id)
--|
--|   def byRider: Sql.Ordered Race Lap Lap := Laps.table.all.orderBy .rider
--|
--| `same` says that a value `x` is written in its column just as `to x` is in
--| a column of the other type, so the database puts the two in the same
--| order. An instance made this way is no word of yours that `stitchwort
--| audit` has to name. If the other type's order is such a word, it is named.
--| Leave `stored`, `held` and `ranked` to be found: `audit` names a `stored` or
--| `held` that is another. [`Sql.Worded.ranked`] given by hand is not the
--| order that the database sorts a text column in, and `audit` names it.
def Sql.Ranked.through [auto stored: Sql.Stored a] [auto held: Sql.Stored b] [auto ranked: Sql.Ranked b] (to: a → b)
    (same: ∀ (x: a) => (stored.kind, stored.write x) = (held.kind, held.write (to x))):
    Sql.Ranked a :=
  { rank = Sql.Ranked.rankThrough to same }

--| A text's place in code point order: each character's number and one
--| more, then 0. The 0 puts a text before every longer text that starts
--| with it, and still does when every number is negated for a descending
--| order, which then puts the longer first.
def Sql.codePoints (text: Text): List Int := text.toList.map (.toNat.toInt + 1) ++ [0]

--| A type that is text in a database: `Text`, and an `Option` of it,
--| whose `None` is a null. An instance for a type of your own must give the
--| text as it is written in the column, which nothing checks.
@[audit.byWord]
interface Sql.Worded (a: Type) = { words: a → Option Text }

instance Sql.Worded.text: Sql.Worded Text := { words = text => Some text }

instance Sql.Worded.option [auto worded: Sql.Worded a]: Sql.Worded (Option a) := {
  words = match
    | Some x => worded.words x
    | None => None
}

--| The order of text by code point, which is the only order of text the
--| library gives: see [`Sql.ByCodePoint`]. A null comes last.
--|
--| A database puts a text column in this order only where the statement
--| names it, as what [`Sql.byCodePoint`] sends does. Given by hand to
--| `.orderBy` or a comparison, which name none, it is your word that the
--| column's own collation is `C`, and `stitchwort audit` lists it. A test on
--| a Mac may not show that it isn't: macOS's own `en_US.UTF-8` sorts as `C`
--| does, so the wrong order comes only from a database elsewhere, or from
--| one made with an ICU locale.
@[audit.byWord]
def Sql.Worded.ranked [auto worded: Sql.Worded a]: Sql.Ranked a := {
  rank = x =>
    match worded.words x with
      | Some text => (0, Sql.codePoints text)
      | None => (1, [])
}

--| A part of a statement being built: text the library wrote, or the
--| place of a value.
type Sql.Piece = | Raw (text: Text) | Hole (value: Sql.Value)

--| What is sent: text whose values are the placeholders `$1`, `$2`, …, and
--| the values in that order.
type Sql.Statement = { text: Text, values: List Sql.Value }

--| The statement of some pieces: each value becomes the next numbered
--| placeholder and joins `values`. No value reaches the text.
def Sql.Statement.of (pieces: List Sql.Piece): Sql.Statement :=
  pieces.foldLeft { text = "", values = [] } (soFar piece =>
    match piece with
      | Raw text => { text = soFar.text ++ text, values = soFar.values }
      | Hole value =>
        { text = soFar.text ++ "$" ++ (soFar.values.length + 1).toText, values = soFar.values ++ [value] })

--| A table's or column's name as a statement holds it: in double quotes,
--| with any double quote inside doubled, so no name can end its own
--| quoting and be read as SQL. A quoted name keeps its capitals.
def Sql.name (name: Text): Text := "\"" ++ name.replace "\"" "\"\"" ++ "\""

--| Whether PostgreSQL keeps the whole of a name. It cuts one that is
--| longer than 63 bytes of UTF-8, with a notice and no error, and two names
--| alike in their first 63 bytes are then one.
def Sql.keepsName (name: Text): Bool := name.utf8Length ≤ 63

--| The characters from the start of a text that fit in so many bytes of
--| UTF-8.
def Sql.fitting: (bytes: Nat) → (chars: List Char) → List Char
  | _, [] => []
  | bytes, [char, ..rest] =>
    let size := (Char.utf8 char).length
    if size ≤ bytes then [char, ..Sql.fitting (bytes - size) rest] else []

--| A name as PostgreSQL keeps it: its first 63 bytes, or fewer so that no
--| character is cut in two.
def Sql.cutName (name: Text): Text := if Sql.keepsName name then name else Text.fromList (Sql.fitting 63 name.toList)

--| Two different names that PostgreSQL would take for one, if there are any:
--| at least one of them is cut ([`Sql.cutName`]).
def Sql.cutAlike (names: List Text): Option (Text, Text) :=
  names.filter (name => !(Sql.keepsName name))
    |> .findMap (long =>
      let kept := Sql.cutName long
      names.find (other => other != long && Sql.cutName other == kept) |> .map (other => (long, other)))

--| What an answer's column for the field `name` is called where the
--| statement gives it a name: the field's, or for one that PostgreSQL would
--| cut ([`Sql.keepsName`]) its start and three dots. No field is called so,
--| so an `order by` a field never means the answer's column instead. Two
--| columns of one answer may be called alike: they are read in order.
def Sql.answerName (name: Text): Text :=
  if Sql.keepsName name then name else Text.fromList (Sql.fitting 60 name.toList) ++ "..."

--| Pieces joined by a separator.
def Sql.Piece.join (parts: List (List Sql.Piece)) (separator: Text): List Sql.Piece := match parts with
  | [] => []
  | [only] => only
  | [first, ..rest] => first ++ [Raw separator] ++ Sql.Piece.join rest separator

--| A column of a table whose rows are `row`, as the library holds it: its
--| name in the database, and how to read it from a row and replace it in
--| one. A program doesn't write one: it writes the row's field (`.owner`),
--| and [`Sql.column`] is the column that is. `path` is that field's name,
--| `weight.grams` for a field of a field, and `None` where no field is
--| known.
@[audit.byWord]
type Sql.Column (row: Type) (a: Type) = {
  name: Text,
  path: Option Text := None,
  get: row → a,
  put: row → a → row
}

--| The column a field is: named as the field, read and replaced as it is.
--| A field of a field (`.weight.grams`, for a shape that makes a nested
--| record from flat columns) is the column called by both names joined
--| with a dot, `weight.grams`, in the shape and in every condition alike.
def Sql.column (of: FieldOf row a): Sql.Column row a :=
  let path := Text.joinWith (of.steps.map .name) "."
  { name = path, path = Some path, get = of.get, put = of.put }

--| A column with its value's type forgotten: its name, the field it is
--| for (`path`, as in [`Sql.Column`]), its kind and whether
--| it may be null, the value it writes for a row, why a database
--| can't hold that value, if it can't (`unheld`), and, where its type takes
--| only some words ([`Spelling.stored`]), those words.
@[audit.byWord]
type Sql.Field (row: Type) = {
  name: Text,
  path: Option Text := None,
  kind: Sql.Kind,
  nullable: Bool,
  write: row → Sql.Value,
  unheld: row → Option Sql.Unheld,
  words: () → List Text := () => []
}

--| The words a column of the type takes, if it takes only some
--| ([`Spelling.stored`]), and none otherwise. The type's `read` says them
--| when it refuses a text; the one it is given here, U+0000, is one no
--| database can hold.
def Sql.Stored.words (stored: Sql.Stored a): List Text := match stored.read (Some "\u{0}") with
  | Err (NotAWord _ words) => words
  | _ => []

--| The column with its value's type forgotten.
def Sql.Column.field [auto stored: Sql.Stored a] (column: Sql.Column row a): Sql.Field row := {
  name = column.name,
  path = column.path,
  kind = stored.kind,
  nullable = stored.nullable,
  write = stored.write ∘ column.get,
  unheld = stored.unheld ∘ column.get,
  words = () => stored.words
}

--| The field's column with its value's type forgotten: for a
--| [`Sql.Link`], and to join on.
def Sql.field [auto stored: Sql.Stored a] (of: FieldOf row a): Sql.Field row := (Sql.column of).field

--| One column of a row a database sent: the column's name and type
--| number, from the answer's heading, and the value as text, or null.
type Sql.Cell = { name: Text, number: Nat, text: Option Text }

--| A row as its cells: the heading's names and type numbers beside the
--| row's values. `None` when they differ in length.
def Sql.Cell.zip: (heading: List (Text, Nat)) → (values: List (Option Text)) → Option (List Sql.Cell)
  | [], [] => Some []
  | [(name, number), ..heading], [text, ..values] =>
    (Sql.Cell.zip heading values).map (rest => [{ name, number, text }, ..rest])
  | _, _ => None

--| The cell a database sends back for a row's field, when the library
--| wrote the row.
def Sql.Field.cell (field: Sql.Field row) (r: row): Sql.Cell :=
  { name = field.name, number = field.kind.number, text = (field.write r).sent }

--| A row that wasn't read: the table, the column, and what was wrong.
type Sql.Unread = { table: Text, column: Text, wrong: Sql.Wrong }

--| The fault in words, naming the table and column and never the value,
--| but for a text that is none of a [`Spelling`]'s words, whose beginning
--| is given.
def Sql.Unread.words (unread: Sql.Unread): Text :=
  let place := "${unread.table}.${unread.column}"
  match unread.wrong with
    | NoColumn => "${place}: the row has no more columns"
    | Named found => "${place}: the row has the column ${found} here"
    | Typed expected number => "${place}: expected ${expected.name}, and the column's type number is ${number}"
    | IsNull => "${place}: a null, and the type here is not an Option"
    | Negative => "${place}: a negative number, and the type here is Nat"
    | Unreadable => "${place}: the value is not of the column's kind"
    | OutOfReach kind =>
      "${place}: a value that is no ${kind.name} the library reads: only the years 1 to 9999 in UTC are, not `infinity`, a year BC or a later year"
    | OutOfRange held => "${place}: a value outside the range of ${held}, the type here"
    | NotAWord found words =>
      "${place}: ${(JText found).brief} is no word of the type here, whose words are ${Spelling.listed words}"
    | Extra => "${place}: a column the table doesn't have"
    | NotOne rows => "${place}: ${rows} rows where exactly one was expected"

--| Read the next cell as the column: it must have the column's name and a
--| type number of its kind, and a value the type reads.
def Sql.Column.read [auto stored: Sql.Stored a] (column: Sql.Column row a) (table: Text):
    (cells: List Sql.Cell) → Result (a, List Sql.Cell) Sql.Unread
  | [] => Err { table, column = column.name, wrong = NoColumn }
  | [cell, ..rest] =>
    if cell.name == column.name then
      if stored.kind.takes cell.number then
        match stored.read cell.text with
          | Ok x => Ok (x, rest)
          | Err wrong => Err { table, column = column.name, wrong }
      else Err { table, column = column.name, wrong = Typed stored.kind cell.number }
    else Err { table, column = column.name, wrong = Named cell.name }

--| How a record is made from a table's columns, in their order: begun
--| with [`Sql.Shape.of`] on a function that takes each column's value,
--| and given the columns one at a time with [`Sql.Shape.with`], until
--| what is left (`f`) is the record itself. It holds the columns as
--| fields, how to read them from a row's cells, and `again`, the record
--| made from another record's own columns, which a table's `whole` says
--| is that record. `law`: reading the cells written for a record gives
--| `again` of it.
type Sql.Shape (row: Type) (f: Type) = {
  fields: List (Sql.Field row),
  read: Text → List Sql.Cell → Result (f, List Sql.Cell) Sql.Unread,
  again: row → f,
  law: ∀ (table: Text) (r: row) (rest: List Sql.Cell) => read table (fields.map (.cell r) ++ rest) = Ok (again r, rest)
}

--| A shape with no columns yet: `make` is the function from the columns'
--| values to the record.
def Sql.Shape.of (make: f): Sql.Shape row f :=
  { fields = [], read = table cells => Ok (make, cells), again = r => make, law = table r rest => byComputing }

--| One more column read: the function so far, given the next cell's value.
def Sql.Shape.step [auto stored: Sql.Stored a] (column: Sql.Column row a) (table: Text):
    (before: Result (a → f, List Sql.Cell) Sql.Unread) → Result (f, List Sql.Cell) Sql.Unread
  | Err unread => Err unread
  | Ok (make, cells) =>
    match column.read table cells with
      | Err unread => Err unread
      | Ok (x, rest) => Ok (make x, rest)

--| Reading the cell written for a row's column gives the column's value.
theorem Sql.Column.readWritten ∀ [auto stored: Sql.Stored a] (column: Sql.Column row a) (table: Text)
    (r: row) (rest: List Sql.Cell):
    column.read table [column.field.cell r, ..rest] = Ok (column.get r, rest) :=
  let named: (column.name == column.name) = True := DecEq.refl column.name
  let typed: stored.kind.takes stored.kind.number = True := cases
  rewrite named, typed, stored.back (column.get r)

--| The shape with the next column, for an answer that isn't a table's
--| rows (a written statement's): a table's shape takes the row's fields,
--| [`Sql.Shape.with`]. In a table's shape a column called otherwise than
--| its field is a fault ([`Sql.Table.misnamed`]).
def Sql.Shape.withColumn [auto stored: Sql.Stored a] (shape: Sql.Shape row (a → f)) (column: Sql.Column row a):
    Sql.Shape row f :=
  {
    fields = shape.fields ++ [column.field],
    read = table cells => Sql.Shape.step column table (shape.read table cells),
    again = r => shape.again r (column.get r),
    law = table r rest =>
      rewrite List.mapAppend shape.fields [column.field] (.cell r),
          List.appendAssoc (shape.fields.map (.cell r)) [column.field.cell r] rest,
          shape.law table r [column.field.cell r, ..rest],
          column.readWritten table r rest
  }

--| The shape with the next column: the row's field it is read into.
def Sql.Shape.with [auto stored: Sql.Stored a] (shape: Sql.Shape row (a → f)) (of: FieldOf row a): Sql.Shape row f :=
  shape.withColumn (Sql.column of)

--| A condition on a row. Its truth has three values, as SQL's has: `None`
--| is "unknown", which a comparison with a null gives. `said` is its SQL,
--| given how the statement it goes into writes a field's column, as
--| [`Sql.Expr`]'s is.
@[audit.byWord]
type Sql.Condition (row: Type) = {
  said: (naming: Text → Text) → List Sql.Piece,
  truth: row → Option Bool
}

--| The condition's SQL in a statement on one table.
def Sql.Condition.pieces (condition: Sql.Condition row): List Sql.Piece := condition.said Sql.name

--| Whether a row passes: only when the condition is true. A row for which
--| it is unknown is dropped, as one for which it is false is.
def Sql.Condition.holds (condition: Sql.Condition row) (r: row): Bool := match condition.truth r with
  | Some True => True
  | _ => False

--| Whether a written value is null.
def Sql.Value.isNull: (value: Sql.Value) → Bool := matches | Null

--| A test of one value: what a column or a total is compared with, not
--| which one. `pieces` is the SQL given what is tested, as it is written
--| in SQL (a quoted column, a total's expression), and `truth` has three
--| values, as SQL's has: `None` is "unknown", which a comparison with a
--| null gives.
--|
--| `Sql.is x`, `Sql.atLeast x`, `Sql.atMost x`, `Sql.lessThan x`,
--| `Sql.moreThan x`, `Sql.isNull` and `Sql.notNull` are the tests, with
--| [`Sql.Test.not`], and for a text or for several values
--| [`Sql.contains`], [`Sql.startsWith`], [`Sql.containsIgnoringCase`],
--| [`Sql.startsWithIgnoringCase`], [`Sql.isIgnoringCase`] and [`Sql.isIn`].
--| A test that isn't here can be written as this record, but then that
--| `truth` says what the SQL of `pieces` does is your word: nothing
--| compares them. A query takes one
--| beside the field it is of, `.where (.owner) (Sql.is owner)`, groups
--| take one of their total, `.having .total (Sql.atLeast 5)`, and
--| [`Sql.Test.on`] makes the condition on its own.
@[audit.byWord]
type Sql.Test (a: Type) = {
  pieces: (subject: Text) → List Sql.Piece,
  truth: a → Option Bool
}

--| The test put on a field: the condition that the field's column passes
--| it. Every condition on a column is made here.
def Sql.Test.on (check: Sql.Test a) (of: FieldOf row a): Sql.Condition row :=
  { said = naming => check.pieces (naming (Sql.column of).name), truth = check.truth ∘ of.get }

--| What is sent in place of a comparison with a value no column can
--| hold (a text with U+0000, a number outside `bigint`, a year after
--| 9999), which a database
--| would answer with an error: the comparison's answer is known without
--| the value. `passes` says whether every value tested passes it, or
--| none; either way a null is still unknown, as the comparison itself
--| would be, so `not` of it means what it should.
def Sql.Test.settled (subject: Text) (passes: Bool): List Sql.Piece :=
  [Raw "${subject} ${if passes then "=" else "<>"} ${subject}"]

--| Equal to `x`. Unknown when either is null: `Sql.is None` passes no
--| row. Ask for nulls with [`Sql.isNull`]. An `x` no column can hold
--| equals nothing there, and is not sent ([`Sql.Test.settled`]).
def Sql.is [auto stored: Sql.Stored a] [auto eq: DecEq a] (x: a): Sql.Test a := {
  pieces = subject =>
    if stored.fits x then [Raw (subject ++ " = "), Hole (stored.write x)] else Sql.Test.settled subject False,
  truth = y => if (stored.write y).isNull || (stored.write x).isNull then None else Some (y == x)
}

--| Null.
def Sql.isNull: Sql.Test (Option a) := { pieces = subject => [Raw (subject ++ " is null")], truth = y => Some y.isNone }

--| Not null.
def Sql.notNull: Sql.Test (Option a) :=
  { pieces = subject => [Raw (subject ++ " is not null")], truth = y => Some y.isSome }

--| Whether a ranked value no column can hold is above everything a
--| column can: such a value is a number outside `bigint`, or a moment or
--| day outside the years 1 to 9999, past the top or below the bottom, and
--| 0 (for a day, 1 January 1970) is between the two.
def Sql.Ranked.above [auto ranked: Sql.Ranked a] (x: a): Bool := match (ranked.rank x).snd with
  | [place, .._] => 0 ≤ place
  | [] => True

--| `x` or more. Unknown when either is null. An `x` outside `bigint` is
--| not sent: every value tested is more than it, or none is
--| ([`Sql.Test.settled`]).
--|
--| Four tests compare. When `x` itself passes, it is `Sql.atLeast x` or
--| `Sql.atMost x`; when it doesn't, [`Sql.moreThan`] or [`Sql.lessThan`].
--| From one midnight up to the next is `Sql.atLeast midnight` with
--| `Sql.lessThan nextMidnight`. `(Sql.atLeast x).not` keeps the rows that
--| `Sql.lessThan x` does, a null being in neither, and is sent as `not (… >= …)`.
def Sql.atLeast [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] (x: a): Sql.Test a := {
  pieces = subject =>
    if stored.fits x then [Raw (subject ++ " >= "), Hole (stored.write x)]
    else Sql.Test.settled subject (!(Sql.Ranked.above x)),
  truth = y => if (stored.write y).isNull || (stored.write x).isNull then None else Some (ranked.rank x ≤ ranked.rank y)
}

--| `x` or less. Unknown when either is null. An `x` outside `bigint` is
--| not sent, as for [`Sql.atLeast`].
def Sql.atMost [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] (x: a): Sql.Test a := {
  pieces = subject =>
    if stored.fits x then [Raw (subject ++ " <= "), Hole (stored.write x)]
    else Sql.Test.settled subject (Sql.Ranked.above x),
  truth = y => if (stored.write y).isNull || (stored.write x).isNull then None else Some (ranked.rank y ≤ ranked.rank x)
}

--| Less than `x`, `x` itself not included. Unknown when either is null. An
--| `x` no column can hold is not sent, as for [`Sql.atLeast`].
def Sql.lessThan [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] (x: a): Sql.Test a := {
  pieces = subject =>
    if stored.fits x then [Raw (subject ++ " < "), Hole (stored.write x)]
    else Sql.Test.settled subject (Sql.Ranked.above x),
  truth = y => if (stored.write y).isNull || (stored.write x).isNull then None else Some (ranked.rank y < ranked.rank x)
}

--| More than `x`, `x` itself not included. Unknown when either is null. An
--| `x` no column can hold is not sent, as for [`Sql.atLeast`].
def Sql.moreThan [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] (x: a): Sql.Test a := {
  pieces = subject =>
    if stored.fits x then [Raw (subject ++ " > "), Hole (stored.write x)]
    else Sql.Test.settled subject (!(Sql.Ranked.above x)),
  truth = y => if (stored.write y).isNull || (stored.write x).isNull then None else Some (ranked.rank x < ranked.rank y)
}

--| The opposite test. Unknown stays unknown, so a null passes neither a
--| test nor its opposite.
def Sql.Test.not (check: Sql.Test a): Sql.Test a := {
  pieces = subject => [Raw "not (", ..check.pieces subject] ++ [Raw ")"],
  truth = y => (check.truth y).map (known => !known)
}

--| The opposite condition. Unknown stays unknown, so a row with a null
--| can pass neither a condition nor its opposite.
def Sql.Condition.not (condition: Sql.Condition row): Sql.Condition row := {
  said = naming => [Raw "not (", ..condition.said naming] ++ [Raw ")"],
  truth = r => (condition.truth r).map (known => !known)
}

--| Three-valued "and": false if either is false, else unknown if either
--| is unknown.
def Sql.and3: (left: Option Bool) → (right: Option Bool) → Option Bool
  | Some False, _ => Some False
  | _, Some False => Some False
  | Some True, Some True => Some True
  | _, _ => None

--| Three-valued "or": true if either is true, else unknown if either is
--| unknown.
def Sql.or3: (left: Option Bool) → (right: Option Bool) → Option Bool
  | Some True, _ => Some True
  | _, Some True => Some True
  | Some False, Some False => Some False
  | _, _ => None

--| Both conditions.
def Sql.Condition.and (left right: Sql.Condition row): Sql.Condition row := {
  said = naming => [Raw "(", ..left.said naming] ++ [Raw ") and (", ..right.said naming] ++ [Raw ")"],
  truth = r => Sql.and3 (left.truth r) (right.truth r)
}

--| Either condition.
def Sql.Condition.or (left right: Sql.Condition row): Sql.Condition row := {
  said = naming => [Raw "(", ..left.said naming] ++ [Raw ") or (", ..right.said naming] ++ [Raw ")"],
  truth = r => Sql.or3 (left.truth r) (right.truth r)
}

--| Columns that no two rows may share: a primary key or a unique
--| constraint.
type Sql.Unique (row: Type) = { fields: List (Sql.Field row) }

--| The field's column as a key or a unique constraint by itself.
def Sql.unique [auto stored: Sql.Stored a] (of: FieldOf row a): Sql.Unique row := { fields = [Sql.field of] }

--| Two of the row's fields together as one constraint, or more with `more`:
--| `Sql.uniqueAll (.item, .room)` for SQL's `unique (item, room)`. Two rows
--| clash when all the columns are the same in both. For a third column and
--| any after it, `(more := [Sql.field .shelf])`. The columns are in the order
--| the schema has them. [`Sql.Table.withUniqueAll`] puts one on a table.
def Sql.uniqueAll [auto first: Sql.Stored a] [auto second: Sql.Stored b]
    (of: (FieldOf row a, FieldOf row b)) (more: List (Sql.Field row) := []):
    Sql.Unique row :=
  { fields = [Sql.field of.fst, Sql.field of.snd, ..more] }

--| The names of the constraint's columns.
def Sql.Unique.columns (unique: Sql.Unique row): List Text := unique.fields.map .name

--| The values a row has in the constraint's columns.
def Sql.Unique.values (unique: Sql.Unique row) (r: row): List Sql.Value := unique.fields.map (.write r)

--| Whether two rows share the key: their values in its columns are equal
--| and none is null. Nulls are distinct, as in SQL: any number of rows
--| may have a null in a unique column.
def Sql.Unique.clash (unique: Sql.Unique row) (a b: row): Bool :=
  !((unique.values a).any .isNull) && unique.values a == unique.values b

--| Whether no two of the rows share the key.
def Sql.Unique.kept (unique: Sql.Unique row): (rows: List row) → Bool
  | [] => True
  | [first, ..rest] => !(rest.any (unique.clash first)) && unique.kept rest

--| Why a write was refused: a row of the table already has the key, or
--| a unique column's value, that the write would give another; a
--| reference's column points at no row of its target; or a row to be
--| removed or changed is still pointed at by the column of the table
--| `by`; or the write holds a value a database can't hold in that column
--| (it is refused before anything is sent, and `why` says what is wrong with
--| the value: [`Sql.Unheld`]); or the write gives or sets
--| a column whose numbers the database makes (`IsMade`), or asks the
--| database to number a row of a table that declares no such column
--| (`NotMade`), both refused before anything is sent; or a write that
--| must find a row ([`Sql.Table.deleteExisting`], `setExisting`,
--| `changeExisting`) found none in the table (`NoSuchRow`). Only those
--| three answer it: a plain `delete`, `set` or `change` of no row is
--| saved. Or a row, as the write would leave it, breaks a rule the table
--| value declares with [`Sql.Table.withCheck`] (`CheckFails`, with the
--| rule's name), which the program finds for itself before it writes.
--| `Taken` doesn't say which
--| key: an insert asks the database to add the row unless one clashes,
--| and the answer is only whether it did.
--| [`Sql.Table.clashing`] is the query that finds the rows in the way.
type Sql.Clash =
  | Taken (table: Text)
  | Missing (table: Text) (column: Text) (target: Text)
  | StillUsed (table: Text) (by: Text) (column: Text)
  | CantHold (table: Text) (column: Text) (why: Sql.Unheld)
  | IsMade (table: Text) (column: Text)
  | NotMade (table: Text)
  | NoSuchRow (table: Text)
  | CheckFails (table: Text) (check: Text)

--| The clash as source, `Taken "couriers"`.
def Sql.Clash.source (clash: Sql.Clash): Text :=
  let said := (name: Text) (names: List Text) => Text.joinWith [name, ..names.map Show.quoteText] " "
  match clash with
    | Taken table => said "Taken" [table]
    | Missing table column target => said "Missing" [table, column, target]
    | StillUsed table by column => said "StillUsed" [table, by, column]
    | CantHold table column why => "${said "CantHold" [table, column]} ${Show.arg (Show.toSource why)}"
    | IsMade table column => said "IsMade" [table, column]
    | NotMade table => said "NotMade" [table]
    | NoSuchRow table => said "NoSuchRow" [table]
    | CheckFails table check => said "CheckFails" [table, check]

--| The clash as a log has it, which is what `"${clash}"` gives: as in
--| source, but for a value that can't be held, whose reason is in words
--| ([`Sql.Unheld.words`]): `CantHold "refunds" "receipt": a number outside
--| …`.
def Sql.Clash.words: (clash: Sql.Clash) → Text
  | CantHold table column why => "CantHold ${Show.quoteText table} ${Show.quoteText column}: ${why.words}"
  | clash => clash.source

--| Shown in a log with the reason in words ([`Sql.Clash.words`]), and
--| inside another value, or by a test that fails, as source.
instance Sql.Clash.instShow: Show Sql.Clash := { toText = Sql.Clash.words, toSource = Sql.Clash.source }

--| A reference from one table's column to another's key, as its two
--| tables need it: `column` of the rows `rows` (the table named `table`)
--| holds a value of `key` in `targetRows` (the table named `target`), or
--| null.
@[audit.byWord]
type Sql.Link (db: Type) (from: Type) (to: Type) = {
  table: Text,
  column: Sql.Field from,
  rows: db → List from,
  target: Text,
  key: Sql.Field to,
  targetRows: db → List to
}

--| A reference as the table holding the column sees it.
@[audit.byWord]
type Sql.Reference (db: Type) (row: Type) = {
  column: Text,
  target: Text,
  key: Text,
  present: db → row → Bool
}

--| A reference as the table pointed at sees it.
@[audit.byWord]
type Sql.Referrer (db: Type) = {
  table: Text,
  column: Text,
  key: Text,
  intact: db → Bool
}

--| Whether the row a row points at is there: its column is null, or some
--| row of the target has that value as its key.
def Sql.Link.present (link: Sql.Link db from to) (state: db) (r: from): Bool :=
  (link.column.write r).isNull || (link.targetRows state).any (target => link.key.write target == link.column.write r)

--| The link, for the `references` of the table that holds the column.
def Sql.Link.out (link: Sql.Link db from to): Sql.Reference db from :=
  { column = link.column.name, target = link.target, key = link.key.name, present = link.present }

--| The link, for the `referredBy` of the table pointed at.
def Sql.Link.back (link: Sql.Link db from to): Sql.Referrer db := {
  table = link.table,
  column = link.column.name,
  key = link.key.name,
  intact = state => (link.rows state).all (link.present state)
}

--| That a row made again from its own columns is the row, for every row:
--| `again` is the `again` of a table's [`Sql.Shape`]. [`Sql.table`] and the
--| record [`Sql.Table`] ask for it, and it is found by computing
--| ([`Sql.Shape.decWhole`]).
type Sql.Shape.Whole (row: Type) (again: row → row): Prop = {
  same: ∀ (r: row) => again r = r
}

--| Finds a [`Sql.Shape.Whole`] by comparing what the shape makes with the row
--| it is made from. So one is found for every shape whose columns are the
--| record's fields in the function's order, and for no other.
instance Sql.Shape.decWhole: Decidable (Sql.Shape.Whole row (r => r)) :=
  { holds = True, sound = yes => { same = r => byComputing }, complete = given => byComputing }

--| A rule about one row of a table: SQL's `check`, under the constraint's
--| name. `holds` is run by the program. `readsNumber` says that it reads the
--| number the database makes, so an add is not judged by it before the number
--| is there. [`Sql.Table.withCheck`] puts one on a table.
type Sql.Check (row: Type) = {
  name: Text,
  holds: row → Bool,
  readsNumber: Bool := False
}

--| A table of a database modelled as `db`: its name and columns, its key,
--| its other unique constraints, the rules each of its rows keeps
--| (`checks`), the references it holds and those that
--| point at it, the column whose numbers the database makes (`made`, if
--| it has one: an identity column), and where its rows are in the model. `stored` says the
--| model keeps what is put. `whole` says that the shape's columns are the
--| whole row. It is left out, and found by computing; one that takes more
--| is given, as `whole = { same = r => … }`.
--|
--| The model's rows are a list, but its order means nothing: no query
--| promises it ([`Sql.Query.Allows`]).
type Sql.Table (db: Type) (row: Type) = {
  name: Text,
  shape: Sql.Shape row row,
  whole: Sql.Shape.Whole row shape.again,
  key: Sql.Unique row,
  unique: List (Sql.Unique row) := [],
  checks: List (Sql.Check row) := [],
  references: List (Sql.Reference db row) := [],
  referredBy: List (Sql.Referrer db) := [],
  made: Option (Sql.Column row Nat) := None,
  rows: db → List row,
  put: db → List row → db,
  stored: ∀ (state: db) (new: List row) => rows (put state new) = new
}

--| What stops a column from referring to another: that the two hold
--| different kinds, said in words with both columns named. No value of the
--| one is ever equal to a value of the other here, and a database makes no
--| reference between them (PostgreSQL: "Key columns … are of incompatible
--| types"), but for a `date` and a `timestamptz`: PostgreSQL allows that
--| one, and it is refused here on purpose. Whether either may be null
--| doesn't matter.
def Sql.linkFaults (table: Text) (column: Sql.Field from) (target: Text) (key: Sql.Field to): List Text := [
  if column.kind
    != key.kind => "${table}.${column.name} is ${column.kind.name} and ${target}.${key.name} is ${key.kind.name}: a column can only refer to one of its own kind"
]

--| Columns of one kind have no [`Sql.linkFaults`]: for a link written
--| for any type of column, where the kinds aren't known and
--| [`Sql.link`]'s condition can't be decided. When both columns are of
--| the one type `k`, `[alike := Sql.linkFaultsNone _ _ _ _ byComputing]`
--| says so.
theorem Sql.linkFaultsNone ∀ (table: Text) (column: Sql.Field from) (target: Text) (key: Sql.Field to)
    (alike: column.kind = key.kind):
    Sql.linkFaults table column target key = [] :=
  rewrite alike then cases

--| What a table is called when nothing else is said: as the field of the
--| model that holds its rows, `jobs` for `.jobs`, and for a field of a
--| field the last of them.
def Sql.tableName (rows: FieldOf db (List row)): Text := match rows.names.reverse with
  | [name, .._] => name
  | [] => ""

--| A reference from the field `column` of the table whose rows are the
--| model's field `rows`, to the field `key` of the table whose rows are
--| the field `to`: `Sql.link .charges .job (to := .jobs) (key := .id)`,
--| "from `charges`, by `job`, to `jobs`, whose key is `id`". Each table is
--| called as its field of the model is, or as `name` and `toName` say, as
--| [`Sql.table`]'s `name` does. Both tables then name the link
--| ([`Sql.Table.refersBy`], [`Sql.Table.referredToBy`]), which is
--| why it can't take anything from them. The two columns must be of one
--| kind ([`Sql.linkFaults`]), which is found without being written: a
--| number that refers to a text is refused where the link is written.
def Sql.link [auto stored: Sql.Stored a] [auto storedKey: Sql.Stored b] (rows: FieldOf db (List from))
    (column: FieldOf from a) (to: FieldOf db (List target)) (key: FieldOf target b)
    (name: Text := Sql.tableName rows) (toName: Text := Sql.tableName to)
    [auto alike: Sql.linkFaults name (Sql.field column) toName (Sql.field key) = []]:
    Sql.Link db from target :=
  {
    table = name,
    column = Sql.field column,
    rows = rows.get,
    target = toName,
    key = Sql.field key,
    targetRows = to.get
  }

--| A record's columns, one for each of its fields. `@[sql]` on the
--| record's declaration gives them, each column named as its field and in
--| the fields' order, and [`Sql.table`] finds them. [`Sql.Shape.columns`]
--| makes them from columns written by hand. `whole` says that they are the
--| whole row.
@[
  mark "sql",
  mark.help "a column holds one value: a text, a whole number, a truth value, a moment, a day, or an `Option` of one where it may be null, or a type of your own with a `Sql.Stored` (`Sql.Stored.through` makes one from another type's). Give a list a table of its own that refers to this one, and put a record's fields in this record",
  mark.words "Sql.Stored Spelling.stored Spelling.Open.stored, Sql.Plain Spelling.plain Spelling.Open.plain"
]
interface Sql.Columns (row: Type) = {
  shape: Sql.Shape row row,
  whole: Sql.Shape.Whole row shape.again
}

--| Columns written by hand, for [`Sql.table`]'s `columns`: for a record
--| that isn't marked `@[sql]`, or that holds a record whose fields are
--| columns of this table.
--|
--|   import Std (List, Nat, Sql)
--|
--|   type Weight = { grams: Nat }
--|   type Parcel = { id: Nat, weight: Weight }
--|   type Store = { parcels: List Parcel }
--|
--|   def Parcels.table: Sql.Table Store Parcel :=
--|     Sql.table .parcels (key := .id)
--|       [columns := Sql.Shape.of (id grams => { id, weight = { grams } }) |> .with .id |> .with .weight.grams |> .columns]
--|
--| `whole`, that making a row again from its columns gives it back, is
--| found by computing. One that takes more is given, `.columns [whole := {
--| same = r => … }]`.
def Sql.Shape.columns (shape: Sql.Shape row row) [auto whole: Sql.Shape.Whole row shape.again]: Sql.Columns row :=
  { shape, whole }

--| What `@[sql]` begins with: the function from a record's fields to the
--| record.
def Sql.Columns.begin (make: f): Sql.Shape row f := Sql.Shape.of make

--| What `@[sql]` does with each field in turn: its column.
def Sql.Columns.field [auto stored: Sql.Stored a] (shape: Sql.Shape row (a → f)) (of: FieldOf row a): Sql.Shape row f :=
  shape.with of

--| What `@[sql]` ends with: the columns, which are the whole row.
def Sql.Columns.finish (shape: Sql.Shape row row) [auto whole: Sql.Shape.Whole row shape.again]: Sql.Columns row :=
  { shape, whole }

--| A table whose rows are a field of the model, with one column for its
--| key: `Sql.table .jobs (key := .id)`. The field says
--| what the table is called, where its rows are, how they are replaced,
--| and that the model keeps what is put, so none of these is written. A
--| table that the database calls something else says so, `(name :=
--| "job_list")`.
--|
--| Its columns are those of the row's record, which is marked `@[sql]`.
--| `[columns := …]` gives them by hand ([`Sql.Shape.columns`]). More
--| is added with pipes: [`Sql.Table.withUnique`],
--| [`Sql.Table.withUniqueAll`], [`Sql.Table.withCheck`], [`Sql.Table.withMade`],
--| [`Sql.Table.refersBy`], [`Sql.Table.referredToBy`]. A model that
--| is no record, or a key of several columns, is written as the record
--| `Sql.Table` itself.
def Sql.table [auto columns: Sql.Columns row] [auto stored: Sql.Stored k] (rows: FieldOf db (List row))
    (key: FieldOf row k) (name: Text := Sql.tableName rows):
    Sql.Table db row :=
  {
    name,
    shape = columns.shape,
    whole = columns.whole,
    key = Sql.unique key,
    rows = rows.get,
    put = rows.put,
    stored = rows.putGet
  }

--| The table with another column no two rows may share.
def Sql.Table.withUnique [auto stored: Sql.Stored a] (table: Sql.Table db row) (of: FieldOf row a): Sql.Table db row :=
  { table | unique = table.unique ++ [Sql.unique of] }

--| The table with several columns that no two rows may share together, SQL's
--| `unique (item, room)`: an item may be in many rows and a room too, but an
--| item is in a room once.
--|
--|     Sql.table .stock (key := .id) |> .withUniqueAll (.item, .room)
--|
--| A third column and any after it go in `more`: `.withUniqueAll (.item, .room)
--| (more := [Sql.field .shelf])`. The order is the schema's, which
--| [`Sql.Table.faults`] compares. A row with a null in one of the columns
--| clashes with none, as in SQL. In a proof, [`Sql.Table.sameRowAll`] says that
--| two rows with the same values are one row.
--|
--| An insert, an add, a `change` and a `set` that would break it are refused
--| with `Taken`. A `set` may give some of the columns and leave the others:
--| each row it changes is judged with its own values in those.
def Sql.Table.withUniqueAll [auto first: Sql.Stored a] [auto second: Sql.Stored b] (table: Sql.Table db row)
    (of: (FieldOf row a, FieldOf row b)) (more: List (Sql.Field row) := []):
    Sql.Table db row :=
  { table | unique = table.unique ++ [Sql.uniqueAll of (more := more)] }

--| The table with a rule that each of its rows keeps by itself, SQL's
--| `constraint ends_after_start check (starts < ends)`: its name in the
--| database, and the rule as a function of the row.
--|
--|     Sql.table .bookings (key := .id)
--|       |> .withCheck "ends_after_start" (booking => booking.starts < booking.ends)
--|
--| **Who keeps it.** The program does: it runs the rule before it writes, and
--| a write that would leave a row that breaks it is refused with
--| `CheckFails "bookings" "ends_after_start"`, on the model and on a real
--| database alike, with nothing saved. So no theorem trusts the database for it.
--| A saved row keeps the rule ([`Sql.Table.insertKeepsCheck`]), and every row
--| of the table does if every row did before ([`Sql.Table.Checked`]). The
--| database's own check guards the table from other programs, and is worth
--| having too.
--|
--| **When.** A whole row (`insert`, `add`, `change`) is judged before anything
--| is sent. A `set` gives some columns and leaves the others, so the rows it
--| would change are read first, in the same transaction, and each is judged
--| with its new values: two sets that each keep the rule and together break it
--| can't both be saved, for the transactions are serializable. Every row the
--| `set` changes is read into the program, so one of a great many rows costs
--| as much as fetching them. Only rows a write adds or changes are judged, as
--| PostgreSQL does: a delete asks nothing.
--|
--| **Two checks that differ.** Nothing compares the rule with the SQL of the
--| database's check, which the library doesn't read. If the database is
--| stricter, the model says saved and the real write fails, with the
--| constraint's name in the reason (`error 23514 (ends_after_start)`), and
--| saves nothing. If the rule is stricter, or the database has no such
--| check, a row that another program wrote may break it. The start of
--| [`Sql.overPostgres`] notes a declared name the database has no check for,
--| and a check of the database's that no table declares.
--|
--| **Nulls.** In SQL a check whose answer is unknown passes, so `check (starts
--| < ends)` lets a row through whose `ends` is null. A rule on a column that is
--| an `Option` says itself what it makes of `None`: to agree, true.
--|
--| **The number the database makes.** A rule that reads the column of
--| [`Sql.Table.withMade`] can't be judged before that number is there, and
--| nothing sees from outside that it reads it, so say so:
--|
--|     |> .withCheck "three_digits" (badge => 100 ≤ badge.id && badge.id ≤ 999) (readsNumber := True)
--|
--| An `add` is then judged by it once the number is made, and the row taken
--| back if it breaks it: the number is used up, as PostgreSQL's own check uses
--| it up. Without the word, an `add` is refused before sending when the row
--| would break the rule both with the least number and with the greatest. That
--| is right of a rule that doesn't read the number, and of one that holds at
--| either end (`0 < badge.id`), and would refuse every badge above. If the
--| database has the check as well, its error comes first there, a failure.
def Sql.Table.withCheck (table: Sql.Table db row) (name: Text) (holds: row → Bool) (readsNumber: Bool := False):
    Sql.Table db row :=
  { table | checks = table.checks ++ [{ name, holds, readsNumber }] }

--| The table with the column whose numbers the database makes: in
--| PostgreSQL, `bigint generated always as identity`.
def Sql.Table.withMade (table: Sql.Table db row) (of: FieldOf row Nat): Sql.Table db row :=
  { table | made = Some (Sql.column of) }

--| The table that holds a link's column, with the link.
def Sql.Table.refersBy (table: Sql.Table db row) (link: Sql.Link db row to): Sql.Table db row :=
  { table | references = table.references ++ [link.out] }

--| The table a link points at, with the link.
def Sql.Table.referredToBy (table: Sql.Table db row) (link: Sql.Link db from row): Sql.Table db row :=
  { table | referredBy = table.referredBy ++ [link.back] }

--| The table's columns, in order.
def Sql.Table.columns (table: Sql.Table db row): List (Sql.Field row) := table.shape.fields

--| The table's columns that aren't called as the row's field is, each as a
--| fault in words. A condition, an order or a change of the field
--| (`.where (.bike) …`) names the column as the field, so a statement would
--| ask for a column the table hasn't, or for another one. A column written
--| by hand doesn't say which field it is for, so it is a fault too, and so
--| are two columns that PostgreSQL would take for one ([`Sql.cutAlike`]).
--| The faults are among [`Sql.Table.faults`].
def Sql.Table.misnamed (table: Sql.Table db row): List Text :=
  table.miscalled
    ++ (Sql.cutAlike (table.columns.map .name)).toList.map ((one, other) =>
      "the columns ${table.name}.${one} and ${table.name}.${other} are one to PostgreSQL, which cuts a name at 63 bytes: give one of them a shorter name")

--| The faults of [`Sql.Table.misnamed`] that one column has by itself.
def Sql.Table.miscalled (table: Sql.Table db row): List Text := table.columns.filterMap (field =>
  match field.path with
    | None =>
      Some
        "the column ${table.name}.${field.name} is written by hand and doesn't say which field it is for, so a statement could call it by another name: give the shape the row's field, `.with (.${field.name})`, with the field named as the column is"
    | Some path =>
      if path == field.name then None
      else
        Some
          "the column ${table.name}.${field.name} is for the field `${path}`, and a statement on the field would call it ${path}: a column with another name than its field isn't supported yet, so name the field ${field.name}")

--| Read a row a database sent into the table's record: its cells must be
--| the table's columns, in order, each of its column's kind. Otherwise
--| the answer names the table and column and says what was wrong.
def Sql.Table.read (table: Sql.Table db row) (cells: List Sql.Cell): Result row Sql.Unread :=
  match table.shape.read table.name cells with
    | Err unread => Err unread
    | Ok (r, []) => Ok r
    | Ok (_, [extra, .._]) => Err { table = table.name, column = extra.name, wrong = Extra }

--| The table-level law: for every record, reading the cells a database
--| sends back for what an insert wrote gives the record.
theorem Sql.Table.readWritten ∀ (table: Sql.Table db row) (r: row): table.read (table.columns.map (.cell r)) = Ok r :=
  let law := table.shape.law table.name r []
  rewrite List.appendNil (table.shape.fields.map (.cell r)) at law then (rewrite law, table.whole.same r)

--| The key and the unique constraints.
def Sql.Table.uniques (table: Sql.Table db row): List (Sql.Unique row) := [table.key, ..table.unique]

--| Whether no two rows of the table share its key or a unique constraint.
def Sql.Table.sound (table: Sql.Table db row) (state: db): Bool := table.uniques.all (.kept (table.rows state))

--| The model with the table's rows replaced, or the constraint that
--| refuses it. Every constraint is judged on the state the statement
--| would leave, as PostgreSQL judges at a statement's end: no two rows
--| share a key, each of the table's rows points at rows that are there,
--| and no reference to the table is left pointing at nothing. When
--| several fail, the one reported is `Taken`, then the first reference
--| that is `Missing`, then the first that is `StillUsed`; the library's
--| writes ask a database in the same order, so both answer the same.
def Sql.Table.settle (table: Sql.Table db row) (state: db) (new: List row): Result db Sql.Clash :=
  match table.uniques.find (unique => !(unique.kept new)) with
    | Some _ => Err (Taken table.name)
    | None =>
      let after := table.put state new
      match table.references.find (reference => !(new.all (reference.present after))) with
        | Some reference => Err (Missing table.name reference.column reference.target)
        | None =>
          match table.referredBy.find (referrer => !(referrer.intact after)) with
            | Some referrer => Err (StillUsed table.name referrer.table referrer.column)
            | None => Ok after

--| A settle that was saved left the model with the table's rows
--| replaced, and nothing else changed.
theorem Sql.Table.settleIs ∀ (table: Sql.Table db row) (state after: db) (new: List row)
    (saved: table.settle state new = Ok after):
    after = table.put state new :=
  match taken: table.uniques.find (unique => !(unique.kept new)) with
    | None =>
      match missing: table.references.find (reference => !(new.all (reference.present (table.put state new)))) with
        | None =>
          match used: table.referredBy.find (referrer => !(referrer.intact (table.put state new))) with
            | None => (Result.okInjective saved).flipped

--| A query on one table that may still be narrowed: what is sent, and the
--| rows it means on the model. `rows` is in the model's order, which the
--| database doesn't promise: what a server may answer is
--| [`Sql.Query.Allows`]. `tests` is what each condition asks of a row, in
--| the order of `conditions`; `rows` doesn't read it, and the laws about a
--| query that found nothing do ([`Sql.Query.noneFound`]).
--|
--| `source` is what its rows are chosen from where that isn't the whole
--| table: a query of its own under the table's name
--| ([`Sql.Query.firstOfEach`]), whose rows the `conditions` narrow further.
@[audit.byWord]
type Sql.Query (db: Type) (row: Type) = {
  table: Text,
  fields: List (Sql.Field row),
  source: Option (List Sql.Piece) := None,
  conditions: List (List Sql.Piece),
  tests: db → List (row → Bool) := (state => []),
  rows: db → List row,
  read: List Sql.Cell → Result row Sql.Unread
}

--| The names of the columns a query answers, in order.
def Sql.Query.columns (query: Sql.Query db row): List Text := query.fields.map .name

--| What a query's rows are chosen from, as it follows `from`.
def Sql.Query.chosenFrom (query: Sql.Query db row): List Sql.Piece := match query.source with
  | None => [Raw (Sql.name query.table)]
  | Some pieces => pieces

--| Every row of the table.
def Sql.Table.all (table: Sql.Table db row): Sql.Query db row :=
  { table = table.name, fields = table.columns, conditions = [], rows = table.rows, read = table.read }

--| The rows the condition is true of.
def Sql.Query.whereThat (query: Sql.Query db row) (condition: Sql.Condition row): Sql.Query db row := { query |
  conditions = query.conditions ++ [condition.pieces],
  tests = state => query.tests state ++ [condition.holds],
  rows = state => (query.rows state).filter condition.holds
}

--| The rows whose field passes the test: `.where (.grams) (Sql.atLeast 100)`.
--| A `.not` after the test is the test's, not the query's: `.where (.due)
--| (Sql.atLeast today).not` is the rows due before today, and a row whose
--| `due` is null passes neither it nor `.where (.due) (Sql.atLeast today)`.
def Sql.Query.where (query: Sql.Query db row) (of: FieldOf row a) (check: Sql.Test a): Sql.Query db row :=
  query.whereThat (check.on of)

--| The rows with the field equal to `x`: `.whereIs (.owner) owner`.
def Sql.Query.whereIs [auto stored: Sql.Stored a] [auto eq: DecEq a] (query: Sql.Query db row)
    (of: FieldOf row a) (x: a):
    Sql.Query db row :=
  query.where of (Sql.is x)

--| The rows whose field passes a test of a value, where there is a value:
--| `.whereGiven .day Sql.atLeast from`, `from` being an `Option Date`. With
--| `None` it is the query as it was, so a filter that a request may leave
--| out needs no `match`. (To ask for the rows with a null, that is
--| `.where .due Sql.isNull`.)
def Sql.Query.whereGiven (query: Sql.Query db row) (of: FieldOf row a) (check: b → Sql.Test a) (value: Option b):
    Sql.Query db row :=
  match value with
    | None => query
    | Some value => query.where of (check value)

--| The rows a condition made from a value is true of, where there is a
--| value: [`Sql.Query.whereGiven`] for a condition on more than one field.
def Sql.Query.whereThatGiven (query: Sql.Query db row) (condition: b → Sql.Condition row) (value: Option b):
    Sql.Query db row :=
  match value with
    | None => query
    | Some value => query.whereThat (condition value)

--| The answers a database may give: the query's rows in any order.
def Sql.Query.Allows (query: Sql.Query db row) (state: db) (answer: List row): Prop :=
  List.Perm answer (query.rows state)

--| One allowed answer, for tests: the rows in the model's order. A test
--| that compares it with a list leans on an order no database promises;
--| sort it first, or order the query.
def Sql.Query.run (query: Sql.Query db row) (state: db): List row := query.rows state

--| Read a database's answer: its heading (each column's name and type
--| number) and its rows, each a list of texts or nulls. The first row
--| that doesn't fit is the answer; a row must be as long as the heading,
--| and one that isn't is reported as a missing column.
def Sql.Query.answer (query: Sql.Query db row) (heading: List (Text, Nat)) (rows: List (List (Option Text))):
    Result (List row) Sql.Unread :=
  Result.traverse rows (values =>
    match Sql.Cell.zip heading values with
      | Some cells => query.read cells
      | None => Err { table = query.table, column = "", wrong = NoColumn })

--| The pieces of `select … from … where …`.
def Sql.Query.pieces (query: Sql.Query db row): List Sql.Piece :=
  let head := [Raw "select ${(query.columns.map Sql.name).joinWith ", "} from ", ..query.chosenFrom]
  match query.conditions with
    | [] => head
    | [only] => head ++ [Raw " where ", ..only]
    | several => head ++ [Raw " where (", ..Sql.Piece.join several ") and ("] ++ [Raw ")"]

--| What is sent.
def Sql.Query.statement (query: Sql.Query db row): Sql.Statement := Sql.Statement.of query.pieces

--| What is asked after an insert that gave no row, before it is answered
--| `Taken`: does a row of `table` share one of the keys the table value
--| declares with the new one? A row back says so. None means that a rule
--| of the database's refused the row that the program doesn't know of,
--| and that is a failure, not a clash: `Taken` would tell a handler, and
--| every theorem about one, what isn't so.
type Sql.Sharing = { table: Text, statement: Sql.Statement }

--| A statement of a write, and how its refusal shows. With `noRow`, the
--| statement returns a row when it did its work, and no row means the
--| write is refused with that clash: the clash is asked for, not caught
--| as an error. Inside a serializable transaction a caught unique
--| violation can name a row the transaction can't see, an answer that
--| fits no order of the transactions (docs/reviews/serializable-rerun.md,
--| rule 8). With `atRows`, the statement is a read sent before a write,
--| and that many rows back or more mean the write is refused with that
--| clash and is not sent. A read may have `noRow` too: no row back is
--| its clash ([`Sql.Table.pointing`]). With `noChange`, the statement is
--| an update or a delete that returns no rows, and is refused with that
--| clash when the server says it changed none. Every refusal the model answers is
--| asked for in one of these ways; anything else the database refuses (a
--| constraint the table value doesn't declare) arrives as its error.
--|
--| But for one: `on conflict do nothing` gives no row for *any* unique or
--| exclusion constraint of the table, declared or not. `unsure` is the
--| question that tells them apart ([`Sql.Sharing`]), asked only when no
--| row came back.
--|
--| With `judged`, the statement is a read whose rows the program itself
--| judges: the write's next [`Sql.Judge`] says whether they refuse it. The
--| function is there and not here so that steps can be compared.
type Sql.Step = {
  statement: Sql.Statement,
  noRow: Option Sql.Clash := None,
  atRows: Option (Nat, Sql.Clash) := None,
  noChange: Option Sql.Clash := None,
  unsure: Option Sql.Sharing := None,
  judged: Bool := False
}

--| What the program makes of the rows that a `judged` step was answered
--| ([`Sql.Step`]), given the answer's heading: the clash they refuse the
--| write with, or none, or a row that couldn't be read.
@[audit.byWord]
type Sql.Judge = {
  of: List (Text, Nat) → List (List (Option Text)) → Result (Option Sql.Clash) Sql.Unread
}

--| The step of some pieces, refused only by an error.
def Sql.Step.of (pieces: List Sql.Piece): Sql.Step := { statement = Sql.Statement.of pieces }

--| One or more writes that are saved together or not at all: the steps
--| sent in one transaction, and what they do to the model, which is the
--| new state or the constraint that refused them. Whoever runs the steps
--| owes the model this: when a step is refused, by an error or by the
--| rows it returns, the transaction is rolled back, so the steps before
--| it are not saved either, and the steps after it are not sent.
--|
--| `does` is the model a saved write leaves, as a plain function of the
--| model before, with no constraint in it, and `saves` its law: a proof
--| about a write that was saved rewrites the state after into `does` of
--| the state before ([`Sql.Write.savedIs`]) and computes from there.
--|
--| `refused` is a refusal known before anything is sent: a value a
--| database can't hold. Then there are no steps, and whoever runs the
--| write looks here first, sends nothing and answers the clash; a write
--| with no steps and no `refused` is saved with nothing to do.
--|
--| `judges` are what the program makes of its `judged` steps, one for each of
--| them and in their order. A judged step with none left fails.
--|
--| Nothing checks that `apply` says what the `steps` do. In the writes the
--| library makes, and joins, it does; in one made by hand it is the
--| author's word, and every theorem about a program that saves it leans on
--| that.
@[audit.byWord]
type Sql.Write (db: Type) = {
  steps: List Sql.Step,
  apply: db → Result db Sql.Clash,
  does: db → db,
  saves: ∀ (state after: db) => apply state = Ok after → after = does state,
  refused: Option Sql.Clash := None,
  judges: List Sql.Judge := []
}

--| The state after a saved write is `does` of the state before: the
--| first step of a proof about one. `rewrite (deliver id).savedIs depot
--| after done` leaves a goal about the tables as the write changed
--| them, with every `then` walked and the other tables as they were.
theorem Sql.Write.savedIs ∀ (write: Sql.Write db) (state after: db)
    (saved: write.apply state = Ok after):
    after = write.does state :=
  write.saves state after saved

--| The model after the write: the new state, or the old one unchanged
--| when it was refused.
def Sql.Write.leaves (write: Sql.Write db) (state: db): db := match write.apply state with
  | Ok after => after
  | Err _ => state

--| Both writes in one transaction: if either is refused, neither is
--| saved. A second write refused by returning no row (an insert that
--| clashed) raises no error in the database, so the first is undone only
--| because the runner rolls the transaction back, as [`Sql.Write`] says.
--| When either is refused before sending ([`Sql.Write`]'s `refused`), so
--| are both, nothing of either is sent, and the model answers that clash
--| too, whatever the first write would have met in the database.
def Sql.Write.then (first second: Sql.Write db): Sql.Write db :=
  let refused := match first.refused with
    | Some clash => Some clash
    | None => second.refused
  {
    steps = if refused.isSome then [] else first.steps ++ second.steps,
    apply = state =>
      match refused with
        | Some clash => Err clash
        | None => (first.apply state).flatMap second.apply,
    does = second.does ∘ first.does,
    saves = state after saved =>
      match one: first.refused with
        | None =>
          match other: second.refused with
            | None =>
              match did: first.apply state with
                | Ok middle => rewrite <- first.saves state middle did then second.saves middle after saved,
    refused,
    judges = if refused.isSome then [] else first.judges ++ second.judges
  }

--| Whether two rows have the same value in a field, as SQL's `=` says:
--| unknown when either is null.
def Sql.Field.same (field: Sql.Field row) (new r: row): Option Bool :=
  if (field.write r).isNull || (field.write new).isNull then None else Some (field.write r == field.write new)

--| Whether two rows have the same value in every one of the fields: the
--| three-valued "and" of each.
def Sql.Field.allSame (fields: List (Sql.Field row)) (new r: row): Option Bool :=
  fields.foldRight (Some True) (field soFar => Sql.and3 (field.same new r) soFar)

--| Whether a row shares the key with `new`, as a condition: each of the
--| key's columns equals `new`'s value. Unknown when a value is null, so a
--| null clashes with nothing.
def Sql.Unique.shares (unique: Sql.Unique row) (new: row): Sql.Condition row := {
  said = naming =>
    Sql.Piece.join (unique.fields.map (field => [Raw (naming field.name ++ " = "), Hole (field.write new)])) " and ",
  truth = Sql.Field.allSame unique.fields new
}

--| Whether a row shares one of the keys with `new`: the "or" of each
--| key's [`Sql.Unique.shares`].
def Sql.Unique.anyShares: (uniques: List (Sql.Unique row)) → (new: row) → Sql.Condition row
  | [], _ => { said = _ => [Raw "false"], truth = r => Some False }
  | [only], new => only.shares new
  | [first, second, ..rest], new => (first.shares new).or (Sql.Unique.anyShares [second, ..rest] new)

--| The rows in the way of inserting `new`: those that share its key or
--| one of its unique columns' values. After a `Taken`, run in the same
--| transaction, it says which rows clashed, and so on which columns;
--| there may be several, one for each constraint
--| ([`Sql.Table.insertTakenFound`]: after a `Taken` there is at least
--| one).
def Sql.Table.clashing (table: Sql.Table db row) (new: row): Sql.Query db row :=
  table.all.whereThat (Sql.Unique.anyShares table.uniques new)

--| The opposite of "true": passes the rows the condition is false or
--| unknown of. It is the rows a `where` leaves out.
def Sql.Condition.notTrue (condition: Sql.Condition row): Sql.Condition row := {
  said = naming => [Raw "(", ..condition.said naming] ++ [Raw ") is not true"],
  truth = r => Some (!(condition.holds r))
}

--| The first column whose value in the row a database can't hold, and why
--| not.
def Sql.Table.unheld (table: Sql.Table db row) (new: row): Option (Text, Sql.Unheld) :=
  table.columns.findMap (field => (field.unheld new).map (why => (field.name, why)))

--| The first column whose value in the row a database can't hold, as the
--| refusal. [`Sql.Unheld`] has the reasons there are.
def Sql.Table.unfit (table: Sql.Table db row) (new: row): Option Sql.Clash :=
  (table.unheld new).map (held => CantHold table.name held.fst held.snd)

--| The first of the table's rules ([`Sql.Table.withCheck`]) that `fails` is
--| true of, as the refusal: the first in the order they are declared, so that
--| the answer doesn't hang on the order of rows.
def Sql.Table.failing (table: Sql.Table db row) (fails: Sql.Check row → Bool): Option Sql.Clash :=
  (table.checks.find fails).map (check => CheckFails table.name check.name)

--| The first of the table's rules that the row breaks, as the refusal.
def Sql.Table.broken (table: Sql.Table db row) (new: row): Option Sql.Clash :=
  table.failing (check => !(check.holds new))

--| Why a whole row is refused before sending: it breaks a rule of the
--| table's, or holds a value a database can't.
def Sql.Table.unwritable (table: Sql.Table db row) (new: row): Option Sql.Clash := match table.broken new with
  | Some clash => Some clash
  | None => table.unfit new

--| Whether a column is the one the database numbers.
def Sql.Table.isMade (table: Sql.Table db row) (name: Text): Bool := table.made.map (.name) == Some name

--| Why an insert of a whole row is refused before sending: the table has
--| a column the database numbers, which a whole row would give
--| (`IsMade`; add the row with `table.add`), or the row breaks a rule of
--| the table's, or holds a value a database can't.
def Sql.Table.insertRefusal (table: Sql.Table db row) (new: row): Option Sql.Clash := match table.made with
  | Some column => Some (IsMade table.name column.name)
  | None => table.unwritable new

--| Why a change of a whole row is refused before sending: the column the
--| database numbers is not in the key, so replacing the row would set it
--| (`IsMade`), or the row breaks a rule of the table's, or holds a value a
--| database can't. A made column in the
--| key is left out of what is set: the row found by the key has that
--| number already.
def Sql.Table.changeRefusal (table: Sql.Table db row) (new: row): Option Sql.Clash := match table.made with
  | Some column =>
    if column.name ∈ table.key.columns then table.unwritable new else Some (IsMade table.name column.name)
  | None => table.unwritable new

--| The reads sent before a write that gives the table's reference
--| columns `values` (each column's name and its new value), so that
--| `Missing` is asked for and not caught: for each reference whose column
--| gets a value that isn't null, whether the target has a row with it.
--| `touched` is, for a write that may change no row, a select that gives
--| a row when it changes one: with none, nothing can be missing. An
--| insert has no such doubt (`None`). A foreign key's error
--| caught from the write itself would end the transaction, and could
--| name a row the transaction can't see (rule 8, as for [`Sql.Step`]).
--|
--| A row that points at itself (a table that refers to itself, the new
--| value being the row's own new key) is left to the database, which
--| allows it as the model does.
def Sql.Table.pointing (table: Sql.Table db row) (values: List (Text, Sql.Value)) (touched: Option (List Sql.Piece)):
    List Sql.Step :=
  let valueOf := (name: Text) => (values.find (.fst == name)).map (.snd)
  table.references.filterMap (reference =>
    match valueOf reference.column with
      | Some value if !value.isNull && !(reference.target == table.name && valueOf reference.key == Some value) =>
        let there := [Raw "select 1 from ${Sql.name reference.target} where ${Sql.name reference.key} = ", Hole value]
        Some {
          statement = Sql.Statement.of
            (match touched with
              | None => there
              | Some some =>
                [Raw "select 1 where (not exists (", ..some] ++ [Raw ")) or exists (", ..there] ++ [Raw ")"]),
          noRow = Some (Missing table.name reference.column reference.target)
        }
      | _ => None)

--| The reads sent before a write that removes the rows `condition` is
--| true of (`values` empty), or gives them `values`, so that `StillUsed`
--| is asked for and not caught: for each reference to the table, whether
--| a row of the other table points at one of those rows by a key value
--| the row would no longer have. A reference from the table to itself is
--| left to the database's error, since the rows that point may be among
--| those removed.
def Sql.Table.pointedAt (table: Sql.Table db row) (removed: Bool)
    (values: List (Text, Sql.Value)) (condition: List Sql.Piece):
    List Sql.Step :=
  let from := Sql.name table.name
  table.referredBy.filterMap (referrer =>
    let key := Sql.name referrer.key
    let head := [
      Raw
        "select 1 from ${Sql.name referrer.table} where ${Sql.name referrer.column} in (select ${key} from ${from} where (",
      ..condition
    ]
    let clash := StillUsed table.name referrer.table referrer.column
    if referrer.table == table.name then None
    else if removed then
      Some { statement = Sql.Statement.of (head ++ [Raw ")) limit ", Hole (Whole 1)]), atRows = Some (1, clash) }
    else
      (values.find (.fst == referrer.key)).map (moved =>
        {
          statement = Sql.Statement.of
            (head ++ [Raw ") and ${key} is distinct from ", Hole moved.snd, Raw ") limit ", Hole (Whole 1)]),
          atRows = Some (1, clash)
        }))

--| Each column's name with the value a row has in it.
def Sql.Table.valuesOf (table: Sql.Table db row) (r: row): List (Text, Sql.Value) :=
  table.columns.map (field => (field.name, field.write r))

--| The reads sent before an insert into a table that holds references:
--| first whether a row shares the new row's key or a unique value, so
--| that a row both taken and pointing at nothing is `Taken`, as the model
--| says; then [`Sql.Table.pointing`] of `values`, the new row's columns
--| that are given. None for a table with no references: its insert asks
--| for `Taken` by itself.
def Sql.Table.insertGuards (table: Sql.Table db row) (uniques: List (Sql.Unique row))
    (new: row) (values: List (Text, Sql.Value)):
    List Sql.Step :=
  let missing := table.pointing values None
  if missing.isEmpty then []
  else
    [
      if !uniques.isEmpty => {
        statement = Sql.Statement.of
          ([Raw "select 1 from ${Sql.name table.name} where ", ..(Sql.Unique.anyShares uniques new).pieces]
            ++ [Raw " limit ", Hole (Whole 1)]),
        atRows = Some (1, Taken table.name)
      },
      ..missing
    ]

--| The question whether a row of the table shares one of its declared
--| keys with `new` ([`Sql.Sharing`]), as the database compares the
--| columns: a null shares nothing. `made` is the column whose number the
--| database has just made, which `new` doesn't know: the number is the
--| last its sequence gave on this connection.
def Sql.Table.sharing (table: Sql.Table db row) (new: row) (made: Option Text): Sql.Sharing :=
  let equal := (field: Sql.Field row) =>
    if made == Some field.name then
      [
        Raw "${Sql.name field.name} = (select currval(pg_get_serial_sequence(",
        Hole (Words (Sql.name table.name)),
        Raw ", ",
        -- Of the two arguments PostgreSQL cuts a long one only where it is the table's name.
        Hole (Words (Sql.cutName field.name)),
        Raw ")::regclass))"
      ]
    else [Raw "${Sql.name field.name} = ", Hole (field.write new)]
  {
    table = table.name,
    statement = Sql.Statement.of
      ([Raw "select 1 from ${Sql.name table.name} where ("]
        ++ Sql.Piece.join (table.uniques.map (unique => Sql.Piece.join (unique.fields.map equal) " and ")) ") or ("
        ++ [Raw ") limit ", Hole (Whole 1)])
  }

--| Add a row, unless it clashes with one that is there. What is sent is
--| `insert … on conflict do nothing returning` the key: a row back means
--| added, and no row means `Taken`, with the table as it was. On a real
--| database `Taken` is said only when a row does share a declared key
--| ([`Sql.Sharing`]); a row that some other rule of the database's
--| refused is a failure. A row that
--| points at a row that isn't there is `Missing`: that is asked first
--| ([`Sql.Table.insertGuards`]). A row with a value a database can't hold
--| is refused with `CantHold` and nothing is sent.
def Sql.Table.insert (table: Sql.Table db row) (new: row): Sql.Write db := {
  steps = match table.insertRefusal new with
    | Some _ => []
    | None =>
      table.insertGuards table.uniques new (table.valuesOf new)
        ++ [
          {
            statement = Sql.Statement.of
              ([
                Raw
                  "insert into ${Sql.name table.name} (${(table.columns.map (field => Sql.name field.name)).joinWith ", "}) values ("
              ]
                ++ Sql.Piece.join (table.columns.map (field => [Hole (field.write new)])) ", "
                ++ [Raw ") on conflict do nothing returning ${(table.key.columns.map Sql.name).joinWith ", "}"]),
            noRow = Some (Taken table.name),
            unsure = Some (table.sharing new None)
          }
        ],
  apply = state =>
    match table.insertRefusal new with
      | Some clash => Err clash
      | None => table.settle state [new, ..table.rows state],
  does = state => table.put state [new, ..table.rows state],
  saves = state after =>
    match fit: table.insertRefusal new with
      | Some _ => cases
      | None => saved => table.settleIs state after _ saved,
  refused = table.insertRefusal new
}

--| A column given a new value: written `Sql.to (.owner) x`.
@[audit.byWord]
type Sql.Change (row: Type) = {
  name: Text,
  value: Sql.Value,
  unheld: Option Sql.Unheld,
  apply: row → row
}

--| The field's column set to `x`.
def Sql.to [auto stored: Sql.Stored a] (of: FieldOf row a) (x: a): Sql.Change row :=
  { name = (Sql.column of).name, value = stored.write x, unheld = stored.unheld x, apply = r => of.put r x }

--| A row with each change made, first to last.
def Sql.Change.all (changes: List (Sql.Change row)) (r: row): row :=
  changes.foldLeft r (soFar change => change.apply soFar)

--| The changes that count when a column is changed more than once: the
--| last of each column, as [`Sql.Change.all`] leaves the row. A database
--| refuses a statement that sets one column twice, so these are what is
--| sent.
def Sql.Change.last (changes: List (Sql.Change row)): List (Sql.Change row) :=
  (changes.reverse.foldLeft ([]: List (Sql.Change row)) (kept change =>
    if kept.any (.name == change.name) then kept else [change, ..kept]))

--| The first change to a value a database can't hold: its column, and why
--| not.
def Sql.Change.firstUnheld (changes: List (Sql.Change row)): Option (Text, Sql.Unheld) :=
  changes.findMap (change => change.unheld.map (why => (change.name, why)))

--| The first change to a value a database can't hold, as the refusal.
def Sql.Change.unfit (table: Text) (changes: List (Sql.Change row)): Option Sql.Clash :=
  (Sql.Change.firstUnheld changes).map (held => CantHold table held.fst held.snd)

--| Why a `set` is refused before sending: it sets the column the
--| database numbers (`IsMade`), or gives a value a database can't hold.
def Sql.Table.setRefusal (table: Sql.Table db row) (changes: List (Sql.Change row)): Option Sql.Clash :=
  match changes.find (change => table.isMade change.name) with
    | Some change => Some (IsMade table.name change.name)
    | None => Sql.Change.unfit table.name changes

--| The reads sent before a `set` that gives a value to a column of a key
--| or a unique constraint, so that a clash is asked for and not caught.
--| Two rows can come to share a constraint's columns in two ways, and
--| each is a question:
--|
--| - both are changed. They then hold the same in the columns given, so
--|   they clash when they hold the same in the others. When every column
--|   of the constraint is given that is any two rows, so the question is
--|   whether the condition is true of two; else the rows it is true of
--|   are grouped by the constraint's other columns.
--| - one is changed and the other not: whether a row the condition is not
--|   true of holds the values given, and in the other columns those of a
--|   row to be changed.
--|
--| A null in any of the columns clashes with nothing, whether it is given
--| or the row's own. A constraint none of whose columns is given can't
--| be broken by the `set`, so nothing is asked about it.
--|
--| No question needs to tell one row from another by its key: a row is
--| changed or it isn't, and a group counts its rows.
def Sql.Table.setGuards (table: Sql.Table db row) (changes: List (Sql.Change row)) (condition: Sql.Condition row):
    List Sql.Step :=
  let given := (field: Sql.Field row) => changes.reverse.find (.name == field.name)
  -- For each constraint the `set` may break, the values given and the names of its other columns.
  let moved := table.uniques.filterMap (unique =>
    let values := unique.fields.filterMap given
    if values.isEmpty ∨ values.any (.value.isNull) then None
    else Some (values, unique.fields.filter (field => (given field).isNone) |> .map (field => Sql.name field.name)))
  let from := Sql.name table.name
  let asks := (count: Nat) (pieces: List Sql.Piece) =>
    ({
      statement = Sql.Statement.of (pieces ++ [Raw " limit ", Hole (Whole count.toInt)]),
      atRows = Some (count, Taken table.name)
    }: Sql.Step)
  -- Refused at two rows changed, so no two of them are left to compare by their other columns.
  let oneAtMost := moved.any (.snd.isEmpty)
  let first := if oneAtMost then [asks 2 [Raw "select 1 from ${from} where ", ..condition.pieces]] else []
  first
    ++ moved.flatMap ((values, own) =>
      let held := Sql.Piece.join (values.map (change => [Raw "${Sql.name change.name} = ", Hole change.value])) " and "
      let unchanged := held ++ [Raw ") and ((", ..condition.pieces] ++ [Raw ") is not true)"]
      let columns := own.joinWith ", "
      if own.isEmpty then
        [
          asks 1
            ([Raw "select 1 from ${from} where (", ..unchanged]
              ++ [Raw " and exists (select 1 from ${from} where ", ..condition.pieces]
              ++ [Raw ")"])
        ]
      else
        let changed := [Raw "select 1 from ${from} where (", ..condition.pieces]
        let known := (own.map (name => "${name} is not null")).joinWith " and "
        [
          if !oneAtMost => asks 1 (changed ++ [Raw ") and ${known} group by ${columns} having count(*) > 1"]),
          asks 1
            (changed ++ [Raw ") and (${columns}) in (select ${columns} from ${from} where (", ..unchanged] ++ [Raw ")"])
        ])

--| The first of the table's rules that a row to be changed would break, with
--| the changes made: `rows` are rows the condition may be true of.
def Sql.Table.setBreaks (table: Sql.Table db row) (changes: List (Sql.Change row))
    (condition: Sql.Condition row) (rows: List row):
    Option Sql.Clash :=
  table.failing (check => rows.any (r => condition.holds r && !(check.holds (Sql.Change.all changes r))))

--| Make the changes to every row the condition is true of.
--|
--| In a table with rules of its own ([`Sql.Table.withCheck`]) the rows to be
--| changed are read first, and the program judges each as it will be.
--|
--| A clash is asked for before the update, not caught from it
--| ([`Sql.Table.setGuards`]), when the changes give a value to a column
--| of a key or a unique constraint. The model judges keys on the rows as
--| the statement leaves them, and PostgreSQL checks a key that is not
--| deferrable row by row, but no `set` is refused for that alone: every
--| changed row is given the same values, so one that meets a row still to
--| be changed clashes with it afterwards too. A change to a value a
--| database can't hold is refused with `CantHold` and nothing is sent.
def Sql.Table.setThat (table: Sql.Table db row) (changes: List (Sql.Change row)) (condition: Sql.Condition row):
    Sql.Write db :=
  {
    steps = match table.setRefusal changes with
      | Some _ => []
      | None =>
        [
          if !table.checks.isEmpty => { statement = (table.all.whereThat condition).statement, judged = True },
          ..table.setGuards changes condition
        ]
          ++ table.pointing
            ((Sql.Change.last changes).map (change => (change.name, change.value)))
            (Some [Raw "select 1 from ${Sql.name table.name} where ", ..condition.pieces])
          ++ table.pointedAt False
            ((Sql.Change.last changes).map (change => (change.name, change.value)))
            condition.pieces
          ++ [
            Sql.Step.of
              ([Raw "update ${Sql.name table.name} set "]
                ++ Sql.Piece.join
                  ((Sql.Change.last changes).map (change => [Raw (Sql.name change.name ++ " = "), Hole change.value]))
                  ", "
                ++ [Raw " where ", ..condition.pieces])
          ],
    apply = state =>
      match table.setRefusal changes with
        | Some clash => Err clash
        | None =>
          match table.setBreaks changes condition (table.rows state) with
            | Some clash => Err clash
            | None =>
              table.settle state
                ((table.rows state).map (r => if condition.holds r then Sql.Change.all changes r else r)),
    does = state =>
      table.put state ((table.rows state).map (r => if condition.holds r then Sql.Change.all changes r else r)),
    saves = state after =>
      match fit: table.setRefusal changes with
        | Some _ => cases
        | None =>
          match kept: table.setBreaks changes condition (table.rows state) with
            | Some _ => cases
            | None => saved => table.settleIs state after _ saved,
    refused = table.setRefusal changes,
    judges = match table.setRefusal changes with
      | Some _ => []
      | None => [
        if !table.checks.isEmpty => {
          of = heading rows =>
            -- The database chose the rows, by the condition it was sent.
            ((table.all.whereThat condition).answer heading rows).map (found =>
              table.failing (check => found.any (r => !(check.holds (Sql.Change.all changes r)))))
        }
      ]
  }

--| The rows in the way of changing the row with `new`'s key into `new`:
--| other rows that share one of its unique columns' values.
def Sql.Table.blocking (table: Sql.Table db row) (new: row): Sql.Query db row :=
  table.all.whereThat ((Sql.Unique.anyShares table.unique new).and (table.key.shares new).notTrue)

--| What is sent to ask for the rows in the way of a change:
--| [`Sql.Table.blocking`], and only if the row to change is there. With
--| no such row the update changes nothing, so nothing is in its way.
def Sql.Table.blockingSent (table: Sql.Table db row) (new: row): Sql.Statement :=
  let blocking := table.blocking new
  let there := [Raw "exists (select 1 from ${Sql.name table.name} where ", ..(table.key.shares new).pieces] ++ [Raw ")"]
  Sql.Statement.of { blocking | conditions = blocking.conditions ++ [there] }.pieces

--| Replace the row that has `new`'s key by `new`. With no such row,
--| nothing changes ([`Sql.Table.changeExisting`] is refused then, and
--| [`Sql.Table.insertOrChange`] adds the row). In a table with unique columns, the clash is asked
--| for first: [`Sql.Table.blockingSent`] is sent before the update, and a
--| row back means `Taken`, by a row the transaction can see. A row with a
--| value a database can't hold is refused with `CantHold` and nothing is
--| sent.
def Sql.Table.change (table: Sql.Table db row) (new: row): Sql.Write db := {
  steps = match table.changeRefusal new with
    | Some _ => []
    | None => [
      if !table.unique.isEmpty => { statement = table.blockingSent new, atRows = Some (1, Taken table.name) },
      ..table.pointing
        (table.valuesOf new)
        (Some [Raw "select 1 from ${Sql.name table.name} where ", ..(table.key.shares new).pieces]),
      ..table.pointedAt False
        ((table.valuesOf new).filter (value => value.fst ∉ table.key.columns))
        (table.key.shares new).pieces,
      Sql.Step.of
        ([Raw "update ${Sql.name table.name} set "]
          ++ Sql.Piece.join
            ((table.columns.filter (field => !(table.isMade field.name))).map (field =>
              [Raw (Sql.name field.name ++ " = "), Hole (field.write new)]))
            ", "
          ++ [Raw " where "]
          ++ Sql.Piece.join
            (table.key.fields.map (field => [Raw (Sql.name field.name ++ " = "), Hole (field.write new)]))
            " and ")
    ],
  apply = state =>
    match table.changeRefusal new with
      | Some clash => Err clash
      | None => table.settle state ((table.rows state).map (r => if table.key.clash r new then new else r)),
  does = state => table.put state ((table.rows state).map (r => if table.key.clash r new then new else r)),
  saves = state after =>
    match fit: table.changeRefusal new with
      | Some _ => cases
      | None => saved => table.settleIs state after _ saved,
  refused = table.changeRefusal new
}

--| Remove every row the condition is true of. Refused, with `StillUsed`,
--| while another table's row points at one of them: that is asked before
--| the delete ([`Sql.Table.pointedAt`]), not caught from it.
def Sql.Table.deleteThat (table: Sql.Table db row) (condition: Sql.Condition row): Sql.Write db := {
  steps = table.pointedAt True [] condition.pieces
    ++ [Sql.Step.of [Raw "delete from ${Sql.name table.name} where ", ..condition.pieces]],
  apply = state => table.settle state ((table.rows state).filter (r => !(condition.holds r))),
  does = state => table.put state ((table.rows state).filter (r => !(condition.holds r))),
  saves = state after saved => table.settleIs state after _ saved
}

--| Change the rows whose field passes the test: `Parcels.table.set
--| [Sql.to (.delivered) True] (.id) (Sql.is id)`. It is
--| [`Sql.Table.setThat`] of the test put on the field, as
--| [`Sql.Query.where`] is `whereThat`, so the laws about `setThat` are
--| about it by computing. With no such row nothing changes, and the write
--| is saved: [`Sql.Table.setExisting`] is refused then.
def Sql.Table.set (table: Sql.Table db row) (changes: List (Sql.Change row)) (of: FieldOf row a) (check: Sql.Test a):
    Sql.Write db :=
  table.setThat changes (check.on of)

--| Remove the rows whose field passes the test: `Statuses.table.delete
--| (.parcel) (Sql.is id)`. It is [`Sql.Table.deleteThat`] of the test put
--| on the field. With no such row nothing changes, and the write is
--| saved: [`Sql.Table.deleteExisting`] is refused then.
def Sql.Table.delete (table: Sql.Table db row) (of: FieldOf row a) (check: Sql.Test a): Sql.Write db :=
  table.deleteThat (check.on of)

--| A row of [`Sql.Example.table`].
type Sql.Example.Pair = { a: Nat, b: Option Nat }

--| The key column of [`Sql.Example.table`].
def Sql.Example.a: FieldOf Sql.Example.Pair Nat := .a

--| The unique, nullable column of [`Sql.Example.table`].
def Sql.Example.b: FieldOf Sql.Example.Pair (Option Nat) := .b

--| A small table for this library's own tests and examples: column `a`
--| is the key and `b` is unique and may be null, and the database
--| modelled is just the list of rows.
def Sql.Example.table: Sql.Table (List Sql.Example.Pair) Sql.Example.Pair := {
  name = "pairs",
  shape = Sql.Shape.of ((a: Nat) (b: Option Nat) => { a, b }) |> .with (.a) |> .with (.b),
  key = Sql.unique (.a),
  unique = [Sql.unique (.b)],
  rows = rows => rows,
  put = state new => new,
  stored = state new => byComputing
}

test "Sql: a filter with no value is no filter" :=
  let all := Sql.Example.table.all
  let from := (least: Option Nat) => all.whereGiven Sql.Example.a Sql.atLeast least
  let either := (value: Option Nat) =>
    all.whereThatGiven (n => ((Sql.is n).on Sql.Example.a).or ((Sql.is (Some n)).on Sql.Example.b)) value
  (from None).statement == all.statement
    ∧ (from (Some 2)).statement == (all.where Sql.Example.a (Sql.atLeast 2)).statement
    ∧ (from (Some 2)).run [{ a = 1, b = None }, { a = 2, b = None }] |> .map .a == [2]
    ∧ (either None).statement == all.statement
    ∧ (either (Some 1)).run [{ a = 1, b = None }, { a = 2, b = Some 1 }, { a = 3, b = None }] |> .map .a == [1, 2]

test "Sql: a name is quoted, and a quote in it doubled" :=
  Sql.name "owner" == "\"owner\"" ∧ Sql.name "a\"; drop table x; --" == "\"a\"\"; drop table x; --\""

test "Sql: values are numbered placeholders, never text" :=
  (Sql.Example.table.all |> .where Sql.Example.a (Sql.atLeast 2) |> .where Sql.Example.b (Sql.is (Some 5))).statement
    == { text = "select \"a\", \"b\" from \"pairs\" where (\"a\" >= $1) and (\"b\" = $2)", values = [Whole 2, Whole 5] }

test "Sql: a comparison with a null is unknown, and stays unknown under not" :=
  let is5 := (Sql.is (Some 5)).on Sql.Example.b
  is5.truth { a = 1, b = None } == None
    ∧ is5.not.truth { a = 1, b = None } == None
    ∧ !(is5.holds { a = 1, b = None })
    ∧ !(is5.not.holds { a = 1, b = None })
    ∧ ((Sql.is None).on Sql.Example.b).truth { a = 1, b = None } == None
    ∧ (Sql.isNull.on Sql.Example.b).holds { a = 1, b = None }

test "Sql: and, or with unknown" :=
  let unknown := (Sql.is (Some 5)).on Sql.Example.b
  let yes := (Sql.is 1).on Sql.Example.a
  let no := (Sql.is 2).on Sql.Example.a
  (unknown.and no).truth { a = 1, b = None } == Some False
    ∧ (unknown.and yes).truth { a = 1, b = None } == None
    ∧ (unknown.or yes).truth { a = 1, b = None } == Some True
    ∧ (unknown.or no).truth { a = 1, b = None } == None

test "Sql: nulls are distinct in a unique column, values are not" :=
  Sql.Example.table.sound [{ a = 1, b = None }, { a = 2, b = None }, { a = 3, b = Some 5 }]
    ∧ !(Sql.Example.table.sound [{ a = 1, b = Some 5 }, { a = 2, b = Some 5 }])

test "Sql: an insert is saved or refused with its cause" :=
  (Sql.Example.table.insert { a = 2, b = Some 5 }).apply [{ a = 1, b = Some 4 }]
    == Ok [{ a = 2, b = Some 5 }, { a = 1, b = Some 4 }]
    ∧ (Sql.Example.table.insert { a = 1, b = None }).apply [{ a = 1, b = Some 4 }] == Err (Taken "pairs")
    ∧ (Sql.Example.table.insert { a = 2, b = Some 4 }).apply [{ a = 1, b = Some 4 }] == Err (Taken "pairs")
    ∧ (Sql.Example.table.insert { a = 2, b = None }).apply [{ a = 1, b = None }]
      == Ok [{ a = 2, b = None }, { a = 1, b = None }]

test "Sql: a saved write leaves what `does` says, joined writes too" :=
  let both :=
    Sql.Example.table.setThat [Sql.to Sql.Example.b None] ((Sql.is 1).on Sql.Example.a)
      |> .then (Sql.Example.table.insert { a = 3, b = Some 9 })
  let old := [{ a = 1, b = Some 4 }, { a = 2, b = Some 5 }]
  both.apply old == Ok (both.does old)
    ∧ both.does old == [{ a = 3, b = Some 9 }, { a = 1, b = None }, { a = 2, b = Some 5 }]
    ∧ (Sql.Example.table.deleteThat ((Sql.is 2).on Sql.Example.a)).does old == [{ a = 1, b = Some 4 }]
    ∧ (Sql.Example.table.change { a = 2, b = None }).does old == [{ a = 1, b = Some 4 }, { a = 2, b = None }]

test "Sql: change by key, set on a condition, delete" :=
  (Sql.Example.table.change { a = 1, b = Some 7 }).apply [{ a = 1, b = Some 4 }, { a = 2, b = None }]
    == Ok [{ a = 1, b = Some 7 }, { a = 2, b = None }]
    ∧ (Sql.Example.table.setThat [Sql.to Sql.Example.b None] ((Sql.atLeast 1).on Sql.Example.a)).apply [
      { a = 1, b = Some 4 },
      { a = 2, b = Some 5 }
    ]
      == Ok [{ a = 1, b = None }, { a = 2, b = None }]
    ∧ (Sql.Example.table.setThat [Sql.to Sql.Example.b (Some 5)] ((Sql.atLeast 1).on Sql.Example.a)).apply [
      { a = 1, b = Some 4 },
      { a = 2, b = None }
    ]
      == Err (Taken "pairs")
    ∧ (Sql.Example.table.deleteThat ((Sql.is (Some 4)).on Sql.Example.b)).apply [
      { a = 1, b = Some 4 },
      { a = 2, b = None }
    ]
      == Ok [{ a = 2, b = None }]

test "Sql: a change asks for its clash before the update" :=
  (Sql.Example.table.change { a = 1, b = Some 7 }).steps
    == [
      {
        statement = {
          text = "select \"a\", \"b\" from \"pairs\" where ((\"b\" = $1) and ((\"a\" = $2) is not true)) and (exists (select 1 from \"pairs\" where \"a\" = $3))",
          values = [Whole 7, Whole 1, Whole 1]
        },
        atRows = Some (1, Taken "pairs")
      },
      {
        statement = {
          text = "update \"pairs\" set \"a\" = $1, \"b\" = $2 where \"a\" = $3",
          values = [Whole 1, Whole 7, Whole 1]
        }
      }
    ]
    ∧ (Sql.Example.table.blocking { a = 1, b = Some 7 }).run [
      { a = 1, b = Some 4 },
      { a = 2, b = Some 7 },
      { a = 3, b = None }
    ]
      == [{ a = 2, b = Some 7 }]
    ∧ (Sql.Example.table.change { a = 1, b = Some 7 }).apply [{ a = 1, b = Some 4 }, { a = 2, b = Some 7 }]
      == Err (Taken "pairs")

test "Sql: a set that gives a unique column a value asks for its clash first" :=
  (Sql.Example.table.setThat [Sql.to Sql.Example.b (Some 5)] ((Sql.atLeast 1).on Sql.Example.a)).steps.map (step =>
    (step.statement.text, step.atRows))
    == [
      ("select 1 from \"pairs\" where \"a\" >= $1 limit $2", Some (2, Taken "pairs")),
      (
        "select 1 from \"pairs\" where (\"b\" = $1) and ((\"a\" >= $2) is not true) and exists (select 1 from \"pairs\" where \"a\" >= $3) limit $4",
        Some (1, Taken "pairs")
      ),
      ("update \"pairs\" set \"b\" = $1 where \"a\" >= $2", None)
    ]
    ∧ ((Sql.Example.table.setThat [Sql.to Sql.Example.b None] ((Sql.atLeast 1).on Sql.Example.a)).steps.map .atRows)
      == [None]

test "Sql: a value a database can't hold is refused before anything is sent" :=
  let big := Sql.Example.table.insert { a = 9223372036854775808, b = None }
  big.steps == []
    ∧ big.apply [] == Err (CantHold "pairs" "a" OutsideBigint)
    ∧ (Sql.Example.table.insert { a = 9223372036854775807, b = None }).apply []
      == Ok [{ a = 9223372036854775807, b = None }]
    ∧ (Sql.Example.table.setThat
          [Sql.to Sql.Example.b (Some 9223372036854775808)]
          ((Sql.atLeast 1).on Sql.Example.a)).apply []
      == Err (CantHold "pairs" "b" OutsideBigint)
    ∧ !(Sql.Stored.text.fits "a\u{0}b")
    ∧ Sql.Stored.text.fits "ab"
    ∧ !(Sql.Stored.int.fits (Int.neg 9223372036854775809))

test "Sql: two writes together are both saved or neither" :=
  let both := (Sql.Example.table.insert { a = 2, b = None }).then (Sql.Example.table.insert { a = 1, b = None })
  both.leaves [{ a = 1, b = Some 4 }] == [{ a = 1, b = Some 4 }]
    ∧ both.leaves [{ a = 3, b = Some 4 }] == [{ a = 1, b = None }, { a = 2, b = None }, { a = 3, b = Some 4 }]

test "Sql: an insert asks for its clash, and a query finds the rows in the way" :=
  (Sql.Example.table.insert { a = 2, b = Some 5 }).steps
    == [
      {
        statement = {
          text = "insert into \"pairs\" (\"a\", \"b\") values ($1, $2) on conflict do nothing returning \"a\"",
          values = [Whole 2, Whole 5]
        },
        noRow = Some (Taken "pairs"),
        unsure = Some {
          table = "pairs",
          statement = {
            text = "select 1 from \"pairs\" where (\"a\" = $1) or (\"b\" = $2) limit $3",
            values = [Whole 2, Whole 5, Whole 1]
          }
        }
      }
    ]
    ∧ (Sql.Example.table.clashing { a = 2, b = Some 5 }).run [
      { a = 1, b = Some 5 },
      { a = 2, b = None },
      { a = 3, b = Some 4 }
    ]
      == [{ a = 1, b = Some 5 }, { a = 2, b = None }]
    ∧ (Sql.Example.table.clashing { a = 2, b = None }).run [{ a = 1, b = None }, { a = 3, b = Some 4 }] == []
    ∧ (Sql.Example.table.clashing { a = 2, b = Some 5 }).statement
      == { text = "select \"a\", \"b\" from \"pairs\" where (\"a\" = $1) or (\"b\" = $2)", values = [Whole 2, Whole 5] }

test "Sql: a row a database sent is read into the record" :=
  Sql.Example.table.read [{ name = "a", number = 20, text = Some "7" }, { name = "b", number = 23, text = None }]
    == Ok { a = 7, b = None }
    ∧ Sql.Example.table.all.answer [("a", 20), ("b", 20)] [[Some "1", Some "2"], [Some "3", None]]
      == Ok [{ a = 1, b = Some 2 }, { a = 3, b = None }]
    ∧ Sql.Example.table.read (Sql.Example.table.columns.map (.cell { a = 4, b = Some 5 })) == Ok { a = 4, b = Some 5 }

test "Sql: a row that doesn't fit says the table, the column and what was wrong" :=
  let b: Sql.Cell := { name = "b", number = 20, text = None }
  let wrong := (cells: List Sql.Cell) => (Sql.Example.table.read cells).mapError .words
  wrong [{ name = "a", number = 20, text = None }, b] == Err "pairs.a: a null, and the type here is not an Option"
    ∧ wrong [{ name = "a", number = 20, text = Some "-7" }, b]
      == Err "pairs.a: a negative number, and the type here is Nat"
    ∧ wrong [{ name = "a", number = 25, text = Some "7" }, b]
      == Err "pairs.a: expected bigint, and the column's type number is 25"
    ∧ wrong [{ name = "a", number = 20, text = Some "seven" }, b]
      == Err "pairs.a: the value is not of the column's kind"
    ∧ wrong [{ name = "c", number = 20, text = Some "7" }, b] == Err "pairs.a: the row has the column c here"
    ∧ wrong [{ name = "a", number = 20, text = Some "7" }] == Err "pairs.b: the row has no more columns"
    ∧ wrong [{ name = "a", number = 20, text = Some "7" }, b, b] == Err "pairs.b: a column the table doesn't have"

test "Sql: a comparison with a value no column can hold is settled without sending it" :=
  let past := 9223372036854775808
  ((Sql.is past).on Sql.Example.a).pieces == [Raw "\"a\" <> \"a\""]
    ∧ ((Sql.atLeast past).on Sql.Example.a).pieces == [Raw "\"a\" <> \"a\""]
    ∧ ((Sql.atMost past).on Sql.Example.a).pieces == [Raw "\"a\" = \"a\""]
    ∧ ((Sql.atMost (Some past)).on Sql.Example.b).pieces == [Raw "\"b\" = \"b\""]
    ∧ (Sql.Example.table.all.where Sql.Example.b (Sql.atMost (Some past))).run [
      { a = 1, b = Some 4 },
      { a = 2, b = None }
    ]
      == [{ a = 1, b = Some 4 }]
    ∧ (Sql.Example.table.all.whereThat ((Sql.atMost (Some past)).on Sql.Example.b).not).run [
      { a = 1, b = Some 4 },
      { a = 2, b = None }
    ]
      == []

test "Sql: less than and more than leave the value itself out, and a null is in neither nor in its opposite" :=
  let all := Sql.Example.table.all
  let rows := [{ a = 1, b = Some 4 }, { a = 2, b = Some 5 }, { a = 3, b = Some 6 }, { a = 4, b = None }]
  let kept := (check: Sql.Test (Option Nat)) => ((all.where Sql.Example.b check).run rows).map .a
  kept (Sql.lessThan (Some 5)) == [1]
    ∧ kept (Sql.lessThan (Some 5)).not == [2, 3]
    ∧ kept (Sql.moreThan (Some 5)) == [3]
    ∧ kept (Sql.moreThan (Some 5)).not == [1, 2]
    ∧ kept (Sql.lessThan None) == []
    ∧ kept (Sql.moreThan None).not == []
    ∧ (all.where Sql.Example.a (Sql.lessThan 5) |> .where Sql.Example.b (Sql.moreThan (Some 6))).statement
      == {
        text = "select \"a\", \"b\" from \"pairs\" where (\"a\" < $1) and (\"b\" > $2)",
        values = [Whole 5, Whole 6]
      }

test "Sql: less than and more than a value no column can hold are settled without sending it" :=
  let past := 9223372036854775808
  ((Sql.lessThan past).on Sql.Example.a).pieces == [Raw "\"a\" = \"a\""]
    ∧ ((Sql.moreThan past).on Sql.Example.a).pieces == [Raw "\"a\" <> \"a\""]
    ∧ (Sql.Example.table.all.where Sql.Example.b (Sql.lessThan (Some past))).run [
      { a = 1, b = Some 4 },
      { a = 2, b = None }
    ]
      == [{ a = 1, b = Some 4 }]
    ∧ (Sql.Example.table.all.where Sql.Example.a (Sql.moreThan past)).run [{ a = 1, b = Some 4 }] == []

test "Sql: a column set twice is sent once, with the last value" :=
  let write :=
    Sql.Example.table.setThat
      [Sql.to Sql.Example.b (Some 1), Sql.to Sql.Example.b (Some 2)]
      ((Sql.is 1).on Sql.Example.a)
  (write.steps.map (.statement)).drop 2
    == [{ text = "update \"pairs\" set \"b\" = $1 where \"a\" = $2", values = [Whole 2, Whole 1] }]
    ∧ write.apply [{ a = 1, b = None }] == Ok [{ a = 1, b = Some 2 }]

test "Sql: a write that can't be held says so before anything is sent" :=
  let past := 9223372036854775808
  let unfit := Sql.Example.table.insert { a = past, b = None }
  let fine := Sql.Example.table.insert { a = 1, b = None }
  unfit.refused == Some (CantHold "pairs" "a" OutsideBigint)
    ∧ unfit.steps.isEmpty
    ∧ fine.refused == None
    ∧ (fine.then unfit).refused == Some (CantHold "pairs" "a" OutsideBigint)
    ∧ (fine.then unfit).steps.isEmpty
    ∧ (fine.then unfit).apply [{ a = 1, b = None }] == Err (CantHold "pairs" "a" OutsideBigint)
    ∧ (Sql.Example.table.change { a = 1, b = Some past }).refused == Some (CantHold "pairs" "b" OutsideBigint)
    ∧ (Sql.Example.table.setThat [Sql.to Sql.Example.a past] ((Sql.is 1).on Sql.Example.a)).refused
      == Some (CantHold "pairs" "a" OutsideBigint)

test "Sql: two writes together answer the refusal known before sending, whatever the first would meet" :=
  let taken := Sql.Example.table.insert { a = 1, b = None }
  let unfit := Sql.Example.table.insert { a = 9223372036854775808, b = None }
  taken.apply [{ a = 1, b = None }] == Err (Taken "pairs")
    ∧ (taken.then unfit).apply [{ a = 1, b = None }] == Err (CantHold "pairs" "a" OutsideBigint)

test "Sql: a clash over a value that can't be held says why, in a log in words" :=
  let refused := (new: Sql.Example.Pair) => (Sql.Example.table.insert new).refused.map (clash => "${clash}")
  refused { a = 1, b = None } == None
    ∧ refused { a = 9223372036854775808, b = None }
      == Some "CantHold \"pairs\" \"a\": a number outside `bigint`, which goes from -2^63 to 2^63 - 1"
    ∧ (Sql.Stored.text.unheld "a\u{0}b", Sql.Stored.instant.unheld (Instant.ofMicros 253402300800000000))
      == (Some HasU0000, Some OutsideYears)
    ∧ [HasU0000, OutsideYears, WordOfAnother "pending", OwnRule "an odd number"].map (why =>
      "${CantHold "refunds" "status" why}")
      == ["CantHold \"refunds\" \"status\": a text with the character U+0000, which no database's text can hold",
        "CantHold \"refunds\" \"status\": a time outside the years 1 to 9999 in UTC",
        "CantHold \"refunds\" \"status\": \"pending\" is the word of another value and would be read back as that one: make the value from its word with the spelling's `read`",
        "CantHold \"refunds\" \"status\": an odd number"]

test "Sql.Clash: as source, each is what a program writes" :=
  [
        Taken "a",
        Missing "a" "b" "c",
        StillUsed "a" "b" "c",
        CantHold "a" "b" OutsideBigint,
        CantHold "a" "b" (WordOfAnother "c"),
        IsMade "a" "b",
        NotMade "a",
        NoSuchRow "a",
        CheckFails "a" "b"
      ].map Show.toSource
    == ["Taken \"a\"", "Missing \"a\" \"b\" \"c\"", "StillUsed \"a\" \"b\" \"c\"", "CantHold \"a\" \"b\" OutsideBigint",
      "CantHold \"a\" \"b\" (WordOfAnother \"c\")", "IsMade \"a\" \"b\"", "NotMade \"a\"", "NoSuchRow \"a\"",
      "CheckFails \"a\" \"b\""]
